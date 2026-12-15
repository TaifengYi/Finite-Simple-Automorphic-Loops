module

public import Palomar.BlocksLineAction
public import Palomar.BlocksLineField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-point-free involutions on the projective line

The normalizer argument uses the translations and the square scalings.
After putting a swapped pair at infinity and zero, the action has the
form `x ↦ t / σ(x)`. A nontrivial field component would give a fixed
point by the two-variable norm argument.
-/

@[expose] public section

open Matrix MulAction
open scoped MatrixGroups Pointwise

namespace Palomar.Projective

open Loop.OrbitData

variable {F : Type*} [Field F]

local notation "K" => PSL(2, F)
local notation "A" => Line F
local notation "GL₂" => GL (Fin 2) F

/-- The projective transformation `x ↦ t / x`. -/
noncomputable def reversal (t : F) (ht : t ≠ 0) : GL₂ :=
  matrix 0 t 1 0 (by simpa using ht)

theorem rev_inf {t : F} (ht : t ≠ 0) :
    reversal t ht • infinity = pt (0 : F) := matrix_infty (one_mul _)

theorem rev_zero {t : F} (ht : t ≠ 0) :
    reversal t ht • pt (0 : F) = infinity := matrix_zero

theorem rev_pt {t : F} (ht : t ≠ 0) {x : F} (hx : x ≠ 0) :
    reversal t ht • pt x = pt (t / x) := matrix_pt (by simp [mul_div_cancel₀ _ hx])

theorem rev_sq {t : F} (ht : t ≠ 0) (i : A) :
    reversal t ht • reversal t ht • i = i := by
  rcases cases_line i with rfl | ⟨x, rfl⟩
  · rw [rev_inf, rev_zero]
  by_cases hx : x = 0
  · rw [hx, rev_zero, rev_inf]
  rw [rev_pt ht hx, rev_pt ht (div_ne_zero ht hx), div_div_cancel₀ ht]

variable [Fintype F] [MulAction (MulAut PSL(2,F)) (Line F)]

private theorem additive_chart (hc : Compatible K A) {a : MulAut K}
    (ha : a • infinity = (infinity : A)) (ha' : a • pt (0 : F) = pt 0)
    {f : F → F} (hf : ∀ x, a • pt x = pt (f x)) (x y : F) :
    f (x + y) = f x + f y := by
  have hzero : f 0 = 0 := pt_injective ((hf 0).symm.trans ha')
  by_cases hy : y = 0
  · simp [hy, hzero]
  obtain ⟨g, hg, hg'⟩ := translation y
  have hgi : a g • infinity = (infinity : A) := by
    simpa only [ha, hg] using (hc.transport_point a g infinity).symm
  obtain ⟨b, _, hb⟩ := order_translation ((a.orderOf_eq g).trans (translation_order hy hg hg')) hgi
  have he (z : F) : f (z + y) = f z + b := pt_injective (by
    rw [← hf, ← hg', hc.transport_point, hf, hb])
  have hfy : f y = b := by simpa [hzero] using he 0
  rw [he, hfy]

omit [Fintype F] in
private theorem scaling_chart (hc : Compatible K A) {a : MulAut K}
    (ha : a • infinity = (infinity : A)) (ha' : a • pt (0 : F) = pt 0)
    {f : F → F} (hf : ∀ x, a • pt x = pt (f x)) (u x : F) :
    f (u ^ 2 * x) * f 1 = f (u ^ 2) * f x := by
  have hzero : f 0 = 0 := pt_injective ((hf 0).symm.trans ha')
  by_cases hu : u = 0
  · simp [hu, hzero]
  obtain ⟨g, hg, hg'⟩ := scaling u hu
  have hgi : a g • infinity = (infinity : A) := by
    simpa only [ha, hg] using (hc.transport_point a g infinity).symm
  have hgz : a g • pt (0 : F) = pt 0 := by
    simpa only [ha', hg', mul_zero] using (hc.transport_point a g (pt 0)).symm
  obtain ⟨v, _, hv⟩ := stabilizer_scaling hgi hgz
  have he (z : F) : f (u ^ 2 * z) = v ^ 2 * f z := pt_injective (by
    rw [← hf, ← hg', hc.transport_point, hf, hv])
  have hfu : f (u ^ 2) = v ^ 2 * f 1 := by simpa using he 1
  rw [he, hfu, mul_right_comm]

theorem semilinear_chart (hc : Compatible K A) {a : MulAut K}
    (ha : a • infinity = (infinity : A)) (ha' : a • pt (0 : F) = pt 0) :
    ∃ (r : F) (σ : F →+* F), r ≠ 0 ∧ ∀ x : F, a • pt x = pt (r * σ x) := by
  choose f hf using fun x : F => exists_pt (show a • pt x ≠ infinity from fun h =>
    pt_ne x ((MulAction.injective a) (h.trans ha.symm)))
  have hr : f 1 ≠ 0 := fun h => one_ne_zero (pt_injective ((MulAction.injective a)
    ((hf 1).trans ((congrArg pt h).trans ha'.symm))))
  have hzero : f 0 = 0 := pt_injective ((hf 0).symm.trans ha')
  have hadd := additive_chart hc ha ha' hf
  have hmul (x y : F) : f (x * y) * f 1 = f x * f y := by
    obtain ⟨u, v, huv⟩ := binary_form 1 1 x one_ne_zero one_ne_zero
    rw [one_mul, one_mul] at huv
    rw [← huv, add_mul, hadd, add_mul, scaling_chart hc ha ha' hf,
      scaling_chart hc ha ha' hf, ← add_mul, hadd]
  let σ : F →+* F := {
    toFun := fun x => f x / f 1
    map_one' := div_self hr
    map_mul' := by
      intro x y
      rw [div_mul_div_comm, ← hmul]
      field_simp
    map_zero' := by rw [hzero, zero_div]
    map_add' := fun x y => by rw [hadd, add_div]
  }
  refine ⟨f 1, σ, hr, fun x => ?_⟩
  change a • pt x = pt (f 1 * (f x / f 1))
  rw [mul_div_cancel₀ _ hr, hf]

theorem semilinear_swap (hc : Compatible K A) {j : MulAut K}
    (hj : j • infinity = pt (0 : F)) (hj' : j • pt (0 : F) = infinity) :
    ∃ (t : F) (σ : F →+* F), t ≠ 0 ∧ ∀ x : F, x ≠ 0 → j • pt x = pt (t / σ x) := by
  have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨w, hw⟩ := realize (reversal (-1) hn) (by simp [reversal, det_fin_two_of])
  let a := MulAut.conj w * j
  have hi : a • infinity = (infinity : A) := by
    unfold a
    rw [mul_smul, hj, hc, hw, rev_zero]
  have hz : a • pt (0 : F) = pt 0 := by
    unfold a
    rw [mul_smul, hj', hc, hw, rev_inf]
  obtain ⟨r, σ, hr, ha⟩ := semilinear_chart hc hi hz
  refine ⟨-1 / r, σ, div_ne_zero hn hr, fun x hx => ?_⟩
  have he := ha x
  unfold a at he
  rw [mul_smul, hc, hw] at he
  rw [← rev_sq hn (j • pt x), he, rev_pt hn (mul_ne_zero hr ((map_ne_zero σ).mpr hx))]
  congr 1
  field_simp

omit [MulAction (MulAut PSL(2,F)) (Line F)] in
private theorem fixed_free_field {t : F} {σ : F →+* F} (ht : t ≠ 0)
    (hsq : ∀ x : F, x ≠ 0 → t / σ (t / σ x) = x)
    (hfree : ∀ x : F, x ≠ 0 → t / σ x ≠ x) : (∀ x, σ x = x) ∧ ¬ IsSquare t := by
  have hfix : σ t = t := by
    have h := hsq 1 one_ne_zero
    rw [map_one, div_one, div_eq_one_iff_eq ((map_ne_zero σ).mpr ht)] at h
    exact h.symm
  have hi : Function.Involutive σ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have h := hsq x hx
    rw [map_div₀, hfix, div_div_cancel₀ ht] at h
    exact h
  have hid (x : F) : σ x = x := by
    by_contra hx
    obtain ⟨y, hy⟩ := norm_exists σ hi hx hfix
    have hy' : y ≠ 0 := fun he => ht (by rw [← hy, he, zero_mul])
    exact hfree y hy' ((div_eq_iff ((map_ne_zero σ).mpr hy')).mpr hy.symm)
  refine ⟨hid, ?_⟩
  rintro ⟨x, hx⟩
  have hx' : x ≠ 0 := fun he => ht (by rw [hx, he, zero_mul])
  exact hfree x hx' (by rw [hid, div_eq_iff hx', hx])

/-- A fixed-point-free involution swapping infinity and zero has a
linear representative of nonsquare parameter. -/
theorem fixed_free_swap (hc : Compatible K A) {j : MulAut K} (hj2 : j * j = 1)
    (hj : j • infinity = pt (0 : F)) (hfree : ∀ i : A, j • i ≠ i) :
    ∃ (t : F) (ht : t ≠ 0), ¬ IsSquare t ∧ ∀ i : A, j • i = reversal t ht • i := by
  have hj' : j • pt (0 : F) = infinity := by rw [← hj, ← mul_smul, hj2, one_smul]
  obtain ⟨t, σ, ht, hs⟩ := semilinear_swap hc hj hj'
  have hsq (x : F) (hx : x ≠ 0) : t / σ (t / σ x) = x := by
    apply pt_injective
    rw [← hs _ (div_ne_zero ht ((map_ne_zero σ).mpr hx)), ← hs x hx, ← mul_smul, hj2, one_smul]
  have hne (x : F) (hx : x ≠ 0) : t / σ x ≠ x :=
    fun he => hfree (pt x) (by rw [hs x hx, he])
  obtain ⟨hid, hns⟩ := fixed_free_field ht hsq hne
  refine ⟨t, ht, hns, fun i => ?_⟩
  rcases cases_line i with rfl | ⟨x, rfl⟩
  · rw [hj, rev_inf]
  by_cases hx : x = 0
  · rw [hx, hj', rev_zero]
  rw [hs x hx, hid, rev_pt ht hx]

end Palomar.Projective
