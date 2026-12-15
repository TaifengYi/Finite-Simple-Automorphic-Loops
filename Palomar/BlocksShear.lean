module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transvections in special linear groups

We work first in a finite-dimensional vector space without choosing a
basis. The transvections of a given center, together with the identity,
form an elementary abelian subgroup normalized by the point stabilizer.
-/

@[expose] public section

open Module Subgroup

namespace Palomar.Shear

abbrev PSL (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  SpecialLinearGroup F V ⧸ center (SpecialLinearGroup F V)

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {u v : V} {f g : Dual F V}

local notation "S" => SpecialLinearGroup F V

noncomputable def trans (h : f u = 0) : S :=
  ⟨LinearEquiv.transvection h, LinearEquiv.transvection.det_eq_one h⟩

theorem trans_smul (h : f u = 0) (x : V) : trans h • x = x + f x • u := rfl

def IsTransvection (x : S) : Prop := ∃ (u : V) (f : Dual F V) (h : f u = 0), x = trans h

theorem ext {x y : S} (h : ∀ z : V, x • z = y • z) : x = y :=
  SpecialLinearGroup.ext _ _ h

theorem trans_eq_one (h : f u = 0) : trans h = 1 ↔ u = 0 ∨ f = 0 := by
  constructor
  · intro he
    by_cases hf : f = 0
    · exact Or.inr hf
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_ne_zero hf 1
    have h' := trans_smul h w
    rw [he, one_smul, hw, one_smul] at h'
    exact Or.inl (add_left_cancel (h'.symm.trans (add_zero w).symm))
  · rintro (hu | hf)
    · exact ext fun z => by rw [trans_smul, hu, smul_zero, add_zero, one_smul]
    · exact ext fun z => by rw [trans_smul, hf, LinearMap.zero_apply, zero_smul,
        add_zero, one_smul]

theorem trans_add (h : f u = 0) (h' : g u = 0) :
    trans h * trans h' = trans (show (f+g) u = 0 by simp [h, h']) := by
  apply ext
  intro x
  rw [mul_smul, trans_smul, trans_smul, trans_smul, map_add, map_smul, h,
    smul_zero, add_zero, LinearMap.add_apply, add_smul, add_assoc, add_comm (g x • u)]

theorem trans_inv (h : f u = 0) :
    (trans h)⁻¹ = trans (show (-f) u = 0 by simp [h]) := by
  apply inv_eq_of_mul_eq_one_right
  rw [trans_add, trans_eq_one]
  exact Or.inr (add_neg_cancel _)

theorem trans_pow (h : f u = 0) (n : ℕ) :
    (trans h)^n = trans (show (n • f) u = 0 by simp [h]) := by
  induction n with
  | zero =>
    rw [pow_zero, eq_comm, trans_eq_one]
    exact Or.inr (zero_smul ℕ f)
  | succ n ih =>
    rw [pow_succ, ih, trans_add]
    apply ext
    intro x
    rw [trans_smul, trans_smul, succ_nsmul]

theorem trans_pow_char (h : f u = 0) : (trans h)^(ringChar F) = 1 := by
  rw [trans_pow, trans_eq_one]
  right
  rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

/-- Root group with a common center. -/
def centerGroup (F : Type*) [Field F] [Module F V] (u : V) : Subgroup (SpecialLinearGroup F V) where
  carrier := {x | ∃ (f : Dual F V) (h : f u = 0), x = trans h}
  one_mem' := ⟨0, rfl, ((trans_eq_one _).mpr (Or.inr rfl)).symm⟩
  mul_mem' := by
    rintro x y ⟨f, h, rfl⟩ ⟨g, h', rfl⟩
    exact ⟨f+g, by simp [h,h'], trans_add h h'⟩
  inv_mem' := by
    rintro x ⟨f, h, rfl⟩
    exact ⟨-f, by simp [h], trans_inv h⟩

theorem centerGroup_p (F : Type*) [Field F] [Module F V] (u : V) :
    IsPGroup (ringChar F) (centerGroup F u) := by
  rintro ⟨x, f, h, rfl⟩
  exact ⟨1, by rw [pow_one]; exact Subtype.ext (trans_pow_char h)⟩

theorem centerGroup_normalized {x : S} (hx : x • u = u) :
    x ∈ normalizer (centerGroup F u : Set S) := by
  have step (y : S) (hy : y • u = u) (z : S) (hz : z ∈ centerGroup F u) :
      y * z * y⁻¹ ∈ centerGroup F u := by
    obtain ⟨f, h, rfl⟩ := hz
    let l := f.comp y.val.symm.toLinearMap
    have hl : l u = 0 := by
      change f (y⁻¹ • u) = 0
      rw [inv_smul_eq_iff.mpr hy.symm, h]
    refine ⟨l, hl, ext fun v => ?_⟩
    rw [mul_smul, mul_smul, trans_smul, smul_add, smul_inv_smul, smul_comm y, hy, trans_smul]
    rfl
  exact mem_normalizer_iff.mpr fun z => ⟨step x hx z, fun hz => by
    simpa [mul_assoc] using step x⁻¹ (inv_smul_eq_iff.mpr hx.symm) _ hz⟩

theorem centerGroup_le_sylow {P : Sylow (ringChar F) S} (h : ∀ x ∈ P, x • u = u) :
    centerGroup F u ≤ (P : Subgroup S) := by
  have hn : (P : Subgroup S) ≤ normalizer (centerGroup F u : Set S) :=
    fun x hx => centerGroup_normalized (h x hx)
  have hp := (centerGroup_p F u).to_sup_of_normal_left' P.isPGroup hn
  exact sup_eq_right.mp (P.maximal_isPGroup.eq_of_ge hp le_sup_right)

/-- Commuting with every root of center `u` forces an element fixing
`u` to induce the identity on the quotient by the line through `u`. -/
theorem trans_of_centralizing {x : S} (hu : u ≠ 0) (hx : x • u = u)
    (hc : ∀ z ∈ centerGroup F u, Commute x z) : IsTransvection x := by
  have all (g : Dual F V) (hg : g u = 0) (v : V) : g (x • v) = g v := by
    have he := congrArg (fun z : S => z • v) (hc (trans hg) ⟨g, hg, rfl⟩).eq
    change (x * trans hg) • v = (trans hg * x) • v at he
    rw [mul_smul, mul_smul, trans_smul, trans_smul, smul_add, smul_comm x, hx] at he
    exact smul_left_injective F hu (add_left_cancel he.symm)
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one F hu
  let l := a.comp x.val.toLinearMap - a
  have hl : l u = 0 := by
    change a (x • u) - a u = 0
    rw [hx, sub_self]
  refine ⟨u, l, hl, ext fun v => ?_⟩
  rw [trans_smul]
  by_contra hne
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero F (sub_ne_zero.mpr hne)
  have he := all (g - g u • a) (by simp [ha]) v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
  apply hg
  rw [map_sub, map_add, map_smul g (l v) u, smul_eq_mul, sub_eq_zero]
  change g (x • v) = g v + (a (x • v) - a v) * g u
  rw [sub_mul, mul_comm _ (g u), mul_comm (a v), ← add_sub_assoc, add_comm,
    add_sub_assoc, ← he, add_sub_cancel]

end Palomar.Shear
