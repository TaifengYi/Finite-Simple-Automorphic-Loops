module

public import Palomar.InnerRotation
public import Palomar.Hom
import Mathlib.Tactic.Group

/-!
# Equal products along a two-power separation

Consider two pairs of loop involutions `(a,d)` and `(b,f)`. Suppose that
both pairs have the same product of label steps, and that the same power
of this permutation takes each first point to its partner. If the product
of the steps at `a,b` has two-power order, then `a d = b f`.

We descend to the image of the label map whenever it is noninjective,
and otherwise restrict to the fixed subloop of a central involution.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

section Hom

variable {Q Y : Type*} {L : Loop Q} {M : Loop Y} {r : Q → Y} (hr : L.Hom M r)

include hr

theorem Hom.map_inv (x : Q) : r (L.inv x) = M.inv (r x) := by
  symm
  exact M.inv_eq_of_mul_eq (by rw [← hr, L.mul_inv, hr.map_one])

theorem Hom.map_coreStep (ha : L.Automorphic) (hm : M.Automorphic) (a x : Q) :
    r (L.coreStep ha a x) = M.coreStep hm (r a) (r x) := by
  rw [L.coreStep_translations ha, M.coreStep_translations hm, Perm.mul_apply, Perm.mul_apply,
    left_apply, left_apply, hr, ← hr.map_inv]
  congr 1
  apply (M.right (r (L.inv a))).injective
  rw [Perm.inv_def, Perm.inv_def, Equiv.apply_symm_apply, right_apply, ← hr]
  exact congrArg r ((L.right (L.inv a)).apply_symm_apply x)

theorem Hom.map_step_prod (ha : L.Automorphic) (hm : M.Automorphic) (a b x : Q) (n : ℕ) :
    r (((L.coreStep ha a * L.coreStep ha b) ^ n) x) =
      ((M.coreStep hm (r a) * M.coreStep hm (r b)) ^ n) (r x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hr.map_coreStep ha hm,
      hr.map_coreStep ha hm, ih, Perm.mul_apply, Perm.mul_apply]

end Hom

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- Conditions on two pairs of involutions separated by a two-power step. -/
structure StepRectangle (a b d f : Q) (k n : ℕ) : Prop where
  first : L.inv a = a
  second : L.inv b = b
  third : L.inv d = d
  fourth : L.inv f = f
  step : L.coreStep ha d * L.coreStep ha a = L.coreStep ha f * L.coreStep ha b
  moveFirst : ((L.coreStep ha d * L.coreStep ha a) ^ k) a = d
  moveSecond : ((L.coreStep ha f * L.coreStep ha b) ^ k) b = f
  span : (L.coreStep ha b * L.coreStep ha a) ^ (2 ^ n) = 1

namespace StepRectangle

variable {L ha} {Y : Type*} {M : Loop Y} (hm : M.Automorphic)
  {r : Q → Y} (hr : L.Hom M r) {a b d f : Q} {k n : ℕ}

include hr

theorem image (hs : Function.Surjective r) (h : L.StepRectangle ha a b d f k n) :
    M.StepRectangle hm (r a) (r b) (r d) (r f) k n := by
  refine ⟨by rw [← hr.map_inv, h.first], by rw [← hr.map_inv, h.second],
    by rw [← hr.map_inv, h.third], by rw [← hr.map_inv, h.fourth], ?_,
    by rw [← hr.map_step_prod ha hm, h.moveFirst],
    by rw [← hr.map_step_prod ha hm, h.moveSecond], ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := hs y
    have h' := congrArg (fun p : Perm Q => r (p x)) h.step
    simpa only [Perm.mul_apply, hr.map_coreStep ha hm] using h'
  · ext y
    obtain ⟨x, rfl⟩ := hs y
    rw [← hr.map_step_prod ha hm, h.span]
    rfl

theorem preimage (hi : Function.Injective r)
    (h : M.StepRectangle hm (r a) (r b) (r d) (r f) k n) : L.StepRectangle ha a b d f k n := by
  refine ⟨hi (by rw [hr.map_inv, h.first]), hi (by rw [hr.map_inv, h.second]),
    hi (by rw [hr.map_inv, h.third]), hi (by rw [hr.map_inv, h.fourth]), ?_,
    hi (by rw [hr.map_step_prod ha hm, h.moveFirst]),
    hi (by rw [hr.map_step_prod ha hm, h.moveSecond]), ?_⟩
  · ext x
    apply hi
    simpa only [Perm.mul_apply, hr.map_coreStep ha hm] using Equiv.congr_fun h.step (r x)
  · ext x
    apply hi
    rw [hr.map_step_prod ha hm, h.span]
    rfl

end StepRectangle

variable {a b d f : Q} {k n : ℕ}

theorem step_product_conj (h : L.inv a = a) (d : Q) :
    L.coreStep ha (L.mul a d) =
      L.left a * (L.coreStep ha d * L.coreStep ha a) * (L.left a)⁻¹ := by
  have ht := L.coreStep_translations ha a
  rw [h] at ht
  have hc : Commute (L.left a) (L.coreStep ha a) := by
    rw [ht]
    exact (Commute.refl _).mul_right (L.commute_left_right ha a).inv_right
  rw [L.coreStep_left ha, ← conj_mul, hc.mul_inv_cancel]

theorem step_product_power (h : L.inv a = a)
    (he : ((L.coreStep ha d * L.coreStep ha a) ^ k) a = d) :
    (L.coreStep ha (L.mul a d) ^ k) L.e = L.mul a d := by
  rw [L.step_product_conj ha h]
  change (((MulAut.conj (L.left a)) (L.coreStep ha d * L.coreStep ha a)) ^ k) L.e = _
  rw [← map_pow, MulAut.conj_apply, Perm.mul_apply, Perm.mul_apply]
  change L.mul a (((L.coreStep ha d * L.coreStep ha a) ^ k) (L.inv a)) = _
  rw [h, he]

theorem step_fiber_invariant :
    L.Invariant (fun x y => Set.rangeFactorization (L.coreStep ha) x =
      Set.rangeFactorization (L.coreStep ha) y) := by
  intro g hg x y h
  have hx : L.coreStep ha x = L.coreStep ha y := congrArg Subtype.val h
  have he : L.label ha x = L.label ha y := mul_right_cancel hx
  apply Subtype.ext
  change L.coreStep ha (g x) = L.coreStep ha (g y)
  rw [coreStep, coreStep, L.label_equivariant ha hg, L.label_equivariant ha hg, he]

namespace StepRectangle

section Group

variable {G : Type*} [Group G]

private theorem half_turn {v : G} (hn : v ^ (2 ^ n) = 1) :
    v = 1 ∨ ∃ j : ℕ, v ^ j ≠ 1 ∧ v ^ j * v ^ j = 1 := by
  induction n with
  | zero => exact Or.inl (by simpa using hn)
  | succ i ih =>
    by_cases hi : v ^ (2 ^ i) = 1
    · exact ih hi
    · exact Or.inr ⟨2 ^ i, hi, by rwa [pow_succ, pow_mul, sq] at hn⟩

private theorem pair_inverts {s t : G} (hs : s * s = 1) (ht : t * t = 1) :
    s * (s * t) * s⁻¹ = (s * t)⁻¹ ∧ t * (s * t) * t⁻¹ = (s * t)⁻¹ := by
  have hs' := mul_eq_one_iff_eq_inv.mp hs
  have ht' := mul_eq_one_iff_eq_inv.mp ht
  rw [← mul_assoc, hs, _root_.one_mul, mul_inv_rev, ← ht', mul_assoc,
    mul_assoc, ht, _root_.mul_one, ← hs']
  exact ⟨rfl,rfl⟩

private theorem commute_mul_of_invert {s t v : G} (hs : s * v * s⁻¹ = v⁻¹)
    (ht : t * v * t⁻¹ = v⁻¹) : Commute (s * t) v := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [mul_inv_rev, mul_assoc s, mul_assoc s, ← mul_assoc (t * v), ht,
    ← mul_assoc, ← conj_inv, hs, _root_.inv_inv]

private theorem commute_pow_of_invert {s v : G} (hs : s * v * s⁻¹ = v⁻¹)
    {j : ℕ} (he : v ^ j * v ^ j = 1) : Commute (v ^ j) s := by
  symm
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj s (v ^ j) = _
  rw [map_pow, MulAut.conj_apply, hs, inv_pow, ← mul_eq_one_iff_eq_inv.mp he]

end Group

variable {L ha} (h : L.StepRectangle ha a b d f k n)

include h

/-- When the labels are distinct there is a proper fixed subloop carrying
the same four points. -/
theorem fixed (hi : Function.Injective (L.coreStep ha)) (hne : a ≠ b) :
    ∃ z ∈ L.inn, z ≠ 1 ∧ z a = a ∧ z b = b ∧ z d = d ∧ z f = f := by
  let p := L.coreStep ha
  let v := p b * p a
  let u := p d * p a
  have ha' := L.coreStep_mul_self ha h.first
  have hb' := L.coreStep_mul_self ha h.second
  have hva := pair_inverts hb' ha'
  rcases half_turn h.span with hv|⟨j,hj,he⟩
  · exact (hne (hi (mul_left_cancel (hb'.trans hv.symm)).symm)).elim
  let z := v ^ j
  have hm : z ∈ L.inn := L.inn.pow_mem (L.inn.mul_mem (L.coreStep_mem_inn ha h.second)
    (L.coreStep_mem_inn ha h.first)) j
  have hfix (x : Q) (hx : Commute z (p x)) : z x = x :=
    hi ((L.coreStep_equivariant ha hm _).trans hx.mul_inv_cancel)
  have hza : Commute z (p a) := commute_pow_of_invert hva.2 he
  have hzb : Commute z (p b) := commute_pow_of_invert hva.1 he
  have hua := (pair_inverts (L.coreStep_mul_self ha h.third) ha').2
  have hub : p b * u * (p b)⁻¹ = u⁻¹ := by
    unfold u p
    rw [h.step]
    exact (pair_inverts (L.coreStep_mul_self ha h.fourth) hb').2
  have hzu : Commute z u := (commute_mul_of_invert hub hua).pow_left j
  refine ⟨z,hm,hj,hfix _ hza,hfix _ hzb,hfix d ?_,hfix f ?_⟩
  · have hu : u * p a = p d := by unfold u p; rw [mul_assoc, ha', _root_.mul_one]
    rw [← hu]
    exact hzu.mul_right hza
  · have hu : u * p b = p f := by unfold u p; rw [h.step, mul_assoc, hb', _root_.mul_one]
    rw [← hu]
    exact hzu.mul_right hzb

end StepRectangle

/-- Equal products in a rectangle of four involutions. -/
theorem step_rectangle_eq [Finite Q] (h : L.StepRectangle ha a b d f k n) :
    L.mul a d = L.mul b f := by
  classical
  induction hN : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | ind N ih =>
    by_cases hi : Function.Injective (L.coreStep ha)
    · by_cases he : a = b
      · rw [← h.moveFirst, ← h.moveSecond, h.step, he]
      obtain ⟨z,hz,hne,h₁,h₂,h₃,h₄⟩ := h.fixed hi he
      let S := {x | z x = x}
      have hc : ∀ ⦃x y⦄, x ∈ S → y ∈ S → L.mul x y ∈ S := by
        intro x y hx hy
        change z x = x at hx
        change z y = y at hy
        exact (ha z (L.inn_le_mlt hz) (L.inn_fix hz) _ _).trans (by rw [hx,hy])
      let M := L.restrict S (L.inn_fix hz) hc
      have hf : M.Hom L Subtype.val := fun _ _ => rfl
      have hm := automorphic_of_injective ha _ Subtype.val_injective hf
      have hR : M.StepRectangle hm ⟨a,h₁⟩ ⟨b,h₂⟩ ⟨d,h₃⟩ ⟨f,h₄⟩ k n :=
        StepRectangle.preimage ha hf Subtype.val_injective h
      have hlt : Nat.card S < N := by
        have : ¬ Function.Surjective (Subtype.val : S → Q) := by
          intro hs
          apply hne
          ext x
          obtain ⟨y,rfl⟩ := hs x
          exact y.property
        let _ := Fintype.ofFinite Q
        let _ := Fintype.ofFinite S
        rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective this
      exact congrArg Subtype.val (ih _ hlt M hm hR rfl)
    · let r := Set.rangeFactorization (L.coreStep ha)
      have hs : Function.Surjective r := Set.rangeFactorization_surjective
      let M := L.ofSurjective r hs (L.step_fiber_invariant ha)
      have hf : L.Hom M r := L.hom_ofSurjective r hs (L.step_fiber_invariant ha)
      have hm := automorphic_of_surjective ha _ hs hf
      have hR := StepRectangle.image hm hf hs h
      have hlt : Nat.card (Set.range (L.coreStep ha)) < N := by
        have : ¬ Function.Injective r := fun he => hi fun _ _ hxy => he (Subtype.ext hxy)
        let _ := Fintype.ofFinite Q
        let _ := Fintype.ofFinite (Set.range (L.coreStep ha))
        rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_surjective_not_injective r hs this
      have he : r (L.mul a d) = r (L.mul b f) := by
        rw [hf, hf]
        exact ih _ hlt M hm hR rfl
      have hp : L.coreStep ha (L.mul a d) = L.coreStep ha (L.mul b f) :=
        congrArg Subtype.val he
      rw [← L.step_product_power ha h.first h.moveFirst,
        ← L.step_product_power ha h.second h.moveSecond, hp]

variable {u : Perm Q}

theorem step_of_square_root (h : L.inv a = a) (hu : u ∈ L.inn)
    (ht : L.coreStep ha a * u * (L.coreStep ha a)⁻¹ = u⁻¹) (hk : u ^ (k+k) = u) :
    L.inv ((u ^ k) a) = (u ^ k) a ∧ L.coreStep ha ((u ^ k) a) * L.coreStep ha a = u := by
  have hm := L.inn.pow_mem hu k
  have he : L.coreStep ha a * u ^ k * (L.coreStep ha a)⁻¹ = (u ^ k)⁻¹ := by
    change (MulAut.conj _) _ = _
    rw [map_pow, MulAut.conj_apply, ht, inv_pow]
  constructor
  · have h' := Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hm) (L.inn_fix hm)).eq a
    rw [Perm.mul_apply, Perm.mul_apply, inversion_apply, inversion_apply, h] at h'
    exact h'.symm
  · rw [L.coreStep_equivariant ha hm]
    conv_lhs => arg 2; rw [mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha h)]
    rw [mul_assoc, mul_assoc, ← mul_assoc (L.coreStep ha a), ← conj_inv, he,
      _root_.inv_inv, ← pow_add, hk]

/-- Two involutions separated by a two-power step induce the same
double conjugation on every odd-order inner mapping inverted by both. -/
theorem double_conj_two [Finite Q] (h₁ : L.inv a = a) (h₂ : L.inv b = b)
    (hu : u ∈ L.inn) (ht : L.coreStep ha a * u * (L.coreStep ha a)⁻¹ = u⁻¹)
    (ht' : L.coreStep ha b * u * (L.coreStep ha b)⁻¹ = u⁻¹) (ho : Odd (orderOf u))
    (hn : (L.coreStep ha b * L.coreStep ha a) ^ (2 ^ n) = 1) :
    L.left a ^ 2 * u * (L.left a ^ 2)⁻¹ = L.left b ^ 2 * u * (L.left b ^ 2)⁻¹ := by
  obtain ⟨j,hj⟩ := ho.exists_bit1
  let k := j+1
  have hk : u ^ (k+k) = u := by
    rw [show k+k = orderOf u + 1 by unfold k; omega, pow_succ, pow_orderOf_eq_one, _root_.one_mul]
  obtain ⟨hd,hda⟩ := L.step_of_square_root ha h₁ hu ht hk
  obtain ⟨hf,hfb⟩ := L.step_of_square_root ha h₂ hu ht' hk
  have hR : L.StepRectangle ha a b ((u ^ k) a) ((u ^ k) b) k n :=
    ⟨h₁,h₂,hd,hf,hda.trans hfb.symm,by rw [hda], by rw [hfb],hn⟩
  have ha' := L.twist_conj ha h₁ hd
  have hb' := L.twist_conj ha h₂ hf
  rw [hda, L.step_rectangle_eq ha hR] at ha'
  rw [hfb] at hb'
  exact ha'.trans hb'.symm

end Palomar.Loop
