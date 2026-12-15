module

public import Palomar.InnerFamily
import Mathlib.Tactic.Group

/-!
# Compatible odd-order directions at an involution

We record a criterion for the label step at a loop product to be the
product of the two label steps, and define the subgroups on which this
criterion will be applied.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- An abelian subgroup of odd-order inner mappings inverted by the
involution step, commuting with its translate. -/
structure SymmetricDirections (a : Q) (A : Subgroup (Perm Q)) : Prop where
  inner : A ≤ L.inn
  odd : ∀ x ∈ A, Odd (orderOf x)
  inverted : ∀ x ∈ A, L.coreStep ha a * x * (L.coreStep ha a)⁻¹ = x⁻¹
  comm : ∀ x ∈ A, ∀ y ∈ A, Commute x y
  mixed : ∀ x ∈ A, ∀ y ∈ A, Commute x (L.left a * y * (L.left a)⁻¹)

theorem twist_coreStep (x : Q) :
    L.twist x * L.coreStep ha x = L.right x * (L.right (L.inv x))⁻¹ := by
  rw [twist, L.coreStep_translations ha, mul_assoc, inv_mul_cancel_left]

include ha in
theorem commute_right_inverse (x : Q) : Commute (L.right x) (L.right (L.inv x)) := by
  simpa only [power_one, power_neg_one] using L.commute_right_power ha x 1 (-1)

/-- For an odd-order step, the two commutation hypotheses force
multiplicativity of the step and commutation with the opposite translations. -/
theorem coreStep_commuting_product (x y : Q) (ho : Odd (orderOf (L.coreStep ha x)))
    (hc : Commute (L.coreStep ha x) (L.coreStep ha y))
    (ht : Commute (L.twist x) (L.coreStep ha y)) :
    Commute (L.left y) (L.coreStep ha x) ∧ Commute (L.right x) (L.coreStep ha y) ∧
      L.coreStep ha (L.mul y x) = L.coreStep ha x * L.coreStep ha y := by
  let X := L.coreStep ha x
  let Y := L.coreStep ha y
  let W := L.left y * X * (L.left y)⁻¹
  have hR : Commute ((L.right (L.inv x))⁻¹ * L.right x) Y := by
    rw [(L.commute_right_inverse ha x).inv_right.symm.eq, ← L.twist_coreStep ha]
    exact ht.mul_left hc
  have he : L.right x * Y * (L.right x)⁻¹ =
      L.right (L.inv x) * Y * (L.right (L.inv x))⁻¹ := by
    have h := hR.mul_inv_cancel
    apply (MulAut.conj ((L.right (L.inv x))⁻¹)).injective
    simp only [MulAut.conj_apply, ← mul_assoc, inv_mul_cancel, _root_.one_mul,
      _root_.inv_inv, inv_mul_cancel_right]
    simpa only [mul_inv_rev, _root_.inv_inv, mul_assoc] using h
  have h₁ : W * Y = L.right x * Y * (L.right x)⁻¹ * X :=
    (L.coreStep_left ha y x).symm.trans (L.coreStep_right ha y x)
  have h₂ : W⁻¹ * Y = L.right x * Y * (L.right x)⁻¹ * X⁻¹ := by
    have h := (L.coreStep_left ha y (L.inv x)).symm.trans (L.coreStep_right ha y (L.inv x))
    rw [he]
    rw [L.coreStep_inverse ha, ← conj_inv] at h
    exact h
  have hw : W ^ 2 = X ^ 2 := by
    have he' : W * Y * X⁻¹ = W⁻¹ * Y * X := by
      rw [h₁, h₂, mul_inv_cancel_right, inv_mul_cancel_right]
    calc
      _ = W * (W * Y * X⁻¹) * X * Y⁻¹ := by rw [sq]; group
      _ = Y * X ^ 2 * Y⁻¹ := by rw [he', sq]; group
      _ = _ := (hc.symm.pow_right 2).mul_inv_cancel
  have hw' : W = X := by
    obtain ⟨k,hk⟩ := ho.exists_bit1
    have hpow (Z : Perm Q) (hZ : orderOf Z = 2*k+1) : (Z ^ 2) ^ (k+1) = Z := by
      rw [← pow_mul, show 2*(k+1) = orderOf Z + 1 by omega, pow_succ, pow_orderOf_eq_one,
        _root_.one_mul]
    have ho' : orderOf W = 2*k+1 := by
      change orderOf (MulAut.conj (L.left y) X) = _
      rw [MulEquiv.orderOf_eq]
      exact hk
    rw [← hpow W ho', hw, hpow X hk]
  have h' : L.right x * Y * (L.right x)⁻¹ = Y := by
    apply mul_right_cancel (b := X)
    rw [← h₁, hw']
    exact hc.eq
  exact ⟨mul_inv_eq_iff_eq_mul.mp hw', mul_inv_eq_iff_eq_mul.mp h',
    (L.coreStep_left ha y x).trans (congrArg (· * Y) hw')⟩

end Palomar.Loop
