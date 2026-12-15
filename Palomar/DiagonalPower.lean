module

public import Palomar.InnerRotation

/-! # Inversion labels of powers -/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

theorem coreStep_apply_e (x : Q) : L.coreStep ha x L.e = L.mul x x := by
  have h : (L.right (L.inv x))⁻¹ L.e = x := Perm.inv_eq_iff_eq.mpr (L.mul_inv x).symm
  rw [L.coreStep_translations ha, Perm.mul_apply, h, left_apply]

theorem coreStep_power (x : Q) (n : ℤ) :
    L.coreStep ha (L.power x n) = L.coreStep ha x ^ n := by
  have h : Commute (L.left x) (L.coreStep ha x) := by
    rw [L.coreStep_translations ha]
    have he : Commute (L.left x) (L.right (L.inv x)) := by
      simpa only [L.power_one, L.power_neg_one] using L.commute_left_right_power ha x 1 (-1)
    exact (Commute.refl _).mul_right he.inv_right
  have hp (i : ℤ) (hi : L.coreStep ha (L.power x i) = L.coreStep ha x ^ i) :
      L.coreStep ha (L.power x (i + 1)) = L.coreStep ha x ^ (i + 1) := by
    rw [add_comm, L.power_one_add, L.coreStep_left ha, hi, (h.zpow_right i).mul_inv_cancel,
      add_comm, zpow_add_one]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => exact hp _ ih
  | pred i ih =>
    have he := ih
    rw [show -(i : ℤ) = 1 + (-(i : ℤ) - 1) by omega, L.power_one_add,
      L.coreStep_left ha, add_comm, zpow_add_one] at he
    apply (MulAut.conj (L.left x)).injective
    rw [MulAut.conj_apply, MulAut.conj_apply, (h.zpow_right _).mul_inv_cancel]
    exact mul_right_cancel he

end Palomar.Loop
