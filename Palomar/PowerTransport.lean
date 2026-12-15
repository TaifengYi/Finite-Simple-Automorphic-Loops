module

public import Palomar.InnerRotation

/-!
# Powers of a displacement

If a permutation commutes with its conjugates by every left translation
and agrees with a right displacement on the whole loop, powers of that
displacement are themselves right displacements with the same source.
For odd order this can upgrade a displacement to a translation.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q)

theorem commute_powers_apply {s t : Perm Q} (hc : Commute s t) {x : Q} (he : s x = t x)
    (n : ℤ) : (s ^ n) x = (t ^ n) x := by
  have h : (t⁻¹ * s) x = x := by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact he
  have h' := Perm.zpow_apply_eq_self_of_apply_eq_self h n
  rwa [hc.symm.inv_left.mul_zpow, inv_zpow, Perm.mul_apply, Perm.inv_eq_iff_eq] at h'

/-- An entire orbit of points with prescribed right translations. -/
theorem displacement_powers {s : Perm Q}
    (hc : ∀ z, Commute s ((L.left z)⁻¹ * s * L.left z)) {a b : Q}
    (he : s * L.right a = L.right b) (n : ℤ) :
    L.right ((s ^ n) a) = s ^ n * L.right a := by
  ext z
  have ht : s a = b := by
    simpa only [Perm.mul_apply, right_apply, L.one_mul] using Equiv.congr_fun he L.e
  have h : s a = ((L.left z)⁻¹ * s * L.left z) a := by
    rw [ht, Perm.mul_apply, Perm.mul_apply, Perm.eq_inv_iff_eq]
    exact (Equiv.congr_fun he z).symm
  have hp := commute_powers_apply (hc z) h n
  have hpow : ((L.left z)⁻¹ * s * L.left z) ^ n =
      (L.left z)⁻¹ * (s ^ n) * L.left z := by
    simpa only [MulAut.conj_apply, _root_.inv_inv] using
      (map_zpow (MulAut.conj (L.left z)⁻¹) s n).symm
  rw [hpow, Perm.mul_apply, Perm.mul_apply, Perm.eq_inv_iff_eq] at hp
  exact hp

/-- Commutation with the left-translation conjugates propagates any known
displacement to a cyclic group of right translations if that orbit meets
the identity. -/
theorem right_displacement_alternative {s : Perm Q}
    (hc : ∀ z, Commute s ((L.left z)⁻¹ * s * L.left z)) {a b : Q}
    (he : s * L.right a = L.right b) {k : ℤ} (hk : (s ^ k) a = L.e) (n : ℤ) :
    L.right ((s ^ n) L.e) = s ^ n := by
  have h := L.displacement_powers hc he (n+k)
  rw [zpow_add, Perm.mul_apply, hk, mul_assoc, ← L.displacement_powers hc he k, hk,
    L.right_e, _root_.mul_one] at h
  exact h

variable (ha : L.Automorphic)

include ha

theorem displacement_power_shift (x : Q) (m : ℤ) :
    (L.right x * (L.right (L.inv x))⁻¹) (L.power x m) = L.power x (m+2) := by
  have h : (L.right (L.inv x))⁻¹ (L.power x m) = L.power x (m+1) := by
    rw [Perm.inv_eq_iff_eq, right_apply, ← L.power_neg_one, ← L.power_add ha]
    congr 1
    omega
  rw [Perm.mul_apply, h, right_apply, show m + 2 = (m + 1) + 1 by omega,
    L.power_add ha x (m+1), L.power_one]

theorem displacement_zpow_shift (x : Q) (n m : ℤ) :
    ((L.right x * (L.right (L.inv x))⁻¹) ^ n) (L.power x m) = L.power x (m+2*n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + i by omega, zpow_one_add, Perm.mul_apply, ih, L.displacement_power_shift ha]
    congr 1
    omega
  | pred i ih =>
    rw [show - (i : ℤ) - 1 = -1 + -i by omega, zpow_add, zpow_neg_one, Perm.mul_apply,
      ih, Perm.inv_eq_iff_eq, L.displacement_power_shift ha]
    congr 1
    omega

/-- In odd order the powers of the right translation are the right
translations by the powers of the point. -/
theorem right_power_of_displacement {x : Q} {m : ℤ} (ho : L.power x (2*m+1) = L.e)
    (hc : ∀ z, Commute (L.right x * (L.right (L.inv x))⁻¹)
      ((L.left z)⁻¹ * (L.right x * (L.right (L.inv x))⁻¹) * L.left z))
    (n : ℤ) : L.right (L.power x n) = L.right x ^ n := by
  let s := L.right x * (L.right (L.inv x))⁻¹
  have h : s * L.right (L.inv x) = L.right x := inv_mul_cancel_right _ _
  have ht : (s ^ (m+1)) (L.inv x) = L.e := by
    rw [← L.power_neg_one, L.displacement_zpow_shift ha,
      show -1 + 2 * (m + 1) = 2*m+1 by omega, ho]
  have he := L.right_displacement_alternative hc h ht
  have hx : L.power x (2*(m+1)) = x := by
    rw [show 2*(m+1) = 2*m+1+1 by omega, L.power_add ha, ho, L.one_mul, L.power_one]
  have he' (i : ℤ) : L.right (L.power x (2*i)) = s ^ i := by
    have hi := he i
    have hs : (s ^ i) L.e = L.power x (2*i) := by
      simpa only [L.power_zero, zero_add] using L.displacement_zpow_shift ha x i 0
    rw [hs] at hi
    exact hi
  have hrt : L.right x = s ^ (m+1) := by simpa only [hx] using he' (m+1)
  rw [hrt, ← zpow_mul, ← he', ← mul_assoc, L.power_mul ha, hx]

end Palomar.Loop
