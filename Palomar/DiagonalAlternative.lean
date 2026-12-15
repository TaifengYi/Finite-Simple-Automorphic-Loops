module

public import Palomar.DiagonalFamily
public import Palomar.PowerTransport
public import Palomar.DiagonalPower
import Mathlib.Tactic.Group

/-!
# Power identities on the fixed set of two directions

For `u` of odd order inverted by the step at an involution `c`, write
`X = L_c u L_c⁻¹` and `U = L_c² u L_c⁻²`. At every point where `U u⁻¹`
acts trivially, right translation by the point with step `X` respects powers.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

include ha

/-- The displacement argument for powers needs the commutation property
only at the point at which the two right translations are compared. -/
theorem right_power_of_displacement_at {x : Q} {m : ℤ}
    (ho : L.power x (2*m+1) = L.e) (z : Q)
    (hc : Commute (L.right x * (L.right (L.inv x))⁻¹)
      ((L.left z)⁻¹ * (L.right x * (L.right (L.inv x))⁻¹) * L.left z))
    (n : ℤ) : L.right (L.power x n) z = (L.right x ^ n) z := by
  let s := L.right x * (L.right (L.inv x))⁻¹
  let T := (L.left z)⁻¹ * s * L.left z
  have he : s (L.inv x) = T (L.inv x) := by
    have hs : s * L.right (L.inv x) = L.right x := inv_mul_cancel_right _ _
    have ht : s (L.inv x) = x := by
      simpa only [Perm.mul_apply, right_apply, L.one_mul] using Equiv.congr_fun hs L.e
    unfold T
    rw [ht, Perm.mul_apply, Perm.mul_apply, Perm.eq_inv_iff_eq]
    exact (Equiv.congr_fun hs z).symm
  have hk : (s ^ (m+1)) (L.inv x) = L.e := by
    rw [← L.power_neg_one, L.displacement_zpow_shift ha,
      show -1 + 2 * (m+1) = 2*m+1 by omega, ho]
  have hpow (i : ℤ) : (s ^ i) z = L.mul z (L.power x (2*i)) := by
    have hp := commute_powers_apply hc he (i + (m+1))
    have hh : (T ^ (m+1)) (L.inv x) = L.e := (commute_powers_apply hc he _).symm.trans hk
    change (s ^ (i+(m+1))) (L.inv x) = (T ^ (i+(m+1))) (L.inv x) at hp
    rw [zpow_add s i, zpow_add T i, Perm.mul_apply, Perm.mul_apply, hk, hh] at hp
    have hT : T ^ i = (L.left z)⁻¹ * s ^ i * L.left z := by
      simpa only [MulAut.conj_apply, _root_.inv_inv, T] using
        (map_zpow (MulAut.conj (L.left z)⁻¹) s i).symm
    have hsi : (s ^ i) L.e = L.power x (2*i) := by
      simpa only [L.power_zero, zero_add] using L.displacement_zpow_shift ha x i 0
    rw [hT, hsi, Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one, Perm.eq_inv_iff_eq] at hp
    exact hp.symm
  have hx : L.power x (2*(m+1)) = x := by
    rw [show 2*(m+1) = 2*m+1+1 by omega, L.power_add ha, ho, L.one_mul, L.power_one]
  have hR : (s ^ (m+1)) z = L.right x z := by rw [hpow,hx]; rfl
  have hsr : Commute s (L.right x) := by
    have h : Commute (L.right (L.inv x)) (L.right x) := by
      simpa only [L.power_one, L.power_neg_one] using L.commute_right_power ha x (-1) 1
    exact (Commute.refl _).mul_left h.inv_left
  have h := commute_powers_apply (hsr.zpow_left (m+1)) hR n
  rw [← zpow_mul, hpow, ← mul_assoc, L.power_mul ha, hx] at h
  exact h

variable [Finite Q] {c : Q} (hc : L.inv c = c) {u : Perm Q}
    (hu : u ∈ L.inn) (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (hi : Function.Injective (L.coreStep ha))

include hc hu ht ho hi

/-- A right displacement along the odd direction at `y` commutes with
its conjugate by left translation at any point fixed by `U u⁻¹`. -/
theorem commute_at_rotation_fixed {y : Q}
    (hy : L.coreStep ha y = L.left c * u * (L.left c)⁻¹) {z : Q}
    (hz : (L.left c ^ 2 * u * (L.left c ^ 2)⁻¹ * u⁻¹) z = z) :
    let r := L.right y * (L.right (L.inv y))⁻¹
    Commute r ((L.left z)⁻¹ * r * L.left z) := by
  let X := L.left c * u * (L.left c)⁻¹
  let U := L.left c ^ 2 * u * (L.left c ^ 2)⁻¹
  let d := U * u⁻¹
  let s := u * X
  obtain ⟨b,hb,hu',hx,h⟩ := L.odd_inner_pair ha hc hu ht ho
  have hU : U = L.twist y := by
    have hey : y = L.mul c b := hi (hy.trans hx)
    unfold U
    rw [hey, hu', L.twist_conj ha hc hb]
  have he : L.right y * (L.right (L.inv y))⁻¹ = d * s := by
    change _ = U * u⁻¹ * (u * (L.left c * u * (L.left c)⁻¹))
    rw [mul_assoc, inv_mul_cancel_left, hU, ← hy, twist, L.coreStep_translations ha,
      mul_assoc, inv_mul_cancel_left]
  have hm : d ∈ L.inn := by
    rw [show d = U * u⁻¹ from rfl,hU]
    exact L.inn.mul_mem (L.twist_mem ha y) (L.inn.inv_mem hu)
  have hl := (L.commute_translations (ha _ (L.inn_le_mlt hm) (L.inn_fix hm)) hz).1
  have hUu : Commute U u := (L.step_power_commute ha hc hu ht ho hi 2).symm
  have hUX : Commute U X := by
    simpa only [zpow_one, zpow_ofNat, pow_one] using L.step_family_commute ha hc hu ht ho hi 2 1
  have hds : Commute d s := (hUu.mul_right hUX).mul_left
    (((Commute.refl u).mul_right h).inv_left)
  have hT : Commute ((L.left z)⁻¹ * s * L.left z) U := by
    simpa only [zpow_ofNat] using L.commute_displacement_family ha hc hu ht ho hi z 2
  have h' := L.right_displacement_centralizes ha hc hu ht ho hi z
  have hTd : Commute ((L.left z)⁻¹ * s * L.left z) d := hT.mul_right h'.1.inv_right
  have hTs := h'.1.mul_right h'.2
  dsimp only
  rw [he, show (L.left z)⁻¹ * (d * s) * L.left z =
      d * ((L.left z)⁻¹ * s * L.left z) by
    rw [← mul_assoc, hl.inv_right.symm.eq]
    simp only [mul_assoc]]
  exact ((Commute.refl d).mul_left hds.symm).mul_right (hTd.symm.mul_left hTs.symm)

/-- Right powers agree at every point fixed by the difference between
the initial inner mapping and its second conjugate. -/
theorem right_power_of_rotation {y : Q}
    (hy : L.coreStep ha y = L.left c * u * (L.left c)⁻¹) {z : Q}
    (hz : (L.left c ^ 2 * u * (L.left c ^ 2)⁻¹ * u⁻¹) z = z) (n : ℤ) :
    L.right (L.power y n) z = (L.right y ^ n) z := by
  obtain ⟨k,hk⟩ := ho.exists_bit1
  have hp : L.power y (2 * (k : ℤ) + 1) = L.e := by
    apply hi
    rw [L.coreStep_power ha, hy, ← MulAut.conj_apply, ← map_zpow,
      show 2 * (k : ℤ) + 1 = (orderOf u : ℤ) by omega, zpow_natCast,
      pow_orderOf_eq_one, map_one, L.coreStep_e]
  exact L.right_power_of_displacement_at ha hp z (L.commute_at_rotation_fixed ha hc hu ht ho hi hy hz) n

end Palomar.Loop
