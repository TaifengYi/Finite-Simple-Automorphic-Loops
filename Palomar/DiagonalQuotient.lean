module

public import Palomar.DiagonalPower
public import Palomar.InnerDirections
import Mathlib.Tactic.Group

/-!
# Odd points inverted by the step of a loop involution

The step `P_c` of a loop involution inverts a point `x` precisely when
`c x` is an involution. On this set the inner mapping comparing the two
translations at `x` is conjugate to its label step.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
    {c : Q} (hc : L.inv c = c)

include hc

theorem step_inverts_iff {x : Q} :
    L.coreStep ha c x = L.inv x ↔ L.inv (L.mul c x) = L.mul c x := by
  refine ⟨fun h => ?_, L.step_inverts_factor ha hc⟩
  have htr : L.right c * L.coreStep ha c = L.left c := by
    rw [L.coreStep_translations ha, hc, (L.commute_left_right ha c).symm.left_comm,
      mul_inv_cancel, _root_.mul_one]
  have he := Equiv.congr_fun htr x
  rw [Perm.mul_apply, h, right_apply, left_apply] at he
  rw [L.aaip ha, hc, he]

/-- A step and the corresponding inner mapping agree up to one conjugation. -/
theorem twist_of_step_inverted {x : Q} (hx : L.coreStep ha c x = L.inv x) :
    L.twist x = L.left c * L.coreStep ha x * (L.left c)⁻¹ := by
  rw [← L.twist_factor ha hc ((L.step_inverts_iff ha hc).mp hx), L.coreStep_left ha,
    mul_assoc, L.coreStep_mul_self ha hc, _root_.mul_one]

/-- Each odd point inverted by `P_c` arises as a left quotient of points
on the orbit of `c` under a suitable odd-order inner mapping. -/
theorem exists_step_rotation (hi : Function.Injective (L.coreStep ha)) {x : Q}
    (hx : L.coreStep ha c x = L.inv x) (ho : Odd (orderOf (L.coreStep ha x))) :
    ∃ u ∈ L.inn, L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹ ∧
      Odd (orderOf u) ∧ (L.left c)⁻¹ (u c) = x := by
  let v := L.twist x
  have hv : v ∈ L.inn := L.twist_mem ha x
  have h' := L.twist_of_step_inverted ha hc hx
  have hov : Odd (orderOf v) := by
    unfold v
    rwa [h', ← MulAut.conj_apply, MulEquiv.orderOf_eq]
  have htv : L.coreStep ha c * v * (L.coreStep ha c)⁻¹ = v⁻¹ := by
    have hlt : Commute (L.coreStep ha c) (L.left c) := by
      rw [L.coreStep_translations ha c, hc]
      exact (Commute.refl _).mul_left (L.commute_left_right ha c).symm.inv_left
    unfold v
    rw [h', ← conj_mul, ← conj_mul, hlt.mul_inv_cancel, hlt.inv_right.mul_inv_cancel,
      ← L.coreStep_equivariant ha (L.coreStep_mem_inn ha hc), hx, L.coreStep_inverse ha,
      ← conj_inv]
  obtain ⟨k,hk⟩ := hov.exists_bit1
  let u := v ^ (k+1)
  have hu : u ∈ L.inn := L.inn.pow_mem hv _
  have ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹ := by
    change MulAut.conj _ (v ^ (k+1)) = _
    rw [map_pow, MulAut.conj_apply, htv, inv_pow]
  refine ⟨u,hu,ht,hov.of_dvd_nat (orderOf_pow_dvd _),?_⟩
  apply Perm.inv_eq_iff_eq.mpr
  apply hi
  apply mul_right_cancel (b := L.coreStep ha c)
  rw [left_apply, L.twist_factor ha hc ((L.step_inverts_iff ha hc).mp hx)]
  have he : v ^ (k + 1 + (k+1)) = v := by
    rw [show k + 1 + (k+1) = orderOf v + 1 by omega, pow_succ, pow_orderOf_eq_one,
      _root_.one_mul]
  exact (L.step_of_square_root ha hc hv htv he).2

variable {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)

include hu ht

theorem step_quotient :
    L.coreStep ha ((L.left c)⁻¹ (u c)) = (L.left c)⁻¹ * u ^ 2 * L.left c := by
  have hq : L.mul c ((L.left c)⁻¹ (u c)) = u c := (L.left c).apply_symm_apply _
  have h : L.inv (L.mul c ((L.left c)⁻¹ (u c))) = L.mul c ((L.left c)⁻¹ (u c)) := by
    rw [hq]
    have hj := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
    exact (Equiv.congr_fun hj.eq c).trans (congrArg u hc)
  have he := (L.twist_of_step_inverted ha hc ((L.step_inverts_iff ha hc).mpr h)).symm
  rw [← L.twist_factor ha hc h, hq, L.coreStep_equivariant ha hu] at he
  have h' : u * L.coreStep ha c * u⁻¹ * L.coreStep ha c = u ^ 2 := by
    have ht' : L.coreStep ha c * u⁻¹ * L.coreStep ha c = u := by
      have htc := mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)
      conv_lhs => arg 2; rw [htc]
      rw [← conj_inv, ht, _root_.inv_inv]
    rw [mul_assoc, mul_assoc, ← mul_assoc (L.coreStep ha c), ht', sq]
  rw [h'] at he
  rw [← he]
  group

theorem power_step_quotient (hi : Function.Injective (L.coreStep ha)) (n : ℤ) :
    (L.left c)⁻¹ ((u ^ n) c) = L.power ((L.left c)⁻¹ (u c)) n := by
  have htn : L.coreStep ha c * u ^ n * (L.coreStep ha c)⁻¹ = (u ^ n)⁻¹ := by
    change MulAut.conj _ _ = _
    rw [map_zpow, MulAut.conj_apply, ht, inv_zpow]
  apply hi
  rw [L.step_quotient ha hc (L.inn.zpow_mem hu n) htn, L.coreStep_power ha,
    L.step_quotient ha hc hu ht]
  have he : (u ^ n) ^ 2 = (u ^ 2) ^ n := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [he]
  simpa only [MulAut.conj_apply, _root_.inv_inv] using
    map_zpow (MulAut.conj (L.left c)⁻¹) (u ^ 2) n

end Palomar.Loop
