module

public import Palomar.DiagonalPair

/-!
# Coprime translations

A mixed commutator at points with the inverse property commutes with
both translations, so its order divides both orders. If all involution
translations square to the identity, a nontrivial odd rotation yields a
nonidentity right translation centralizing every such left translation.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

include ha

/-- Coprime translation orders force the mixed commutator to vanish. -/
theorem inverse_pair_coprime {x y : Q} (hx : L.InversePoint x) (hy : L.InversePoint y)
    (hp : Nat.Coprime (orderOf (L.right x)) (orderOf (L.left y))) :
    Commute (L.right x) (L.left y) := by
  obtain ⟨-,hr,hl,-⟩ := L.inverse_pair_commutes ha hx hy
  let k := ⁅L.right x, L.left y⁆
  have hd : orderOf k ∣ orderOf (L.right x) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold k
    rw [hr.symm.commutatorElement_pow_left, pow_orderOf_eq_one]
    simp
  have hd' : orderOf k ∣ orderOf (L.left y) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold k
    rw [hl.symm.commutatorElement_pow_right, pow_orderOf_eq_one]
    simp
  exact commutatorElement_eq_one_iff_commute.mp
    (orderOf_eq_one_iff.mp ((Nat.Coprime.of_dvd_left hd hp).eq_one_of_dvd hd'))

theorem inverse_point_of_left_square {c : Q} (hc : L.inv c = c)
    (hsq : L.left c ^ 2 = 1) : L.InversePoint c := by
  have hl : L.left c = (L.left c)⁻¹ := mul_eq_one_iff_eq_inv.mp (by rwa [← sq])
  have hr := congrArg (MulAut.conj (L.inversion ha)) hl
  rw [map_inv, MulAut.conj_apply, L.inversion_conj_left ha, hc] at hr
  exact ⟨by rwa [hc], by rwa [hc]⟩

/-- A nonidentity odd rotation supplies an odd-order right translation
at a point with the inverse property. -/
theorem exists_odd_inverse_point [Finite Q] {c : Q} (hc : L.inv c = c)
    (hi : Function.Injective (L.coreStep ha)) {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (hne : u ≠ 1) :
    ∃ x, x ≠ L.e ∧ L.InversePoint x ∧ Odd (orderOf (L.right x)) := by
  let x := (L.left c)⁻¹ (u c)
  have hx : L.coreStep ha c x = L.inv x := by
    have hq : L.mul c x = u c := (L.left c).apply_symm_apply _
    apply L.step_inverts_factor ha hc
    rw [hq]
    have hj := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
    exact (Equiv.congr_fun hj.eq c).trans (congrArg u hc)
  have he : L.coreStep ha x = MulAut.conj (L.left c)⁻¹ (u ^ 2) := by
    rw [MulAut.conj_apply, _root_.inv_inv]
    exact L.step_quotient ha hc hu ht
  have hx' : Odd (orderOf (L.coreStep ha x)) := by
    rw [he, MulEquiv.orderOf_eq]
    exact ho.of_dvd_nat (orderOf_pow_dvd _)
  refine ⟨x,?_,L.inverse_point_of_step_inverted ha hc hi hx hx',?_⟩
  · intro hxe
    rw [hxe, L.coreStep_e] at he
    have hsq : u ^ 2 = 1 := (MulAut.conj (L.left c)⁻¹).injective
      (he.symm.trans (map_one _).symm)
    exact hne (orderOf_eq_one_iff.mp
      ((Nat.coprime_two_right.mpr ho).eq_one_of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hsq)))
  · let n := orderOf (L.coreStep ha x)
    have hp : L.power x (n : ℤ) = L.e := by
      apply hi
      rw [L.coreStep_power ha, zpow_natCast, L.coreStep_e]
      exact pow_orderOf_eq_one _
    apply hx'.of_dvd_nat
    change orderOf (L.right x) ∣ n
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast,
      ← L.right_power_of_step_inverted ha hc hi hx hx', hp, L.right_e]

/-- A single nontrivial odd rotation suffices to produce a right translation
centralizing the left translations at all loop involutions. -/
theorem exists_right_centralizing_involutions [Finite Q] {c : Q} (hc : L.inv c = c)
    (hi : Function.Injective (L.coreStep ha)) {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (hne : u ≠ 1)
    (hsq : ∀ b, L.inv b = b → L.left b ^ 2 = 1) :
    ∃ x, x ≠ L.e ∧ ∀ b, L.inv b = b → Commute (L.right x) (L.left b) := by
  obtain ⟨x,hx,hix,hox⟩ := L.exists_odd_inverse_point ha hc hi hu ht ho hne
  refine ⟨x,hx,fun b hb => L.inverse_pair_coprime ha hix
    (L.inverse_point_of_left_square ha hb (hsq b hb)) ?_⟩
  exact Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr (hsq b hb))
    (Nat.coprime_two_right.mpr hox)

end Palomar.Loop
