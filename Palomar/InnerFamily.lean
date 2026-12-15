module

public import Palomar.InnerCentral
import Mathlib.Tactic.Group

/-!
# An abelian family of displacements

All conjugates of an odd-order inner mapping inverted by an involution
step commute with each other when the conjugating permutations are powers
of the left translation by that involution.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
  {a : Q} (h : L.inv a = a)
  {u : Perm Q} (hu : u ∈ L.inn)
  (ht : L.coreStep ha a * u * (L.coreStep ha a)⁻¹ = u⁻¹)
  (ho : Odd (orderOf u))

include h hu ht ho

omit hu ho in
theorem double_inverted :
    let p := L.left a ^ 2
    let t := L.coreStep ha a
    t * (p * u * p⁻¹) * t⁻¹ = (p * u * p⁻¹)⁻¹ := by
  have hc : Commute (L.coreStep ha a) (L.left a) := by
    rw [L.coreStep_translations ha, h]
    exact (Commute.refl _).mul_left (L.commute_left_right ha a).symm.inv_left
  change L.coreStep ha a * (L.left a ^ 2 * u * (L.left a ^ 2)⁻¹) * _ = _
  rw [← conj_mul, ← conj_mul, (hc.pow_right 2).mul_inv_cancel, ht,
    ← conj_inv, (hc.pow_right 2).mul_inv_cancel, conj_inv]

variable (hi : Function.Injective (L.coreStep ha))

include hi

theorem even_step_commute (k : ℕ) :
    let l := L.left a
    let w := (l ^ 2) ^ k * u * ((l ^ 2) ^ k)⁻¹
    w ∈ L.inn ∧ L.coreStep ha a * w * (L.coreStep ha a)⁻¹ = w⁻¹ ∧
      Odd (orderOf w) ∧ Commute w u ∧ Commute w (l * u * l⁻¹) := by
  let l := L.left a
  let p := l ^ 2
  let X := l * u * l⁻¹
  induction k with
  | zero =>
    have h' := (L.odd_inner_pair ha h hu ht ho).choose_spec.2.2.2
    simpa only [pow_zero, inv_one, _root_.one_mul, _root_.mul_one] using
      And.intro hu ⟨ht,ho,Commute.refl u,h'⟩
  | succ k ih =>
    let v := p ^ k * u * (p ^ k)⁻¹
    obtain ⟨hv,htv,hov,hvu,hvX⟩ := ih
    have he : p ^ (k+1) * u * (p ^ (k+1))⁻¹ = p * v * p⁻¹ := by
      unfold v
      rw [pow_succ']
      group
    change p ^ k * u * (p ^ k)⁻¹ ∈ L.inn at hv
    dsimp only
    rw [he]
    have hp : p ∈ L.inn := L.left_sq_mem h
    refine ⟨L.inn.mul_mem (L.inn.mul_mem hp hv) (L.inn.inv_mem hp),
      L.double_inverted ha h htv, ?_,
      (L.commute_odd_double ha h hu hv ht htv ho hov hvu.symm hi).symm, ?_⟩
    · change Odd (orderOf (MulAut.conj p v))
      rwa [MulEquiv.orderOf_eq]
    · obtain ⟨hh,hx⟩ := L.commute_mixed ha h hv hu htv ht hov ho hvu
      have hc := congrArg (MulAut.conj l) hx.symm
      have he' : l * (l * v * l⁻¹) * l⁻¹ = p * v * p⁻¹ := by unfold p; rw [sq]; group
      rw [MulAut.conj_apply, conjugate_commutatorElement, he',
        MulAut.conj_apply, hh.mul_inv_cancel, hvX.commutator_eq] at hc
      exact commutatorElement_eq_one_iff_commute.mp hc

theorem step_power_commute (k : ℕ) :
    Commute u (L.left a ^ k * u * (L.left a ^ k)⁻¹) := by
  rcases Nat.even_or_odd k with h₁|h₁
  · obtain ⟨i,rfl⟩ := h₁
    rw [← two_mul, pow_mul]
    exact (L.even_step_commute ha h hu ht ho hi i).2.2.2.1.symm
  · obtain ⟨i,rfl⟩ := h₁.exists_bit1
    obtain ⟨hv,htv,hov,hvu,hvX⟩ := L.even_step_commute ha h hu ht ho hi i
    have hx := (L.commute_mixed ha h hu hv ht htv ho hov hvu.symm).2
    rw [hvX.symm.commutator_eq] at hx
    rw [pow_succ', pow_mul]
    simpa only [mul_inv_rev, mul_assoc] using commutatorElement_eq_one_iff_commute.mp hx

theorem step_zpower_commute (k : ℤ) :
    Commute u (L.left a ^ k * u * (L.left a ^ k)⁻¹) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      L.step_power_commute ha h hu ht ho hi n
  | negSucc n =>
    have hc := (L.step_power_commute ha h hu ht ho hi (n+1)).symm.conj
      ((L.left a ^ (n+1))⁻¹)
    rw [zpow_negSucc]
    simpa only [_root_.inv_inv, ← mul_assoc, inv_mul_cancel, _root_.one_mul,
      mul_inv_cancel_right, inv_mul_cancel_right] using hc

/-- Any two conjugates by powers of this translation commute. -/
theorem step_family_commute (i j : ℤ) :
    Commute (L.left a ^ i * u * (L.left a ^ i)⁻¹)
      (L.left a ^ j * u * (L.left a ^ j)⁻¹) := by
  have hc := (L.step_zpower_commute ha h hu ht ho hi (j-i)).conj (L.left a ^ i)
  rw [show L.left a ^ i * (L.left a ^ (j-i) * u * (L.left a ^ (j-i))⁻¹) *
      (L.left a ^ i)⁻¹ = L.left a ^ j * u * (L.left a ^ j)⁻¹ by
        rw [show j-i = -i+j by omega, zpow_add, zpow_neg]; group] at hc
  exact hc

end Palomar.Loop
