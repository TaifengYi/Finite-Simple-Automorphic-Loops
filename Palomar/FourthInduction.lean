module

public import Palomar.FourCoset
public import Palomar.SquarePair
import Mathlib.Tactic.Group

/-!
# Products of squares at two-power distance

If t and t d are squares of coset elements and d has two-power order, d
centralizes each odd-order element inverted by t. We first reduce the
order by squaring d. We then rule out two real odd-order elements, first
a commutator centralized by t, then a difference centralized by t d.
-/

@[expose] public section

namespace Palomar.Diagonal.FourCoset

open scoped commutatorElement

variable {T : Type*} [Group T] [Finite T] {α : MulAut T} {t : T} (h : FourCoset α t)

include h

private theorem central_step {d u : T} (hd : t * d * t = d⁻¹)
    (ho : Odd (orderOf u)) (hu : t * u * t = u⁻¹) (h₂ : Commute (d ^ 2) u)
    (hr : NoRealOdd (t * d)) : Commute d u := by
  let v := d * u * d⁻¹
  have ht := inv_eq_of_mul_eq_one_right h.sq_one
  have huv : d * u * d⁻¹ = v := rfl
  have hvu : d * v * d⁻¹ = u := by
    calc
      _ = d ^ 2 * u * (d ^ 2)⁻¹ := by simp only [v, sq, mul_inv_rev, mul_assoc]
      _ = u := by rw [h₂.eq, mul_inv_cancel_right]
  have hi : d⁻¹ * u * d = v := by
    rw [← hvu]
    group
  have htu : t * u * t⁻¹ = u⁻¹ := by rw [ht, hu]
  have htd : t * d * t⁻¹ = d⁻¹ := by rw [ht, hd]
  have htv : t * v * t⁻¹ = v⁻¹ := by
    rw [← huv, ← conj_mul, ← conj_mul, ← conj_inv, htu, htd]
    rw [huv, inv_inv, ← hi]
    group
  have hp : Commute ⁅u,v⁆ u ∧ Commute ⁅u,v⁆ v := by
    apply square_pair t d u h.sq_one hd ho hu h₂
    intro x
    have hc := h.splitting.displacement_commutator x
    rw [h.square] at hc
    exact hc
  have hz : Odd (orderOf ⁅u,v⁆) := by
    apply ho.of_dvd_nat
    rw [orderOf_dvd_iff_pow_eq_one, hp.1.symm.commutatorElement_pow_left, pow_orderOf_eq_one]
    simp
  have hfix : t * ⁅u,v⁆ * t⁻¹ = ⁅u,v⁆ := by
    calc
      _ = ⁅u⁻¹,v⁻¹⁆ := by
        simp only [commutatorElement_def, ← conj_mul, ← conj_inv, htu, htv]
      _ = u⁻¹ * v⁻¹ * ⁅u,v⁆ * (u⁻¹ * v⁻¹)⁻¹ := by
        simp only [commutatorElement_def]
        group
      _ = _ := by rw [(hp.1.inv_right.mul_right hp.2.inv_right).symm.eq, mul_inv_cancel_right]
  have hrev : d * ⁅u,v⁆ * d⁻¹ = ⁅u,v⁆⁻¹ := by
    rw [commutatorElement_inv]
    simp only [commutatorElement_def, ← conj_mul, ← conj_inv, huv, hvu]
  have hc : Commute u v :=
    commutatorElement_eq_one_iff_commute.mp (h.no_real _ hz hfix d hrev)
  have hov : v ^ orderOf u = 1 := by
    rw [← huv, ← MulAut.conj_apply, ← map_pow, pow_orderOf_eq_one, map_one]
  have hw : Odd (orderOf (u⁻¹ * v)) := by
    apply ho.of_dvd_nat
    rw [orderOf_dvd_iff_pow_eq_one, hc.inv_left.mul_pow, hov, inv_pow,
      pow_orderOf_eq_one, inv_one, one_mul]
  have hw' : d * (u⁻¹ * v) * d⁻¹ = (u⁻¹ * v)⁻¹ := by
    rw [mul_inv_rev u⁻¹ v, inv_inv, ← conj_mul, ← conj_inv, huv, hvu]
  have htw : t * (u⁻¹ * v) * t⁻¹ = (u⁻¹ * v)⁻¹ := by
    rw [mul_inv_rev u⁻¹ v, inv_inv, ← conj_mul, ← conj_inv, htu, htv, inv_inv, hc.inv_right.eq]
  have hts : t * d * (u⁻¹ * v) * (t * d)⁻¹ = u⁻¹ * v := by
    calc
      _ = t * (d * (u⁻¹ * v) * d⁻¹) * t⁻¹ := by group
      _ = _ := by rw [hw', ← conj_inv, htw, inv_inv]
  have he : u = v := inv_mul_eq_one.mp (hr _ hw hts d hw')
  exact mul_inv_eq_iff_eq_mul.mp (huv.trans he.symm)

/-- Products of squares of two-power order centralize all odd-order
elements inverted by the first square. -/
theorem centralize {d : T} (n : ℕ) (hn : d ^ (2 ^ n : ℕ) = 1)
    (hs : ∃ β : MulAut T, FourCoset β (t * d))
    (u : T) (ho : Odd (orderOf u)) (hu : t * u * t = u⁻¹) : Commute d u := by
  induction n generalizing d with
  | zero =>
    have hh : d = 1 := by simpa using hn
    rw [hh]
    exact Commute.one_left _
  | succ n ih =>
    obtain ⟨β,hβ⟩ := hs
    have hd : t * d * t = d⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [mul_assoc (t * d)]
      exact hβ.sq_one
    apply h.central_step hd ho hu _ hβ.no_real
    apply ih
    · rw [← pow_mul, ← pow_succ']
      exact hn
    · have he : t * d ^ 2 = d⁻¹ * t * (d⁻¹)⁻¹ := by
        rw [inv_inv, ← hd]
        rw [sq, mul_assoc (t * d) t, h.sq_one, mul_one, mul_assoc]
      rw [he]
      exact h.conjugate _

end Palomar.Diagonal.FourCoset
