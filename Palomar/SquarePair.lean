module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Transferring a central commutator through a commuting square

If the commutator of two elements centralizes both, the same holds after
removing a common commuting factor and raising both to a power. Applying this
to the displacement of $d u$ requires only that $d^2$ commute with $u$ and
that $u$ have odd order.
-/

@[expose] public section

namespace Palomar.Diagonal

open scoped commutatorElement

variable {T : Type*} [Group T]

private theorem central_pair_powers {a b z : T} (ha : Commute a z) (hb : Commute b z)
    (h : Commute ⁅a * z, b * z⁆ (a * z) ∧ Commute ⁅a * z, b * z⁆ (b * z)) (n : ℕ) :
    Commute ⁅a ^ n, b ^ n⁆ (a ^ n) ∧ Commute ⁅a ^ n, b ^ n⁆ (b ^ n) := by
  have he : ⁅a * z, b * z⁆ = ⁅a, b⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul,
      (hb.symm.mul_right (Commute.refl z)).commutator_eq, mul_one, mul_inv_cancel, one_mul,
      commutatorElement_mul_right_eq_mul_conj, ha.commutator_eq, mul_one,
      mul_inv_cancel_right]
  rw [he] at h
  have hz : Commute ⁅a, b⁆ z := ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left
  have h₁ : Commute ⁅a, b⁆ a := by simpa only [mul_inv_cancel_right] using h.1.mul_right hz.inv_right
  have h₂ : Commute ⁅a, b⁆ b := by simpa only [mul_inv_cancel_right] using h.2.mul_right hz.inv_right
  have hn : Commute b ⁅a ^ n, b⁆ := by
    rw [← h₁.symm.commutatorElement_pow_left]
    exact h₂.symm.pow_right n
  rw [← hn.commutatorElement_pow_right, ← h₁.symm.commutatorElement_pow_left]
  exact ⟨((h₁.pow_left n).pow_left n).pow_right n, ((h₂.pow_left n).pow_left n).pow_right n⟩

/-- A conjugate of an odd rotation forms a pair with central commutator
when the conjugator's square commutes with that rotation. -/
theorem square_pair (t d u : T) (ht : t * t = 1) (hd : t * d * t = d⁻¹)
    (ho : Odd (orderOf u)) (hu : t * u * t = u⁻¹) (h2 : Commute (d ^ 2) u)
    (hc : ∀ x : T, let a := t * x * t⁻¹ * x⁻¹
                   let b := x⁻¹ * a * x
                   Commute (a * b * a⁻¹ * b⁻¹) a ∧ Commute (a * b * a⁻¹ * b⁻¹) b) :
    let v := d * u * d⁻¹
    Commute (u * v * u⁻¹ * v⁻¹) u ∧ Commute (u * v * u⁻¹ * v⁻¹) v := by
  let v := d * u * d⁻¹
  let z := (d ^ 2)⁻¹
  have hd' := (Commute.refl d).pow_left 2
  have hv : Commute (d ^ 2) v := (hd'.mul_right h2).mul_right hd'.inv_right
  have ha : Commute ((v⁻¹) ^ 2) z := (hv.symm.inv_left.pow_left 2).inv_right
  have hb : Commute ((u⁻¹) ^ 2) z := (h2.symm.inv_left.pow_left 2).inv_right
  -- At x = d u the two displacements have the same commuting factor z.
  have he : t * (d * u) * t⁻¹ * (d * u)⁻¹ = (v⁻¹) ^ 2 * z := by
    rw [← conj_mul, inv_eq_of_mul_eq_one_right ht, hd, hu, ha.eq, sq (v⁻¹)]
    unfold v z
    group
  have hf : (d * u)⁻¹ * ((v⁻¹) ^ 2 * z) * (d * u) = (u⁻¹) ^ 2 * z := by
    rw [ha.eq, sq (v⁻¹)]
    calc
      _ = u⁻¹ * z * u⁻¹ := by
        unfold v z
        group
      _ = _ := by rw [mul_assoc, h2.inv_left.inv_right.eq, ← mul_assoc, sq (u⁻¹)]
  have h := hc (d * u)
  dsimp only at h
  rw [he, hf] at h
  -- If u has order 2n + 1, then its inverse square raised to n recovers u.
  obtain ⟨n, hn⟩ := ho.exists_bit1
  have hu' : ((u⁻¹) ^ 2) ^ n = u := by
    rw [← pow_mul, inv_pow, inv_eq_iff_mul_eq_one]
    rw [← pow_succ, ← hn, pow_orderOf_eq_one]
  have hv' : ((v⁻¹) ^ 2) ^ n = v := by
    simpa only [map_pow, map_inv, MulAut.conj_apply, v] using congrArg (MulAut.conj d) hu'
  have hp := central_pair_powers ha hb h n
  rw [hu', hv'] at hp
  change Commute ⁅u, v⁆ u ∧ Commute ⁅u, v⁆ v
  rw [← commutatorElement_inv]
  exact ⟨hp.2.inv_left, hp.1.inv_left⟩

end Palomar.Diagonal
