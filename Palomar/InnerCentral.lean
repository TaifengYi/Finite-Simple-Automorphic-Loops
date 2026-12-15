module

public import Palomar.InnerPolar
import Mathlib.Tactic.Group

/-!
# Centralizers of odd-order inner mappings

For a loop involution `a`, conjugating an odd-order inner mapping inverted
by its step by the square of left translation does not change its centralizer
in the inner mapping group. The two-power part is controlled by descent and
the odd part by polarization.
-/

@[expose] public section

namespace Palomar

open Equiv
open scoped commutatorElement

namespace Difference

variable {G : Type*} [Group G]

theorem odd_power_root {x : G} (ho : Odd (orderOf x)) (n : ℕ) :
    ∃ k : ℕ, (x ^ k) ^ (2 ^ n) = x := by
  obtain ⟨i,hi⟩ := ho.exists_bit1
  have hx : (x ^ (i+1)) ^ 2 = x := by
    rw [← pow_mul, show (i+1)*2 = orderOf x + 1 by omega,
      pow_succ, pow_orderOf_eq_one, one_mul]
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*(i+1), ?_⟩
    rw [pow_succ, pow_mul x k _, pow_mul _ (2 ^ n) 2, ← pow_mul (x ^ k) (i+1) (2^n),
      Nat.mul_comm (i+1), pow_mul, hk, hx]

/-- Separate a commutator with an involution into an odd-order displacement
and a displacement of two-power order. -/
theorem factor_two [Finite G] {t : G} (ht : t * t = 1) (g : G) :
    ∃ j n : ℕ, Odd (orderOf (⁅g,t⁆ ^ j)) ∧ ⁅(⁅g,t⁆ ^ j)⁻¹ * g,t⁆ ^ (2 ^ n) = 1 := by
  let v := ⁅g,t⁆
  obtain ⟨n,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos v).ne'
  have ho : Odd (orderOf (v ^ (2 ^ n))) := by
    apply hm.of_dvd_nat
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← he, pow_orderOf_eq_one]
  obtain ⟨k,hk⟩ := odd_power_root ho (n+1)
  let j := 2 ^ n * k
  let w := v ^ j
  have hw : Odd (orderOf w) := by
    unfold w j
    rw [pow_mul]
    exact ho.of_dvd_nat (orderOf_pow_dvd _)
  have hw' : (w ^ 2) ^ (2 ^ n) = v ^ (2 ^ n) := by
    unfold w j
    rw [pow_mul, ← pow_mul, ← pow_succ']
    exact hk
  have hinv : t * w * t⁻¹ = w⁻¹ := by
    change MulAut.conj t (⁅g,t⁆ ^ j) = _
    rw [map_pow, MulAut.conj_apply, inverted ht, inv_pow]
  have hc : Commute v w := (Commute.refl v).pow_right j
  have hf : ⁅w⁻¹ * g,t⁆ = v * (w ^ 2)⁻¹ := by
    calc
      _ = w⁻¹ * v * (t * w * t⁻¹) := by
        unfold v
        simp only [commutatorElement_def]
        group
      _ = _ := by rw [hinv, hc.inv_right.symm.eq, mul_assoc, sq, mul_inv_rev]
  refine ⟨j,n,hw,?_⟩
  change ⁅w⁻¹ * g,t⁆ ^ (2 ^ n) = 1
  rw [hf, ((hc.pow_right 2).inv_right).mul_pow, inv_pow, hw', mul_inv_cancel]

end Difference

namespace Loop

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
  {a : Q} (h : L.inv a = a)
  {u : Perm Q} (hu : u ∈ L.inn)
  (ht : L.coreStep ha a * u * (L.coreStep ha a)⁻¹ = u⁻¹)
  (ho : Odd (orderOf u))

include h hu ht ho

theorem commute_double_two [Finite Q] {g : Perm Q} (hg : g ∈ L.inn) (hc : Commute g u)
    {n : ℕ} (hn : ⁅g,L.coreStep ha a⁆ ^ (2 ^ n) = 1) :
    Commute g (L.left a ^ 2 * u * (L.left a ^ 2)⁻¹) := by
  have hb : L.inv (g a) = g a := by
    have he := Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)).eq a
    rw [Perm.mul_apply, Perm.mul_apply, inversion_apply, inversion_apply, h] at he
    exact he.symm
  have hg' : L.left (g a) = g * L.left a * g⁻¹ := by
    symm
    apply mul_inv_eq_iff_eq_mul.mpr
    exact Equiv.ext (ha g (L.inn_le_mlt hg) (L.inn_fix hg) a)
  have ht' : L.coreStep ha (g a) * u * (L.coreStep ha (g a))⁻¹ = u⁻¹ := by
    rw [L.coreStep_equivariant ha hg]
    have he := congrArg (MulAut.conj g) ht
    simpa only [map_mul, map_inv, MulAut.conj_apply, hc.mul_inv_cancel] using he
  have hn' : (L.coreStep ha (g a) * L.coreStep ha a) ^ (2 ^ n) = 1 := by
    rw [L.coreStep_equivariant ha hg]
    rwa [commutatorElement_def, ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha h)] at hn
  have he := L.double_conj_two ha h hb hu ht ht' ho hn'
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← conj_mul, ← conj_mul, hc.mul_inv_cancel, ← conj_inv]
  have he' : g * L.left a ^ 2 * g⁻¹ = L.left (g a) ^ 2 := by
    change (MulAut.conj g) _ = _
    rw [map_pow, MulAut.conj_apply, hg']
  rw [he']
  exact he.symm

/-- The centralizer of an odd-order inner mapping inverted by an involution
also centralizes its conjugate by the square of the left translation. -/
theorem commute_double_of_commute [Finite Q] (hi : Function.Injective (L.coreStep ha))
    {g : Perm Q} (hg : g ∈ L.inn) (hc : Commute g u) :
    Commute g (L.left a ^ 2 * u * (L.left a ^ 2)⁻¹) := by
  let t := L.coreStep ha a
  let v := ⁅g,t⁆
  have ht' : t * t = 1 := L.coreStep_mul_self ha h
  obtain ⟨j,n,hj,hn⟩ := Difference.factor_two ht' g
  have hm : v ^ j ∈ L.inn := by
    have hm' : t ∈ L.inn := L.coreStep_mem_inn ha h
    apply L.inn.pow_mem
    unfold v
    rw [commutatorElement_def]
    exact L.inn.mul_mem (L.inn.mul_mem (L.inn.mul_mem hg hm') (L.inn.inv_mem hg))
      (L.inn.inv_mem hm')
  have hc' : Commute (v ^ j) u := by
    apply Commute.pow_left
    apply mul_inv_eq_iff_eq_mul.mp
    have ht'' : t⁻¹ * u * (t⁻¹)⁻¹ = u⁻¹ := by rw [← mul_eq_one_iff_eq_inv.mp ht']; exact ht
    have h₁ : g * t * g⁻¹ * u * (g * t * g⁻¹)⁻¹ = u⁻¹ := by
      have he := congrArg (MulAut.conj g) ht
      simpa only [map_mul, map_inv, MulAut.conj_apply, hc.mul_inv_cancel] using he
    change (g * t * g⁻¹ * t⁻¹) * u * (g * t * g⁻¹ * t⁻¹)⁻¹ = _
    rw [mul_inv_rev, mul_assoc (g * t * g⁻¹), mul_assoc (g * t * g⁻¹),
      ← mul_assoc (t⁻¹ * u), ht'', ← mul_assoc, ← conj_inv, h₁, _root_.inv_inv]
  have htj : t * (v ^ j) * t⁻¹ = (v ^ j)⁻¹ := by
    change MulAut.conj t (⁅g,t⁆ ^ j) = _
    rw [map_pow, MulAut.conj_apply, Difference.inverted ht', inv_pow]
  have h₁ := L.commute_odd_double ha h hm hu htj ht hj ho hc' hi
  have h₂ := L.commute_double_two ha h hu ht ho
    (L.inn.mul_mem (L.inn.inv_mem hm) hg) (hc'.inv_left.mul_left hc) hn
  simpa only [mul_inv_cancel_left] using h₁.mul_left h₂

/-- Equality of the two centralizers inside the inner mapping group. -/
theorem commute_double_iff [Finite Q] (hi : Function.Injective (L.coreStep ha))
    {g : Perm Q} (hg : g ∈ L.inn) :
    Commute g (L.left a ^ 2 * u * (L.left a ^ 2)⁻¹) ↔ Commute g u := by
  refine ⟨fun hc => ?_, L.commute_double_of_commute ha h hu ht ho hi hg⟩
  let p := L.left a ^ 2
  have hp : p ∈ L.inn := L.left_sq_mem h
  have step {x : Perm Q} (hx : Commute x (p * u * p⁻¹)) :
      Commute (p⁻¹ * x * (p⁻¹)⁻¹) u := by
    simpa only [_root_.inv_inv, inv_mul_cancel_left, ← mul_assoc, inv_mul_cancel,
      _root_.one_mul, inv_mul_cancel_right] using (Commute.conj_iff p⁻¹).mpr hx
  have all (n : ℕ) : Commute ((p⁻¹) ^ (n+1) * g * ((p⁻¹) ^ (n+1))⁻¹) u := by
    induction n with
    | zero => simpa only [pow_one, zero_add] using step hc
    | succ n ih =>
      have hm := L.inn.pow_mem (L.inn.inv_mem hp) (n+1)
      have h' := step (L.commute_double_of_commute ha h hu ht ho hi
        (L.inn.mul_mem (L.inn.mul_mem hm hg) (L.inn.inv_mem hm)) ih)
      rw [pow_succ' _ (n+1)]
      simpa only [mul_inv_rev, mul_assoc] using h'
  have he := all (orderOf p⁻¹ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos p⁻¹), pow_orderOf_eq_one, _root_.one_mul,
    inv_one, _root_.mul_one] at he
  exact he

end Loop

end Palomar
