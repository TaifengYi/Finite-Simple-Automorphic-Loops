module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Ring

/-!
# Recognition of a 3-cycle in an alternating group

In degrees five and at least seven, even after allowing a factor of two in the
centralizer order, a product of two or more disjoint 3-cycles is
distinguishable from one 3-cycle. This proves that automorphisms preserve
3-cycles without assuming a description of the automorphism group.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup

namespace Palomar.Alternating

private theorem centralizer_bound_aux (m k : ℕ) (hk : 2 ≤ k) (hn : 7 ≤ m + k * 3) :
    2 * (m.factorial * 3 ^ k * k.factorial) < (m + k * 3 - 3).factorial * 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hm : 1 ≤ m := by omega
    rw [show m + 2 * 3 - 3 = m + 3 by omega, Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1),
      Nat.factorial_succ m, Nat.factorial_two]
    calc
      _ = 36 * m.factorial := by ring
      _ < 72 * m.factorial := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.factorial_pos _)
      _ = 4 * (3 * (2 * m.factorial)) * 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 3 (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right m.factorial (by omega))))
  | succ k hk ih =>
    by_cases h7 : 7 ≤ m + k * 3
    · let t := m + k * 3 - 3
      have ht : 3 * (k + 1) ≤ (t + 3) * (t + 2) * (t + 1) := by
        calc
          _ ≤ (t + 3) * 2 * 1 := by unfold t; omega
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by unfold t; omega)) (by omega)
      rw [show m + (k + 1) * 3 - 3 = t + 3 by unfold t; omega, Nat.factorial_succ (t + 2),
        Nat.factorial_succ (t + 1), Nat.factorial_succ t, Nat.factorial_succ k, pow_succ]
      calc
        _ = 2 * (m.factorial * 3 ^ k * k.factorial) * (3 * (k + 1)) := by ring
        _ < t.factorial * 3 * (3 * (k + 1)) :=
          Nat.mul_lt_mul_of_pos_right (ih h7) (by omega)
        _ ≤ t.factorial * 3 * ((t + 3) * (t + 2) * (t + 1)) := Nat.mul_le_mul_left _ ht
        _ = _ := by ring
    · have hk' : k = 2 := by omega
      have hm : m = 0 := by omega
      subst k m
      decide

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- For a three-cycle, the full symmetric centralizer order is at most twice
the full centralizer order of its image under any automorphism of the alternating group. -/
private theorem centralizer_compare [Nontrivial A]
    (φ : MulAut (alternatingGroup A)) (x : alternatingGroup A) :
    Nat.card (centralizer {(x : Perm A)}) ≤
      2 * Nat.card (centralizer {((φ x : alternatingGroup A) : Perm A)}) := by
  let H := alternatingGroup A
  let K := centralizer {(x : Perm A)}
  let M := centralizer {((φ x : alternatingGroup A) : Perm A)}
  have hi : H.relIndex K ≤ 2 := by
    have h := (alternatingGroup A).relIndex_dvd_index_of_normal K
    rw [alternatingGroup.index_eq_two] at h
    exact Nat.le_of_dvd (by decide) h
  let i : (H ⊓ K : Subgroup (Perm A)) → alternatingGroup A := fun t => ⟨t.1, t.2.1⟩
  have hcomm (t : (H ⊓ K : Subgroup (Perm A))) : Commute (i t) x := by
    apply Commute.of_map (alternatingGroup A).subtype_injective
    exact mem_centralizer_singleton_iff.mp t.2.2
  let f : (H ⊓ K : Subgroup (Perm A)) → M := fun t =>
    ⟨φ (i t), mem_centralizer_singleton_iff.mpr (((hcomm t).map φ).map H.subtype)⟩
  have hf : Function.Injective f := by
    intro a b h
    have he₀ := congrArg Subtype.val h
    have he : φ (i a) = φ (i b) := Subtype.ext he₀
    have he₁ := congrArg Subtype.val (φ.injective he)
    exact Subtype.ext he₁
  rw [← H.relIndex_mul_card K]
  exact Nat.mul_le_mul hi (Nat.card_le_card_of_injective f hf)

/-- Automorphisms of an alternating group on five or at least seven letters
map three-cycles to three-cycles. -/
theorem map_three_cycle (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A)
    (φ : MulAut (alternatingGroup A)) {x : alternatingGroup A}
    (hx : (x : Perm A).IsThreeCycle) : (φ x : Perm A).IsThreeCycle := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let y : Perm A := φ x
  have hy : orderOf y = 3 := by
    unfold y
    rw [Subgroup.orderOf_coe, φ.orderOf_eq, ← Subgroup.orderOf_coe x, hx.orderOf]
  obtain ⟨k, hk⟩ := cycleType_prime_order (show (orderOf y).Prime by rw [hy]; exact Nat.prime_three)
  rw [hy] at hk
  cases k with
  | zero =>
    change y.cycleType = {3}
    simpa using hk
  | succ k =>
    have hycard : (k + 1 + 1) * 3 ≤ Fintype.card A := by
      have h := y.supportFinset.card_le_univ
      rw [← sum_cycleType, hk, Multiset.sum_replicate, smul_eq_mul] at h
      exact h
    have hc := centralizer_compare φ x
    change Nat.card (centralizer {(x : Perm A)}) ≤ 2 * Nat.card (centralizer {y}) at hc
    rw [nat_card_centralizer, nat_card_centralizer, hx.cycleType, hk] at hc
    simp [-Multiset.replicate_succ, Multiset.sum_replicate, Multiset.prod_replicate, Multiset.toFinset_replicate,
      Multiset.count_replicate] at hc
    have hb := centralizer_bound_aux (Fintype.card A - (k + 1 + 1) * 3) (k + 1 + 1)
      (by omega) (by omega)
    rw [Nat.sub_add_cancel hycard] at hb
    exact False.elim (hb.not_ge hc)

end Palomar.Alternating
