module

public import Palomar.AlternatingAut
public import Mathlib.GroupTheory.Sylow

/-!
# Elementary counts for the exceptional alternating group

The two kinds of elements of order three in degree six have equal
centralizer orders. Counting them together allows us to recognize the
ten-point action intrinsically, including under exceptional automorphisms.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup Finset

namespace Palomar.Six

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem card (hb : Fintype.card B = 6) : Nat.card (alternatingGroup B) = 360 := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, hb]
  decide

theorem sylow_card {G : Type*} [Group G] [Finite G] {p k : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (h : p ^ k ∣ Nat.card G) (h' : ¬ p ^ (k + 1) ∣ Nat.card G) :
    Nat.card P = p ^ k := by
  rw [hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne'] at h h'
  rw [P.card_eq_multiplicity, show (Nat.card G).factorization p = k by omega]

theorem card_three (hb : Fintype.card B = 6) (P : Sylow 3 (alternatingGroup B)) :
    Nat.card P = 9 := by
  exact sylow_card (k := 2) P (by rw [card hb]; decide) (by rw [card hb]; decide)

theorem card_five (hb : Fintype.card B = 6) (P : Sylow 5 (alternatingGroup B)) :
    Nat.card P = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sylow_card (k := 1) P (by rw [card hb]; decide) (by rw [card hb]; decide)

private theorem bounded_cycles (hb : Fintype.card B = 6) {x : Perm B} {p : ℕ}
    (hp : p.Prime) (hx : orderOf x = p) :
    ∃ n : ℕ, (n+1) * p ≤ 6 ∧ x.cycleType = Multiset.replicate (n+1) p := by
  obtain ⟨n, hn⟩ := cycleType_prime_order (hx.symm ▸ hp : Nat.Prime (orderOf x))
  rw [hx] at hn
  have h := x.supportFinset.card_le_univ
  rw [← sum_cycleType, hn, Multiset.sum_replicate, smul_eq_mul, hb] at h
  exact ⟨n, h, hn⟩

theorem type_two (hb : Fintype.card B = 6) {x : alternatingGroup B} (hx : orderOf x = 2) :
    (x : Perm B).cycleType = {2,2} := by
  obtain ⟨n, hn, ht⟩ := bounded_cycles hb Nat.prime_two ((Subgroup.orderOf_coe x).trans hx)
  have hs := mem_alternatingGroup.mp x.property
  rw [sign_of_cycleType, ht] at hs
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact False.elim (by revert hs; decide)
  · simpa using ht
  · exact False.elim (by revert hs; decide)

theorem type_three (hb : Fintype.card B = 6) (x : Perm B) :
    orderOf x = 3 ↔ x.cycleType = {3} ∨ x.cycleType = {3,3} := by
  constructor
  · intro hx
    obtain ⟨n, hn, ht⟩ := bounded_cycles hb Nat.prime_three hx
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · left; simpa using ht
    · right; simpa using ht
  · intro h
    rw [← lcm_cycleType]
    rcases h with h | h <;> rw [h] <;> decide

theorem type_five (hb : Fintype.card B = 6) (x : Perm B) :
    orderOf x = 5 ↔ x.cycleType = {5} := by
  constructor
  · intro hx
    obtain ⟨n, hn, ht⟩ := bounded_cycles hb (by decide : Nat.Prime 5) hx
    have : n = 0 := by omega
    simpa [this] using ht
  · intro h
    rw [← lcm_cycleType, h]
    decide

private theorem count_even (p : ℕ) (h : ∀ x : Perm B, orderOf x = p → x ∈ alternatingGroup B) :
    Nat.card {x : alternatingGroup B // orderOf x = p} =
      #{x : Perm B | orderOf x = p} := by
  let f (x : {x : alternatingGroup B // orderOf x = p}) :
      {x : Perm B // orderOf x = p} := ⟨x.1, (Subgroup.orderOf_coe x.1).trans x.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have he := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext he)
    intro x
    let y : alternatingGroup B := ⟨x.1, h _ x.2⟩
    exact ⟨⟨y, (Subgroup.orderOf_coe y).symm.trans x.2⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem count_three (hb : Fintype.card B = 6) :
    Nat.card {x : alternatingGroup B // orderOf x = 3} = 80 := by
  rw [count_even 3 (B := B)]
  · simp_rw [type_three hb]
    rw [filter_or, card_union_of_disjoint, card_of_cycleType, card_of_cycleType, hb]
    · decide
    · exact disjoint_filter.mpr fun _ _ h h' => (by decide : ({3} : Multiset ℕ) ≠ {3,3})
        (h.symm.trans h')
  · intro x hx
    rw [mem_alternatingGroup, sign_of_cycleType]
    rcases (type_three hb x).mp hx with h | h <;> rw [h] <;> decide

theorem count_five (hb : Fintype.card B = 6) :
    Nat.card {x : alternatingGroup B // orderOf x = 5} = 144 := by
  rw [count_even 5 (B := B)]
  · simp_rw [type_five hb]
    rw [card_of_cycleType, hb]
    decide
  · intro x hx
    rw [mem_alternatingGroup, sign_of_cycleType, (type_five hb x).mp hx]
    decide

theorem order_three (hb : Fintype.card B = 6) {P : Sylow 3 (alternatingGroup B)}
    {x : alternatingGroup B} (hx : x ∈ P) (hx' : x ≠ 1) : orderOf x = 3 := by
  have hd := orderOf_dvd_natCard (⟨x, hx⟩ : (P : Subgroup (alternatingGroup B)))
  rw [card_three hb, ← Subgroup.orderOf_coe] at hd
  change orderOf x ∣ 9 at hd
  have he : ((x : Perm B) ^ 3) = 1 := by
    rw [pow_prime_eq_one_iff]
    intro n hn
    have h6 := (x : Perm B).supportFinset.card_le_univ
    rw [← sum_cycleType, hb] at h6
    have hle := (Multiset.le_sum_of_mem hn).trans h6
    have h2 := two_le_of_mem_cycleType hn
    have hd' := dvd_of_mem_cycleType hn
    rw [Subgroup.orderOf_coe] at hd'
    have h : ∀ t : Fin 7, 2 ≤ t.val → t.val ∣ 9 → t.val = 3 := by decide
    exact h ⟨n, by omega⟩ h2 (hd'.trans hd)
  rw [← Subgroup.orderOf_coe]
  exact orderOf_eq_prime he (fun h => hx' (Subtype.ext h))

theorem order_five (hb : Fintype.card B = 6) {P : Sylow 5 (alternatingGroup B)}
    {x : alternatingGroup B} (hx : x ∈ P) (hx' : x ≠ 1) : orderOf x = 5 := by
  have hd := orderOf_dvd_natCard (⟨x, hx⟩ : (P : Subgroup (alternatingGroup B)))
  rw [card_five hb, ← Subgroup.orderOf_coe] at hd
  exact ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd).resolve_left
    (fun h => hx' (orderOf_eq_one_iff.mp h))

end Palomar.Six
