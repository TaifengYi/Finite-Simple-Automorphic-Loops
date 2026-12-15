module

public import Palomar.BlocksLineInner
public import Palomar.BlocksLineSplit

/-!
# Exclusion of every simple projective special linear group in rank two

The proof applies to the entire conjugation model, including models
obtained by descent. It uses neither an outer-automorphism classification,
the small-degree table, nor a polynomial zero estimate.
-/

@[expose] public section

open Matrix MulAction
open scoped MatrixGroups Pointwise

namespace Palomar.Loop.OrbitData

open Projective

variable {Q G F : Type*} [Group G] [Field F] {L : Loop Q}
  {j : MulAut G} {d : Q → MulAut G} {P : MulAut G → Prop}

section

variable [Fintype F] [MulAction (MulAut PSL(2,F)) (Line F)]
  {j' : MulAut PSL(2,F)} {d' : Q → MulAut PSL(2,F)} {P' : MulAut PSL(2,F) → Prop}

local notation "K" => PSL(2,F)
local notation "A" => Line F

private theorem no_normalized_psl2 (h : L.OrbitData j' d' P') (hj : j' ≠ 1)
    (hc : Compatible K A) (hn : 4 ≤ Fintype.card F)
    (hzero : j' • infinity = pt (0 : F)) : False := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite A
  have : IsSimpleGroup K := ProjectiveSpecialLinearGroup.rank_two_simple
    (by rwa [Nat.card_eq_fintype_card])
  have hq : IsPrimePow (Fintype.card A - 1) := by
    rw [← Nat.card_eq_fintype_card, line_card, Nat.add_sub_cancel]
    exact FiniteField.isPrimePow_card F
  have hfree := h.no_fixed hc hq (nonabelian F) hj (pair_moves hn)
  obtain ⟨t, ht, hs, he⟩ := fixed_free_swap hc (h.induced_square (nonabelian F) hj) hzero hfree
  by_cases hs' : IsSquare (-t)
  · obtain ⟨hin, u, hne, hcomm⟩ := inner_commuting hc ht hs hs' he
    exact h.no_inner_commuting (nonabelian F) hj hin u hne hcomm
  · obtain ⟨m, hm, hm', hn'⟩ := line_twice_odd hn hs hs'
    rw [Nat.card_eq_fintype_card] at hn'
    exact h.no_complementary_orbits hc (nonabelian F) hm hm' hn' infinity
      (centralizer_complement hc ht hs hs' he)

private theorem no_psl2_action (h : L.OrbitData j' d' P') (hj : j' ≠ 1)
    (hc : Compatible K A) (hn : 4 ≤ Fintype.card F) : False := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite A
  have : IsSimpleGroup K := ProjectiveSpecialLinearGroup.rank_two_simple
    (by rwa [Nat.card_eq_fintype_card])
  have hq : IsPrimePow (Fintype.card A - 1) := by
    rw [← Nat.card_eq_fintype_card, line_card, Nat.add_sub_cancel]
    exact FiniteField.isPrimePow_card F
  have hfree := h.no_fixed hc hq (nonabelian F) hj (pair_moves hn)
  obtain ⟨g, hi, hz⟩ := is_two_pretransitive_iff.mp (two_transitive (F := F))
    (hfree infinity).symm (pt_ne (0 : F)).symm
  let a := MulAut.conj g
  have hj' : MulAut.congr a j' ≠ 1 :=
    fun he => hj ((MulAut.congr a).injective (he.trans (map_one _).symm))
  apply (h.changeGroup a).no_normalized_psl2 hj' hc hn
  have hai : a⁻¹ • infinity = (infinity : A) := inv_smul_eq_iff.mpr
    (by unfold a; rw [hc, hi])
  have he : MulAut.congr a j' = a * j' * a⁻¹ := rfl
  rw [he, mul_smul, hai, mul_smul, show a = MulAut.conj g from rfl, hc, hz]

end

/-- All the simple groups `PSL(2, F)` over finite fields of at least
four elements, with an arbitrary isomorphism to the local group. -/
theorem not_psl2 [Finite F] (h : L.OrbitData j d P) (hj : j ≠ 1)
    (e : G ≃* PSL(2,F)) (hn : 4 ≤ Nat.card F) : False := by
  let := Fintype.ofFinite F
  let := (intrinsic F).action
  exact (h.changeGroup e).no_psl2_action
    (fun he => hj ((MulAut.congr e).injective (he.trans (map_one _).symm)))
    (intrinsic F).compatible (by rwa [← Nat.card_eq_fintype_card])

end Palomar.Loop.OrbitData
