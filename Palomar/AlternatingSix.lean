module

public import Palomar.AlternatingSixAction

/-!
# Exclusion of the degree-six alternating socle

This case does not assume a description of the exceptional outer
automorphisms. If the automorphism fixes no Sylow 3-subgroup, its inner
centralizer has order prime to three, and hence could act transitively
on the ten Sylow 3-subgroups only if it acted regularly.
-/

@[expose] public section

open Equiv Subgroup MulAction
open scoped Pointwise

namespace Palomar

open Loop.OrbitData

namespace Six

variable {B : Type*} [Fintype B] [DecidableEq B]

local notation "K" => (alternatingGroup B)
local notation "A" => Sylow 3 K

private theorem normal_five {G : Type*} [Group G] [Finite G] (hd : Nat.card G ∣ 40)
    (h5 : 5 ∣ Nat.card G) (P : Sylow 5 G) : Nat.card P = 5 ∧ (P : Subgroup G).Normal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : Nat.card P = 5 := sylow_card (k := 1) P h5
    (fun h => (by decide : ¬ 5 ^ (1+1) ∣ 40) (h.trans hd))
  have hi := (P : Subgroup G).card_mul_index
  rw [hc] at hi
  have hi' : (P : Subgroup G).index ∣ 8 := by
    rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 5), hi]
    exact hd
  have hs := P.card_dvd_index.trans hi'
  have hm := card_sylow_modEq_one 5 G
  have hn : ∀ n : Fin 9, n.val ∣ 8 → n.val ≡ 1 [MOD 5] → n.val = 1 := by decide
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hs
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp
    (hn ⟨Nat.card (Sylow 5 G), by omega⟩ hs hm)).1
  exact ⟨hc, P.normal_of_subsingleton⟩

private theorem small_subgroup (hb : Fintype.card B = 6) {H : Subgroup K}
    (h3 : ¬ 3 ∣ Nat.card H) (h5 : 5 ∣ Nat.card H) : Nat.card H ≤ 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : Nat.card H ∣ 40 := by
    apply (Nat.prime_three.coprime_pow_of_not_dvd (m := 2) h3).dvd_of_dvd_mul_left
    exact H.card_subgroup_dvd_card.trans (by rw [card hb]; decide)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 H))
  obtain ⟨hc, hn⟩ := normal_five hd h5 P
  let R := (P : Subgroup H).map H.subtype
  have hr : Nat.card R = 5 := (Subgroup.card_map_of_injective H.subtype_injective).trans hc
  have hn' : (R.subgroupOf H).Normal := by
    change (Subgroup.comap H.subtype R).Normal
    unfold R
    rwa [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  have hle : H ≤ normalizer (R : Set K) :=
    le_normalizer_of_normal_subgroupOf (map_subtype_le (P : Subgroup H))
  have hi := R.card_mul_index
  rw [hr, card hb] at hi
  have hp : IsPGroup 5 R := IsPGroup.of_card (n := 1) hr
  let T := hp.toSylow (by omega)
  have ht := (normalizer (T : Set K)).index_mul_card
  rw [← T.card_eq_index_normalizer, sylow_five hb, card hb] at ht
  have hle' : Nat.card H ≤ Nat.card (normalizer (T : Set K)) := card_le_of_le hle
  omega

theorem not_transitive (hb : Fintype.card B = 6) {j : MulAut K} (hj : j * j = 1)
    (hfix : ∀ P : A, j • P ≠ P) : ¬ IsPretransitive (innerCentralizer j) A := by
  intro htrans
  let C := innerCentralizer j
  have h3 : ¬ 3 ∣ Nat.card C := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 hd
    obtain ⟨P, hp, huniq⟩ := unique_fixed hb ((Subgroup.orderOf_coe x).trans hx)
    have he := (Compatible.sylow K 3).transport_point j (x : K) P
    rw [hp, innerCentralizer_mem.mp x.2] at he
    exact hfix P (huniq _ he.symm)
  have hev : 2 ∣ Fintype.card K := by rw [← Nat.card_eq_fintype_card, card hb]; decide
  obtain ⟨k, hk⟩ := innerCentralizer_involution hev hj
  obtain ⟨P, hp⟩ := involution_fixes hb ((Subgroup.orderOf_coe k).trans hk)
  let S := stabilizer C P
  have hs := S.index_mul_card
  rw [show S.index = 10 by rw [index_stabilizer_of_transitive C P, sylow_three hb]] at hs
  have hsmall := small_subgroup hb h3 (by rw [← hs]; exact dvd_mul_of_dvd_left (by decide) _)
  let t : S := ⟨k, mem_stabilizer_iff.mpr hp⟩
  have hd := orderOf_dvd_natCard t
  have he : orderOf t = 2 := (Subgroup.orderOf_coe t).symm.trans hk
  rw [he] at hd
  have hpos := Nat.card_pos (α := S)
  omega

end Six

namespace Loop.OrbitData

variable {Q G B : Type*} [Group G] {L : Loop Q} {j : MulAut G} {d : Q → MulAut G}
  {P : MulAut G → Prop} [Fintype B] [DecidableEq B]

/-- Exclude the exceptional alternating group, using only its ten-point
action and elementary Sylow theory. -/
theorem not_alternating_six (h : L.OrbitData j d P) (hj : j ≠ 1)
    (e : G ≃* alternatingGroup B) (hb : Fintype.card B = 6) : False := by
  let K := alternatingGroup B
  let A := Sylow 3 K
  let := Fintype.ofFinite A
  have : IsSimpleGroup K := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, hb]; decide)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by rw [Six.sylow_three hb]; decide)
  have : FaithfulSMul K A := faithful_of_simple K A
  have : IsMultiplyPretransitive K A 2 := Six.two_transitive hb
  have hn : ¬ IsMulCommutative K := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_eq_fintype_card, hb]
    decide
  have hj' : MulAut.congr e j ≠ 1 := fun he =>
    hj ((MulAut.congr e).injective (he.trans (map_one _).symm))
  exact (h.changeGroup e).no_ten_action (Compatible.sylow K 3)
    (by rw [← Nat.card_eq_fintype_card, Six.sylow_three hb])
    (by rw [← Nat.card_eq_fintype_card, Six.card hb]; decide) hn hj'
    (Six.involution_count hb) (Six.not_transitive hb ((h.changeGroup e).induced_square hn hj'))

end Loop.OrbitData

end Palomar
