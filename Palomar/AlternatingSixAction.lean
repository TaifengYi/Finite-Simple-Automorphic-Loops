module

public import Palomar.AlternatingSixSylow
public import Palomar.BlocksTenOrbit

/-!
# The ten-point action of the alternating group on six letters

Each Sylow 3-subgroup acts regularly away from its own point.
An involution fixes at least one point by conjugacy in the symmetric
group. It cannot fix three because that would centralize a nonidentity
element of a Sylow 3-subgroup.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup MulAction
open scoped Pointwise

namespace Palomar

theorem Loop.OrbitData.Compatible.sylow (G : Type*) [Group G] (p : ℕ) :
    Loop.OrbitData.Compatible G (Sylow p G) := fun _ _ => rfl

theorem faithful_of_simple (G A : Type*) [Group G] [IsSimpleGroup G]
    [MulAction G A] [IsPretransitive G A] [Nontrivial A] : FaithfulSMul G A := by
  let f := toPermHom G A
  rcases Normal.eq_bot_or_eq_top f.ker with h | h
  · exact ⟨fun {_ _} he => (MonoidHom.ker_eq_bot_iff f).mp h (Equiv.ext he)⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨g, hg⟩ := exists_smul_eq G a b
  have hg' : g ∈ f.ker := h.symm ▸ mem_top _
  have he : g • a = a := Equiv.congr_fun (MonoidHom.mem_ker.mp hg') a
  exact False.elim (hab (he.symm.trans hg))

namespace Six

variable {B : Type*} [Fintype B] [DecidableEq B]

local notation "K" => (alternatingGroup B)
local notation "A" => Sylow 3 K

/-- An element of one of the ten Sylow 3-subgroups that fixes another
one must be trivial. -/
theorem transporter_unique (hb : Fintype.card B = 6) {P Q : A} (hne : Q ≠ P)
    {x y : K} (hx : x ∈ P) (hy : y ∈ P) (he : x • Q = y • Q) : x = y := by
  have hm : y⁻¹ * x ∈ P := mul_mem (inv_mem hy) hx
  by_contra hxy
  have hn : y⁻¹ * x ≠ 1 := fun h => hxy (inv_mul_eq_one.mp h).symm
  have hfix : (y⁻¹ * x) • Q = Q := by rw [mul_smul, he, inv_smul_smul]
  exact hne (three_unique hb ((sylow_smul_iff (order_three hb hm hn) _).mp hfix) hm hn)

theorem transporter (hb : Fintype.card B = 6) {P Q R : A} (hq : Q ≠ P) (hr : R ≠ P) :
    ∃ x : K, x ∈ P ∧ x • Q = R := by
  let T := ({P} : Set A)ᶜ
  have hfix {x : K} (hx : x ∈ P) : x • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (H := (P : Subgroup K)) hx)
  let f (x : (P : Subgroup K)) : T :=
    ⟨(x : K) • Q, fun h => hq (MulAction.injective (x : K) (h.trans (hfix x.2).symm))⟩
  have hf : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      exact Subtype.ext (transporter_unique hb hq x.2 y.2 (congrArg Subtype.val h))
    · rw [card_three hb]
      change 9 = T.ncard
      rw [Set.ncard_compl, sylow_three hb, Set.ncard_singleton]
  obtain ⟨x, hx⟩ := hf.surjective ⟨R, hr⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem two_transitive (hb : Fintype.card B = 6) : IsMultiplyPretransitive K A 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g, hg⟩ := exists_smul_eq K a c
  have hgc : g • b ≠ c := fun h => hab (MulAction.injective g (hg.trans h.symm))
  obtain ⟨x, hx, he⟩ := transporter hb hgc hcd.symm
  have hfix : x • c = c := Sylow.smul_eq_iff_mem_normalizer.mpr
    (le_normalizer (H := (c : Subgroup K)) hx)
  exact ⟨x * g, by rw [mul_smul, hg, hfix], by rw [mul_smul, he]⟩

theorem involution_fixes (hb : Fintype.card B = 6) {k : K} (hk : orderOf k = 2) :
    (fixedBy A k).Nonempty := by
  obtain ⟨P⟩ := (inferInstance : Nonempty A)
  have hc := (normalizer (P : Set K)).index_mul_card
  rw [← P.card_eq_index_normalizer, sylow_three hb, card hb] at hc
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P : Set K)) 2 (by omega)
  have ht' : (t : K) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr t.2
  have he := (type_two hb ((Subgroup.orderOf_coe t).trans ht)).trans (type_two hb hk).symm
  obtain ⟨u, hu⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr he)
  let a : MulAut K := MulAut.conjNormal u
  have ha : a (t : K) = k := Subtype.ext hu
  have h := (Loop.OrbitData.Compatible.sylow K 3).transport_point a (t : K) P
  rw [ht', ha] at h
  exact ⟨a • P, h.symm⟩

private theorem no_commuting_three (hb : Fintype.card B = 6)
    {k x : K} (hk : orderOf k = 2) (hx : orderOf x = 3) (h : Commute x k) : False := by
  let C := centralizer {(k : Perm B)}
  let y : C := ⟨x, mem_centralizer_singleton_iff.mpr (h.map (alternatingGroup B).subtype)⟩
  have ho : orderOf y = 3 := (Subgroup.orderOf_coe y).symm.trans
    ((Subgroup.orderOf_coe x).trans hx)
  have hd := orderOf_dvd_natCard y
  unfold C at hd
  rw [ho, nat_card_centralizer, type_two hb hk, hb] at hd
  revert hd
  decide

private theorem third_fixed (hb : Fintype.card B = 6) {k : K} (hk : orderOf k = 2)
    {P Q R : A} (hp : k • P = P) (hq : k • Q = Q) (hr : k • R = R) (hne : Q ≠ P)
    (hne' : R ≠ P) : R = Q := by
  obtain ⟨x, hx, he⟩ := transporter hb hne hne'
  have hmem : k * x * k⁻¹ ∈ P := (mem_normalizer_iff (H := (P : Subgroup K)) |>.mp
    (Sylow.smul_eq_iff_mem_normalizer.mp hp) x).mp hx
  have hfix : (k * x * k⁻¹) • Q = x • Q := by
    have hi : k⁻¹ • Q = Q := inv_smul_eq_iff.mpr hq.symm
    rw [mul_smul, hi, mul_smul, he, hr]
  have hcomm : Commute x k := (mul_inv_eq_iff_eq_mul.mp
    (transporter_unique hb hne hmem hx hfix)).symm
  by_cases hn : x = 1
  · simpa [hn] using he.symm
  exact False.elim (no_commuting_three hb hk (order_three hb hx hn) hcomm)

theorem involution_count (hb : Fintype.card B = 6) (k : K) (hk : orderOf k = 2) :
    (fixedBy A k).ncard = 2 := by
  let := Fintype.ofFinite A
  have heven : 2 ∣ Fintype.card A := by rw [← Nat.card_eq_fintype_card, sylow_three hb]; decide
  have hs : k * k = 1 := by rw [← sq, ← hk, pow_orderOf_eq_one]
  have hpar : 2 ∣ (fixedBy A k).ncard := even_fixed_of_square heven (toPermHom K A k)
    (by rw [← map_mul, hs, map_one])
  have hp := involution_fixes hb hk
  have hpos := (Set.ncard_pos (Set.toFinite (fixedBy A k))).mpr hp
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ, hne⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < (fixedBy A k).ncard by omega) P
  have he : fixedBy A k = {P,Q} := by
    ext R
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hr
      by_cases h : R = P
      · exact Or.inl h
      · exact Or.inr (third_fixed hb hk hP hQ hr hne h)
    · rintro (rfl | rfl)
      · exact hP
      · exact hQ
  rw [he, Set.ncard_pair hne.symm]

end Six
end Palomar
