module

public import Palomar.Baer
public import Palomar.InnerRotation
public import Palomar.Parity

/-!
# Odd prime rotations at a Sylow fixed point

In the even noncommutative simple case we may choose a nonidentity involution
fixed by a Sylow 2-subgroup of the inner mapping group. Its label product
inverts an element of odd prime order by Baer–Suzuki. That element has a
commuting conjugate which is inverted by loop inversion.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup

/-- In a finite group with trivial 2-core every involution inverts an element
of odd prime order. -/
theorem odd_prime_inverted {G : Type*} [Group G] [Finite G] (x : G)
    (hx : x * x = 1) (hn : x ≠ 1)
    (hG : ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ u : G, (orderOf u).Prime ∧ Odd (orderOf u) ∧ x * u * x⁻¹ = u⁻¹ := by
  by_contra h
  have htwo (g : G) : ∃ n : ℕ, (x * (g * x * g⁻¹)) ^ (2 ^ n) = 1 := by
    let y := g * x * g⁻¹
    let a := x * y
    have hy : y * y = 1 := by
      change MulAut.conj g x * MulAut.conj g x = 1
      rw [← map_mul, hx, map_one]
    have hinv : MulAut.conj x a = a⁻¹ := by
      change x * (x * y) * x⁻¹ = (x * y)⁻¹
      rw [← mul_assoc, hx, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_right hy]
    have hp : ∀ {p : ℕ}, Nat.Prime p → p ∣ orderOf a → p = 2 := by
      intro p prime dvd
      by_contra hne
      let n := orderOf a / p
      have he : orderOf (a ^ n) = p := orderOf_pow_orderOf_div (orderOf_pos a).ne' dvd
      apply h
      refine ⟨a ^ n, he.symm ▸ prime, he.symm ▸ prime.odd_of_ne_two hne, ?_⟩
      rw [← MulAut.conj_apply, map_pow, hinv, inv_pow]
    have he := Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos a).ne' hp
    exact ⟨_, he ▸ pow_orderOf_eq_one a⟩
  obtain ⟨N, hN, hP, hm⟩ := baer_two_power x hx htwo
  exact hn (mem_bot.mp (hG N hN hP ▸ hm))

namespace Loop

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
include ha

/-- Inversion and any 2-subgroup of the identity stabilizer have a
second common fixed point. -/
theorem exists_involution_fixed [Finite Q] (he : Even (Nat.card Q))
    (P : Subgroup L.inn) (hp : IsPGroup 2 P) :
    ∃ c : Q, L.inv c = c ∧ c ≠ L.e ∧ ∀ g ∈ P, g.val c = c := by
  let J := L.inversion ha
  let U := P.map L.inn.subtype
  let V := zpowers J
  have hj : IsPGroup 2 V := two_group_of_square_one _ (L.inversion_mul_self ha)
  have hn : U ≤ normalizer (V : Set (Perm Q)) := by
    apply le_trans _ (centralizer_le_normalizer _)
    rintro _ ⟨g, _, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro x hx
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
    exact ((L.commute_inversion ha (L.inn_le_mlt g.property) (L.inn_fix g.property)).symm.zpow_left n).eq
  have h := (hp.map L.inn.subtype).to_sup_of_normal_right' hj hn
  have hm : U ⊔ V ≤ MulAction.stabilizer (Perm Q) L.e := by
    apply sup_le
    · exact fun _ hg => L.inn_fix (map_subtype_le P hg)
    · exact zpowers_le.mpr (show J L.e = L.e from L.inv_e)
  have hf : L.e ∈ MulAction.fixedPoints (U ⊔ V : Subgroup (Perm Q)) Q := fun g => hm g.2
  obtain ⟨c, hc, hne⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q
    (even_iff_two_dvd.mp he) hf
  exact ⟨c, hc ⟨J, le_sup_right (a := U) (b := V) (mem_zpowers _)⟩, hne.symm,
    fun g hg => hc ⟨g.val, le_sup_left (a := U) (b := V) ⟨g, hg, rfl⟩⟩⟩

theorem exists_odd_rotation [Finite Q] (hs : L.Simple) (he : Even (Nat.card Q))
    (hnc : ¬ L.Commutative) {c : Q} (hc : L.inv c = c) (hne : c ≠ L.e) :
    ∃ u ∈ L.inn, (orderOf u).Prime ∧ Odd (orderOf u) ∧
      L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹ := by
  have hG (N : Subgroup L.inn) (hN : N.Normal) (hP : IsPGroup 2 N) : N = ⊥ := by
    by_contra h
    have := hP.isNilpotent
    exact L.inn_normal_nonsolvable ha hs he hnc hN h inferInstance
  have ht : L.innerStep ha hc ≠ 1 :=
    fun h => L.coreStep_ne_one ha hs (L.inversion_ne_one ha hnc) hne (congrArg Subtype.val h)
  obtain ⟨u, hp, ho, hu⟩ :=
    odd_prime_inverted _ (L.innerStep_sq ha hc) ht hG
  refine ⟨u.val, u.property, ?_, ?_, congrArg Subtype.val hu⟩
  · rwa [Subgroup.orderOf_coe]
  · rwa [Subgroup.orderOf_coe]

/-- A central involution in a Sylow 2-subgroup, obtained as a label product. -/
theorem central_label [Finite Q] (hs : L.Simple) (he : Even (Nat.card Q))
    (hnc : ¬ L.Commutative) (P : Sylow 2 L.inn) :
    ∃ (c : Q) (hc : L.inv c = c), c ≠ L.e ∧
      L.innerStep ha hc ∈ P ∧ ∀ g ∈ P, Commute (L.innerStep ha hc) g := by
  obtain ⟨c, hc, hne, hf⟩ := L.exists_involution_fixed ha he P.toSubgroup P.isPGroup
  let t := L.innerStep ha hc
  have h (g : L.inn) (hg : g ∈ P) : Commute t g :=
    (L.commute_innerStep_iff ha hs (L.inversion_ne_one ha hnc) hc g).mpr (hf g hg)
  have hpt : IsPGroup 2 (zpowers t) := by
    rintro ⟨a, ha'⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha'
    refine ⟨1, Subtype.ext ?_⟩
    change (t ^ n) ^ (2 ^ 1 : ℕ) = 1
    rw [pow_one, sq, ← (Commute.refl t).mul_zpow, L.innerStep_sq ha hc, one_zpow]
  have hn : P.toSubgroup ≤ normalizer (zpowers t : Set L.inn) := by
    apply le_trans _ (centralizer_le_normalizer _)
    intro g hg
    apply mem_centralizer_iff.mpr
    rintro a ha'
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha'
    exact ((h g hg).zpow_left n).eq
  have hl : zpowers t ≤ P.toSubgroup := sup_eq_left.mp
    (P.maximal_isPGroup.eq_of_ge (P.isPGroup.to_sup_of_normal_right' hpt hn) le_sup_left)
  exact ⟨c, hc, hne, hl (mem_zpowers t), h⟩

end Loop

end Palomar
