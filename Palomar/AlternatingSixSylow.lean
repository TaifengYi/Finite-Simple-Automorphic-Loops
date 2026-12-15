module

public import Palomar.AlternatingSixCounts

/-!
# Sylow subgroups of the alternating group on six letters

We count by incidences of Sylow subgroups with nonidentity elements.
Uniqueness for the Sylow 3-subgroups follows from the small centralizers
of elements of order three in the full symmetric group.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup Finset MulAction

namespace Palomar.Six

section General

variable {G : Type*} [Group G] {p : ℕ}

private theorem exists_sylow {x : G} (hx : orderOf x = p) : ∃ P : Sylow p G, x ∈ P := by
  have h : IsPGroup p (zpowers x) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, hx, pow_one])
  exact h.exists_le_sylow.imp (fun _ hP => zpowers_le.mp hP)

private theorem count_sylow [Finite G] (hp : p.Prime) (m : ℕ)
    (hc : ∀ P : Sylow p G, Nat.card P = m)
    (ho : ∀ {P : Sylow p G} {x : G}, x ∈ P → x ≠ 1 → orderOf x = p)
    (hu : ∀ {P Q : Sylow p G} {x : G}, x ∈ P → x ∈ Q → x ≠ 1 → P = Q) :
    Nat.card {x : G // orderOf x = p} = Nat.card (Sylow p G) * (m - 1) := by
  classical
  let T (P : Sylow p G) := {x : (P : Subgroup G) // x ≠ 1}
  let f (t : Σ P, T P) : {x : G // orderOf x = p} :=
    ⟨t.2.1, ho t.2.1.2 (fun h => t.2.2 (Subtype.ext h))⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨P, x⟩ ⟨Q, y⟩ h
      have he : (x.1 : G) = (y.1 : G) := congrArg Subtype.val h
      have he' : P = Q := hu x.1.2 (he.symm ▸ y.1.2) (fun h => x.2 (Subtype.ext h))
      subst Q
      exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext he))
    · rintro ⟨x, hx⟩
      obtain ⟨P, hP⟩ := exists_sylow hx
      have hne : x ≠ 1 := fun h => hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr h))
      exact ⟨⟨P, ⟨⟨x, hP⟩, fun e => hne (congrArg Subtype.val e)⟩⟩, rfl⟩
  have hT (P : Sylow p G) : Nat.card (T P) = m - 1 := by
    let := Fintype.ofFinite (P : Subgroup G)
    change Nat.card {x : (P : Subgroup G) // ¬ x = 1} = m - 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hc]
  let := Fintype.ofFinite (Sylow p G)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp [hT]

theorem sylow_smul_iff {x : G} (hx : orderOf x = p) (P : Sylow p G) :
    x • P = P ↔ x ∈ P := by
  have h : IsPGroup p (zpowers x) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, hx, pow_one])
  rw [Sylow.smul_eq_iff_mem_normalizer, ← zpowers_le, ← Subgroup.sylow_mem_fixedPoints_iff,
    h.sylow_mem_fixedPoints_iff, zpowers_le]
  rfl

end General

variable {B : Type*} [Fintype B] [DecidableEq B]

private theorem three_centralizer (hb : Fintype.card B = 6) {x : alternatingGroup B}
    (hx : orderOf x = 3) : Nat.card (centralizer {x}) ≤ 18 := by
  let f (t : centralizer {x}) : centralizer {(x : Perm B)} :=
    ⟨t.1, mem_centralizer_singleton_iff.mpr
      ((mem_centralizer_singleton_iff.mp t.2).map (alternatingGroup B).subtype)⟩
  have hf : Function.Injective f := by
    intro a b h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [nat_card_centralizer, hb]
  rcases (type_three hb _).mp ((Subgroup.orderOf_coe x).trans hx) with h | h <;>
    rw [h] <;> decide

private theorem three_abelian (hb : Fintype.card B = 6)
    {P : Sylow 3 (alternatingGroup B)} {x : alternatingGroup B} (hx : x ∈ P) :
    (P : Subgroup (alternatingGroup B)) ≤ centralizer {x} := by
  have : IsMulCommutative (P : Subgroup (alternatingGroup B)) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (card_three hb P)
  intro y hy
  apply mem_centralizer_singleton_iff.mpr
  let f := (P : Subgroup (alternatingGroup B)).subtype
  exact congrArg f (mul_comm' (⟨y, hy⟩ : (P : Subgroup (alternatingGroup B))) ⟨x, hx⟩)

theorem three_unique (hb : Fintype.card B = 6) {P Q : Sylow 3 (alternatingGroup B)}
    {x : alternatingGroup B} (hx : x ∈ P) (hx' : x ∈ Q) (hn : x ≠ 1) : P = Q := by
  let H := centralizer {x}
  have h : Nat.card H ≤ 18 := three_centralizer hb (order_three hb hx hn)
  let T := P.subtype (three_abelian hb hx)
  have ht : Nat.card T = 9 := (Nat.card_congr
    (subgroupOfEquivOfLe (three_abelian hb hx)).toEquiv).trans (card_three hb P)
  have hi := (T : Subgroup H).card_mul_index
  rw [ht] at hi
  have hle : Nat.card (Sylow 3 H) ≤ (T : Subgroup H).index :=
    Nat.le_of_dvd Subgroup.index_pos T.card_dvd_index
  change 9 * (T : Subgroup H).index = Nat.card H at hi
  have hc := card_sylow_modEq_one 3 H
  change Nat.card (Sylow 3 H) % 3 = 1 % 3 at hc
  have : Subsingleton (Sylow 3 H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact Sylow.subtype_injective (Subsingleton.elim T (Q.subtype (three_abelian hb hx')))

theorem five_unique (hb : Fintype.card B = 6) {P Q : Sylow 5 (alternatingGroup B)}
    {x : alternatingGroup B} (hx : x ∈ P) (hx' : x ∈ Q) (hn : x ≠ 1) : P = Q := by
  have h (R : Sylow 5 (alternatingGroup B)) (hr : x ∈ R) :
      zpowers x = (R : Subgroup (alternatingGroup B)) :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hr)
      (by rw [Nat.card_zpowers, order_five hb hx hn, card_five hb])
  exact Sylow.ext ((h P hx).symm.trans (h Q hx'))

theorem sylow_three (hb : Fintype.card B = 6) :
    Nat.card (Sylow 3 (alternatingGroup B)) = 10 := by
  have h := count_sylow Nat.prime_three 9 (card_three hb) (order_three hb) (three_unique hb)
  rw [count_three hb] at h
  omega

theorem sylow_five (hb : Fintype.card B = 6) :
    Nat.card (Sylow 5 (alternatingGroup B)) = 36 := by
  have h := count_sylow (by decide : Nat.Prime 5) 5 (card_five hb) (order_five hb) (five_unique hb)
  rw [count_five hb] at h
  omega

theorem unique_fixed (hb : Fintype.card B = 6) {x : alternatingGroup B} (hx : orderOf x = 3) :
    ∃! P : Sylow 3 (alternatingGroup B), x • P = P := by
  obtain ⟨P, hP⟩ := exists_sylow hx
  refine ⟨P, (sylow_smul_iff hx _).mpr hP, ?_⟩
  intro Q hQ
  exact three_unique hb ((sylow_smul_iff hx _).mp hQ) hP
    (by intro e; rw [e, orderOf_one] at hx; contradiction)

end Palomar.Six
