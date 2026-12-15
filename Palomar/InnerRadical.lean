module

public import Palomar.InnerAction
public import Palomar.InnerCommutator
public import Palomar.Radical
import Mathlib.Tactic.Group

/-!
# The inner mapping group has trivial solvable radical in even degree

Let `a` be a nonidentity loop involution and put `t = d_a J`.
If `N` is an abelian normal subgroup of the inner mapping group, the commutators
`[n,t]` form an abelian group and their conjugates by `L_a` form another.
Corresponding elements commute by the two-label calculation in `InnerAction`.
Inversion fixes the first copy and inverts the second. The mixed commutator
calculation in `InnerCommutator` and the small centralizer of `N` then force
both copies to be trivial. Consequently `N` fixes `a`, a contradiction.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup
open scoped commutatorElement

section Abelian

variable {G : Type*} [Group G] {N : Subgroup G}

theorem abelian_commute [IsMulCommutative N] {m n : G} (hm : m ∈ N) (hn : n ∈ N) :
    Commute m n := congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : N) ⟨n, hn⟩)

theorem commutator_mem_of_normalizer {t : G} (ht : t ∈ normalizer (N : Set G))
    (n : N) : ⁅(n : G), t⁆ ∈ N := by
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc t]
  exact N.mul_mem n.property ((ht _).mp (N.inv_mem n.property))

variable [IsMulCommutative N] {t : G} (ht : t ∈ normalizer (N : Set G))

/-- On an abelian subgroup normalized by `t`, taking the commutator with `t`
is a homomorphism. -/
def differenceHom : N →* G where
  toFun n := ⁅(n : G), t⁆
  map_one' := commutatorElement_one_left t
  map_mul' m n := by
    have h := abelian_commute m.property (commutator_mem_of_normalizer ht n)
    rw [coe_mul, commutatorElement_mul_left_eq_conj_mul, h.mul_inv_cancel]
    exact (abelian_commute (commutator_mem_of_normalizer ht n)
      (commutator_mem_of_normalizer ht m)).eq

/-- Squares are products of elements in the image of the difference map
and elements of the fixed subgroup. -/
theorem difference_factorization (ht₂ : t * t = 1) (n : N) :
    ∃ c ∈ N, Commute t c ∧ (n : G) ^ 2 = differenceHom ht n * c := by
  let w := t * (n : G) * t⁻¹
  have hw : w ∈ N := (ht _).mp n.property
  refine ⟨w * n, N.mul_mem hw n.property, ?_, ?_⟩
  · have hh : t * w * t⁻¹ = (n : G) := by
      change t * (t * (n : G) * t⁻¹) * t⁻¹ = (n : G)
      rw [← mul_assoc, ← mul_assoc, ht₂, one_mul, mul_assoc, ← mul_inv_rev, ht₂, inv_one, mul_one]
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_mul, hh]
    exact (abelian_commute n.property hw).eq
  · change (n : G) ^ 2 = ⁅(n : G), t⁆ * (t * (n : G) * t⁻¹ * n)
    rw [commutatorElement_def, sq]
    group

end Abelian

namespace Loop

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic) (hs : L.Simple)
    (heven : Even (Nat.card Q)) {N : Subgroup (Perm Q)}
    (hn : N ≤ L.inn) (hN : L.inn ≤ normalizer (N : Set (Perm Q)))

include ha hs heven hn hN

/-- An abelian normal subgroup of the inner mapping group in even degree
has odd order. We use the equivalent assertion that all its elements are squares. -/
theorem inn_abelian_sqrt [Finite Q] [IsMulCommutative N] (n : N) : ∃ m : N, m ^ 2 = n := by
  let D : Subgroup (Perm Q) := {
    carrier := {g | g ∈ N ∧ g ^ 2 = 1}
    one_mem' := ⟨N.one_mem, one_pow 2⟩
    mul_mem' := fun {g h} hg hh => ⟨N.mul_mem hg.1 hh.1, by
      rw [(abelian_commute hg.1 hh.1).mul_pow, hg.2, hh.2, _root_.one_mul]⟩
    inv_mem' := fun {g} hg => ⟨N.inv_mem hg.1, by rw [inv_pow, hg.2, inv_one]⟩ }
  have hD : L.inn ≤ normalizer (D : Set (Perm Q)) := by
    intro g hg x
    change (x ∈ N ∧ x ^ 2 = 1) ↔ (g * x * g⁻¹ ∈ N ∧ (g * x * g⁻¹) ^ 2 = 1)
    have hc : (g * x * g⁻¹) ^ 2 = g * x ^ 2 * g⁻¹ := by rw [sq, conj_mul, sq]
    rw [hc]
    refine and_congr ((hN hg) x) ?_
    exact ((MulAut.conj g).map_eq_one_iff (x := x ^ 2)).symm
  have ht : D = ⊥ := L.inn_normal_twoGroup ha hs heven (N := D)
    (fun _ hg => hn hg.1) hD (fun g => ⟨1, Subtype.ext g.2.2⟩)
  suffices Function.Injective (fun x : N => x ^ 2) from Finite.surjective_of_injective this n
  intro x y hxy
  have hc : Commute x y⁻¹ := mul_comm' _ _
  have hm : (x * y⁻¹ : N) ^ 2 = 1 := by
    rw [hc.mul_pow, inv_pow, show x ^ 2 = y ^ 2 from hxy, mul_inv_cancel]
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  apply mem_bot.mp
  rw [← ht]
  exact ⟨N.mul_mem x.property (N.inv_mem y.property), congrArg Subtype.val hm⟩

/-- An abelian subgroup of the inner mapping group normalized by it must
be trivial when the inversion permutation is nontrivial and the degree is even. -/
theorem inn_abelian_eq_bot [Finite Q] (hj : L.inversion ha ≠ 1) [IsMulCommutative N] :
    N = ⊥ := by
  by_contra hne
  obtain ⟨a, hf, ha'⟩ := L.exists_fixed_inversion ha heven
  let t := L.coreStep ha a
  let J := L.inversion ha
  let p := L.left a
  have ht : t ∈ L.inn := L.coreStep_mem_inn ha hf
  have ht₂ : t * t = 1 := L.coreStep_mul_self ha hf
  have htN := hN ht
  have root := L.inn_abelian_sqrt ha hs heven hn hN
  let A := differenceHom htN
  let B := (MulAut.conj p).toMonoidHom.comp A
  have hAN (u : N) : A u ∈ N := commutator_mem_of_normalizer htN u
  have hA (u : N) : J * A u * J⁻¹ = A u :=
    (L.commute_inversion ha (L.inn_le_mlt (hn (hAN u))) (L.inn_fix (hn (hAN u)))).symm.mul_inv_cancel
  have pair (u : N) : Commute (A u) (B u) ∧ J * B u * J⁻¹ = (B u)⁻¹ :=
    L.involution_step ha hf (hn u.property)
  let C := N ⊓ centralizer ({t} : Set (Perm Q))
  let K := L.localGroup C
  have fix (c : Perm Q) (h : c ∈ N) (hc : Commute t c) : c a = a := by
    apply L.label_injective ha hs hj
    apply mul_right_cancel (b := J)
    exact (L.coreStep_equivariant ha (hn h) a).trans hc.symm.mul_inv_cancel
  have hp : p ∈ K := by
    refine ⟨L.left_mem a, mem_centralizer_iff.mpr ?_⟩
    intro c hc
    have hm := hn (show c ∈ C from hc).1
    have hct : Commute t c := mem_centralizer_iff.mp (show c ∈ C from hc).2 t rfl
    exact (L.commute_translations (ha c (L.inn_le_mlt hm) (L.inn_fix hm))
      (fix c (show c ∈ C from hc).1 hct)).1.eq
  have hKA (u : N) : A u ∈ K := by
    refine ⟨L.inn_le_mlt (hn (hAN u)), mem_centralizer_iff.mpr ?_⟩
    intro c hc
    exact (abelian_commute (show c ∈ C from hc).1 (hAN u)).eq
  have hKB (u : N) : B u ∈ K := K.mul_mem (K.mul_mem hp (hKA u)) (K.inv_mem hp)
  have cond (g : Perm Q) (hg : g ∈ K) (hi : J * g * J⁻¹ = g⁻¹)
      (hcomm : ∀ u, Commute (A u) g) : g ^ 2 = 1 := by
    have cn : g ∈ centralizer (N : Set (Perm Q)) := by
      apply mem_centralizer_iff.mpr
      intro x hx
      obtain ⟨m, hm⟩ := root ⟨x, hx⟩
      obtain ⟨c, hc, htc, hfac⟩ := difference_factorization htN ht₂ m
      have hcg : Commute c g := mem_centralizer_iff.mp hg.2 c
        (show c ∈ C from ⟨hc, mem_centralizer_iff.mpr (by rintro y (rfl : y = t); exact htc.eq)⟩)
      have hx' : x = A m * c := (congrArg Subtype.val hm).symm.trans hfac
      rw [hx']
      exact ((hcomm m).mul_left hcg).eq
    have he := L.inn_fix (L.inn_normalizer hs hn hne hN
      (show g ∈ L.mlt ⊓ normalizer (N : Set (Perm Q)) from
        ⟨hg.1, centralizer_le_normalizer _ cn⟩))
    rw [sq, mul_eq_one_iff_eq_inv]
    exact (L.commute_inversion ha hg.1 he).symm.mul_inv_cancel.symm.trans hi
  have hB := Paired.trivial_of_centralizer A B (fun u => (pair u).1) J hA
    (fun u => (pair u).2) K hKA hKB root cond
  apply ha'
  apply L.inn_normal_fixed ha hs hn hne hN
  intro n h
  have hz : A ⟨n,h⟩ = 1 := (MulAut.conj p).map_eq_one_iff.mp (hB ⟨n,h⟩)
  have ht' : Commute n t := commutatorElement_eq_one_iff_commute.mp hz
  exact fix n h ht'.symm

omit hn hN in
/-- The inner mapping group of a finite simple noncommutative automorphic
loop of even order has no nontrivial normal abelian subgroup. -/
theorem inn_normal_nonabelian [Finite Q] (hnc : ¬ L.Commutative)
    {S : Subgroup L.inn} (hsn : S.Normal) (hne : S ≠ ⊥) : ¬ IsMulCommutative S := by
  intro hcomm
  let U := S.map L.inn.subtype
  have hU := Subgroup.map_subtype_le S
  have hN' : L.inn ≤ normalizer (U : Set (Perm Q)) := by
    apply (normal_subgroupOf_iff_le_normalizer hU).mp
    change ((S.map L.inn.subtype).comap L.inn.subtype).Normal
    rwa [comap_map_eq_self_of_injective L.inn.subtype_injective]
  have hC : IsMulCommutative U := by
    rw [isMulCommutative_iff]
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    exact (abelian_commute hx hy).map L.inn.subtype
  apply hne
  rw [← map_eq_bot_iff_of_injective S L.inn.subtype_injective]
  exact L.inn_abelian_eq_bot ha hs heven hU hN' (L.inversion_ne_one ha hnc)

omit hn hN in
/-- In particular the inner mapping group of a finite simple noncommutative
automorphic loop of even order has trivial solvable radical. -/
theorem inn_normal_nonsolvable [Finite Q] (hnc : ¬ L.Commutative)
    {S : Subgroup L.inn} (hsn : S.Normal) (hne : S ≠ ⊥) : ¬ Group.IsSolvable S := by
  exact normal_nonsolvable_of_nonabelian
    (L.inn_normal_nonabelian ha hs heven hnc) hsn hne

end Loop
end Palomar
