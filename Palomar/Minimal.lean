module

public import Palomar.Statement
public import Palomar.LocalAction
public import Palomar.Multiple

/-!
# Least counterexamples and the two strict descents

The least order is taken over all finite types in a given universe. The
transport lemma lets descent land in a different universe.
-/

@[expose] public section

namespace Palomar

open Equiv

universe u v w

namespace Loop

variable {Q : Type u} {Y : Type v} {L : Loop Q} {M : Loop Y}

theorem simple_of_surjective {f : Q → Y} (hf : L.Hom M f) (hs : Function.Surjective f)
    (hl : L.Simple) : M.Simple := by
  intro r he hi
  let s := fun x y => r (f x) (f y)
  have hse : Equivalence s := ⟨fun x => he.refl _, he.symm, he.trans⟩
  have hsi : L.Invariant s := by
    intro g hg x y hxy
    obtain ⟨p, hp, he'⟩ := hf.extend hg
    change r (f (g x)) (f (g y))
    rw [he', he']
    exact hi p hp hxy
  rcases hl s hse hsi with h | h
  · left
    intro x y hxy
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact congrArg f (h hxy)
  · right
    intro x y
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact h _ _

theorem transport (e : Q ≃ Y) (L : Loop Q) : ∃ M : Loop Y, L.Hom M e := by
  have hi : L.Invariant (fun x y => e x = e y) := by
    intro g _ x y hxy
    rw [e.injective hxy]
  exact ⟨_, L.hom_ofSurjective e e.surjective hi⟩

theorem associative_of_injective {f : Q → Y} (hf : L.Hom M f) (hi : Function.Injective f)
    (h : M.Associative) : L.Associative := by
  intro x y z
  apply hi
  rw [hf, hf, hf, hf, h]

/-- Counterexample with no smaller counterexample in this universe. -/
structure Minimal (L : Loop Q) : Prop where
  aut : L.Automorphic
  simple : L.Simple
  nonassoc : ¬ L.Associative
  smaller : ∀ (X : Type u) [Finite X] (A : Loop X), Nat.card X < Nat.card Q →
    A.Automorphic → A.Simple → A.Associative

theorem Minimal.induct (h : L.Minimal) [Finite Y] (M : Loop Y)
    (hsize : Nat.card Y < Nat.card Q) (ha : M.Automorphic) (hs : M.Simple) : M.Associative := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Y
  let f := e.trans (Equiv.ulift.{u}).symm
  obtain ⟨A, hA⟩ := transport f M
  apply associative_of_injective hA f.injective
  exact h.smaller _ A ((Nat.card_congr f).symm.trans_lt hsize)
    (automorphic_of_surjective ha f f.surjective hA)
    (simple_of_surjective hA f.surjective hs)

theorem Minimal.no_descent [Finite Q] (h : L.Minimal) {ha : L.Automorphic}
    {S : Subgroup (Perm Q)} {K : Type v} [Group K] [Finite K] [IsSimpleGroup K]
    (A : LocalAction L ha S K) (hn : ¬ IsMulCommutative K) (hne : S ≠ ⊥) : A.j = 1 := by
  by_contra hj
  obtain ⟨ha', hs', hna, hlt⟩ := A.strict_descent hn hj hne
  exact hna (h.induct A.target hlt ha' hs')

section Several

variable {ha : L.Automorphic} {S : Subgroup (Perm Q)}
    {I : Type w} [Finite I] {K : I → Type v} [∀ i, Group (K i)]
    [∀ i, Finite (K i)] [Finite Q]

/-- Corollary 7 in the setting of Lemma 6. -/
theorem LocalAction.strict_descent_multi (A : LocalAction L ha S (∀ i, K i))
    (hp : ∀ c ∈ L.localGroup S, PermutesFactors K (A.act c))
    (j : ∀ i, MulAut (K i)) (hj : ∀ t i, A.j t i = j i (t i))
    (hc : ∀ i, Nontrivial (innerClass (j i)) → 2 < Nat.card (innerClass (j i)))
    (i : I) [IsSimpleGroup (K i)] (hn : ¬ IsMulCommutative (K i)) (hi : j i ≠ 1)
    (hne : S ≠ ⊥) :
    ∃ M : Loop (innerClass (j i)), M.Automorphic ∧ M.Simple ∧ ¬ M.Associative ∧
      Nat.card (innerClass (j i)) < Nat.card Q := by
  obtain ⟨M, hM, hle⟩ := (A.orbitData hp).project j hj hc i
  obtain ⟨hs', hna⟩ := hM.simple_nonassociative hn hi
  exact ⟨M, hM.automorphic, hs', hna, hle.trans_lt (A.size_bound.trans_lt (fixed_card_lt hne))⟩

theorem Minimal.no_descent_multi (h : L.Minimal) (A : LocalAction L ha S (∀ i, K i))
    (hp : ∀ c ∈ L.localGroup S, PermutesFactors K (A.act c))
    (j : ∀ i, MulAut (K i)) (hj : ∀ t i, A.j t i = j i (t i))
    (hc : ∀ i, Nontrivial (innerClass (j i)) → 2 < Nat.card (innerClass (j i)))
    (i : I) [IsSimpleGroup (K i)] (hn : ¬ IsMulCommutative (K i))
    (hne : S ≠ ⊥) : j i = 1 := by
  by_contra hi
  obtain ⟨M, ha', hs', hna, hlt⟩ := A.strict_descent_multi hp j hj hc i hn hi hne
  exact hna (h.induct M hlt ha' hs')

end Several

end Loop

/-- A failure in any universe gives a counterexample of least order. -/
theorem exists_minimal (h : ¬ Kinyon.{u}) :
    ∃ (Q : Type u) (_ : Finite Q) (L : Loop Q), L.Minimal := by
  classical
  let P := fun n : ℕ => ∃ (Q : Type u) (_ : Finite Q) (L : Loop Q),
    Nat.card Q = n ∧ L.Automorphic ∧ L.Simple ∧ ¬ L.Associative
  have hp : ∃ n, P n := by
    by_contra hn
    apply h
    intro Q fin L ha hs
    apply L.isGroup_iff.mpr
    by_contra hna
    exact hn ⟨_, Q, fin, L, rfl, ha, L.simple_iff_normal.mpr hs, hna⟩
  obtain ⟨Q, hfin, L, he, ha, hs, hna⟩ := Nat.find_spec hp
  refine ⟨Q, hfin, L, ha, hs, hna, ?_⟩
  intro X fin M hlt aut simple
  by_contra hn
  exact Nat.find_min hp (hlt.trans_eq he) ⟨X, fin, M, rfl, aut, simple, hn⟩

theorem kinyon_of_no_minimal
    (h : ∀ (Q : Type u) [Finite Q] (L : Loop Q), ¬ L.Minimal) : Kinyon.{u} := by
  by_contra hn
  obtain ⟨Q, hfin, L, hm⟩ := exists_minimal hn
  exact h Q L hm

end Palomar
