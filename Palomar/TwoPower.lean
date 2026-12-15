module

public import Palomar.Affine
public import Palomar.Cartesian
public import Palomar.NaturalAlternating
public import Palomar.Parabolic
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# The degree a power of two reduction

The group-theoretic input is explicitly separated from the loop argument.
The alternatives below are the action properties needed from the classification
in Proposition 10 of Grishkov, Kinyon and Nagy. We do not assume a classification
of transitive linear groups or a result on subgroups of a projective normalizer.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {Q : Type*}

/-- Four sufficient action properties. The regular group need not be abelian.
In the product case only adjacency in the Hamming graph is needed. In the
projective case we use only the action of the unipotent radical and the torus. -/
inductive TwoPowerAction (G : Subgroup (Perm Q)) (e : Q) : Prop where
  | regular (N : Subgroup (Perm Q)) (hN : N ≤ G)
      (hNor : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
      (hReg : Function.Bijective fun n : N => n.val e)
  | product {I : Type} [Finite I] [Nontrivial I] {A : I → Type}
      (f : Q ≃ ∀ i, A i) (hs : ∀ i, 2 < Nat.card (A i))
      (hg : ∀ g ∈ G, ∀ ⦃x y⦄, Cartesian.Near f x y → Cartesian.Near f (g x) (g y))
  | alternating [Fintype Q] [DecidableEq Q] (hn : 6 ≤ Fintype.card Q)
      (hg : alternatingGroup Q ≤ G)
  | projective {F : Type} [Field F] (f : F ≃ {x : Q // x ≠ e})
      (hg : ∀ u b : F, u ≠ 0 → ∃ g ∈ G, g e = e ∧
        ∀ x : F, g (f x).val = (f (u^2*x+b)).val)

/-- The precise external permutation-group statement used in this reduction. -/
def TwoPowerClassification (Q : Type*) : Prop :=
  ∀ (G : Subgroup (Perm Q)) (e : Q), MulAction.IsPreprimitive G Q →
    (∃ n : ℕ, Nat.card Q = 2^n) → TwoPowerAction G e

namespace Loop

variable (L : Loop Q)

open scoped Pointwise

/-- Loop simplicity gives the standard mathlib primitivity predicate. -/
theorem isPreprimitive_mlt (hs : L.Simple) : MulAction.IsPreprimitive L.mlt Q where
  exists_smul_eq x y := by
    refine ⟨⟨L.left y * (L.left x)⁻¹, L.mlt.mul_mem (L.left_mem _) (L.mlt.inv_mem
      (L.left_mem _))⟩, ?_⟩
    change (L.left y * (L.left x)⁻¹) x = y
    rw [Perm.mul_apply, show (L.left x)⁻¹ x = L.e from
      Perm.inv_eq_iff_eq.mpr (L.mul_one x).symm]
    exact L.mul_one _
  isTrivialBlock_of_isBlock {B} hB := by
    let r : Q → Q → Prop := fun x y => ∀ g : L.mlt, g.val x ∈ B ↔ g.val y ∈ B
    have he : Equivalence r :=
      ⟨fun _ _ => Iff.rfl, fun h g => (h g).symm, fun h k g => (h g).trans (k g)⟩
    have hi : L.Invariant r := fun g hg _ _ h k => h (k * (⟨g, hg⟩ : L.mlt))
    have hm {x y : Q} (hx : x ∈ B) (hy : y ∈ B) (g : L.mlt) (h : g.val x ∈ B) :
        g.val y ∈ B := by
      have hEq : g • B = (1 : L.mlt) • B := by
        by_contra hne
        exact Set.disjoint_left.mp (hB hne) (show g.val x ∈ g • B from ⟨x, hx, rfl⟩)
          (by simpa using h)
      have hgy : g.val y ∈ g • B := ⟨y, hy, rfl⟩
      rwa [hEq, one_smul] at hgy
    rcases hs r he hi with hd | hu
    · exact Or.inl (fun _ hx _ hy => hd (fun g => ⟨hm hx hy g, hm hy hx g⟩))
    rcases B.eq_empty_or_nonempty with hb | ⟨x, hx⟩
    · exact Or.inl (hb ▸ Set.subsingleton_empty)
    exact Or.inr (Set.eq_univ_of_forall fun y => (hu x y 1).mp hx)

/-- Exponent two and any of the four action properties imply associativity. -/
theorem associative_of_twoPowerAction [Finite Q] (ha : L.Automorphic)
    (hs : L.Simple) (ht : ∀ x : Q, L.mul x x = L.e) (h : TwoPowerAction L.mlt L.e) :
    L.Associative := by
  cases h with
  | regular N hn hnor hr => exact L.associative_of_regular_normal ha hs N hn hnor hr
  | product f hsize hg => exact (L.not_simple_of_invariant_near f hsize hg hs).elim
  | alternating hn hg => exact (L.no_alternating_natural ha hn hg).elim
  | projective f hg => exact L.associative_of_squareAffine ha ht f hg

/-- The exponent-two case reduced to an explicit permutation-group statement. -/
theorem associative_of_twoPowerClassification [Finite Q] (ha : L.Automorphic)
    (hs : L.Simple) (ht : ∀ x : Q, L.mul x x = L.e) (h : TwoPowerClassification Q) :
    L.Associative :=
  L.associative_of_twoPowerAction ha hs ht
    (h _ _ (L.isPreprimitive_mlt hs) (L.card_power_two_of_exponent_two ha ht))

end Loop
end Palomar
