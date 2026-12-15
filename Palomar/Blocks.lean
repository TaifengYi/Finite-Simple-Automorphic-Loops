module

public import Palomar.Basic

@[expose] public section

/-!
# Excluding loop actions using an auxiliary geometry

Section 3.4 of the manuscript uses sets of fixed points. The same argument
works with arbitrary subsets, including the supports in §3.1. No simplicity
or automorphic assumption on the loop is needed.
-/

namespace Palomar.Loop

open Equiv

variable {Q A : Type*} (L : Loop Q)

/-- Every element of the multiplication group acts by conjugation on the labels.
The label permutation on the auxiliary set may have a kernel. -/
def Conjugates (d : Q → Perm A) : Prop :=
  ∀ g ∈ L.mlt, ∃ p : Perm A, ∀ x, d (g x) = p * d x * p⁻¹

/-- Transported incidence and a uniformly unavoidable intersection rule
out disjoint blocks. This version also covers exchanges of points and
hyperplanes, where only some of the permutations of the geometry occur. -/
theorem no_disjoint_blocks (B : Q → A → Prop)
    (hB : ∀ g ∈ L.mlt, ∃ p : Perm A,
      (∀ x i, B (g x) (p i) ↔ B x i) ∧ (∃ x i, B x i ∧ B x (p i)))
    {a b : Q} (hab : ∀ i, B a i → ¬ B b i) : False := by
  let r : Q → Q → Prop := fun x y => ∀ i, B x i → ¬ B y i
  have hr : L.Invariant r := by
    intro g hg x y hxy j
    obtain ⟨p, hp, _⟩ := hB g hg
    obtain ⟨i, rfl⟩ := p.surjective j
    exact fun hi hj => hxy i ((hp x i).mp hi) ((hp y i).mp hj)
  obtain ⟨g, hg, h⟩ := L.displacement r hr (a := a) (b := b) hab
  obtain ⟨p, hp, x, i, hi, hpi⟩ := hB g hg
  exact h x (p i) hpi ((hp x i).mpr hi)

/-- A sufficient condition for unavoidable intersection is a point that
shares some block with every other point. -/
theorem no_covering_blocks (B : Q → A → Prop)
    (hB : ∀ g ∈ L.mlt, ∃ p : Perm A, ∀ x i, B (g x) (p i) ↔ B x i)
    (hcover : ∃ i, ∀ j, ∃ x, B x i ∧ B x j)
    {a b : Q} (hab : ∀ i, B a i → ¬ B b i) : False := by
  obtain ⟨i, hi⟩ := hcover
  apply L.no_disjoint_blocks B _ hab
  intro g hg
  obtain ⟨p, hp⟩ := hB g hg
  obtain ⟨x, hx⟩ := hi (p i)
  exact ⟨p, hp, x, i, hx⟩

/-- The fixed-set obstruction of §3.4. -/
theorem no_disjoint_fixed_sets (d : Q → Perm A) (hd : L.Conjugates d)
    (hcover : ∃ i, ∀ j, ∃ x, d x i = i ∧ d x j = j)
    {a b : Q} (hab : ∀ i, d a i = i → d b i ≠ i) : False := by
  apply L.no_covering_blocks (fun x i => d x i = i) _ hcover hab
  intro g hg
  obtain ⟨p, hp⟩ := hd g hg
  exact ⟨p, fun x i => by simp [hp x]⟩

/-- The two-element-set obstruction of §3.1, expressed using supports. -/
theorem no_disjoint_supports (d : Q → Perm A) (hd : L.Conjugates d)
    (hcover : ∃ i, ∀ j, ∃ x, d x i ≠ i ∧ d x j ≠ j)
    {a b : Q} (hab : ∀ i, d a i ≠ i → d b i = i) : False := by
  apply L.no_covering_blocks (fun x i => d x i ≠ i) _ hcover (a := a) (b := b)
    (fun i hi hb => hb (hab i hi))
  intro g hg
  obtain ⟨p, hp⟩ := hd g hg
  exact ⟨p, fun x i => by simp [hp x]⟩

end Palomar.Loop
