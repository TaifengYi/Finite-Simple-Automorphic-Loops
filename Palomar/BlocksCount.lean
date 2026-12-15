module

public import Palomar.Blocks
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Averaging and doubly transitive auxiliary actions

If a subset of a transitive set has size less than the square root of the
degree, it has a disjoint translate. Counting incidences with every group
element, with multiplicities, avoids any choice of an orbit transversal.
-/

open Equiv MulAction Finset

namespace Palomar

variable {G A : Type*} [Group G] [Fintype G] [Fintype A] [MulAction G A]

/-- The transitive averaging argument in §3.4, using only natural numbers. -/
theorem exists_disjoint_translate (G : Type*) [Group G] [Fintype G] [MulAction G A]
    [IsPretransitive G A] (s : Finset A) (hs : s.card * s.card < Fintype.card A) :
    ∃ g : G, ∀ a ∈ s, g • a ∉ s := by
  classical
  let f (a : A) (g : G) : ℕ := if g • a ∈ s then 1 else 0
  have hrow (g : G) : ∑ a, f a g = s.card := by
    calc
      _ = ∑ a : A, if a ∈ s then 1 else 0 :=
        Equiv.sum_comp (MulAction.toPerm g) (fun a : A => if a ∈ s then 1 else (0 : ℕ))
      _ = s.card := by simp
  have hA : 0 < Fintype.card A := (Nat.zero_le _).trans_lt hs
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hA
  let r := ∑ g : G, f a₀ g
  have hcol (a : A) : ∑ g : G, f a g = r := by
    obtain ⟨t, ht⟩ := exists_smul_eq G a₀ a
    calc
      _ = ∑ g : G, f a₀ (g * t) := by simp [f, mul_smul, ht]
      _ = r := Equiv.sum_comp (Equiv.mulRight t) (f a₀)
  have hsum : Fintype.card A * r = Fintype.card G * s.card := by
    calc
      _ = ∑ a : A, ∑ g : G, f a g := by simp [hcol]
      _ = ∑ g : G, ∑ a : A, f a g := Finset.sum_comm
      _ = _ := by simp [hrow]
  by_contra! h
  have hlower : Fintype.card G ≤ s.card * r := by
    calc
      _ = ∑ _g : G, 1 := by simp
      _ ≤ ∑ g : G, ∑ a ∈ s, f a g := by
        refine Finset.sum_le_sum fun g _ => ?_
        obtain ⟨a, ha, hag⟩ := h g
        calc
          1 = f a g := by simp [f, hag]
          _ ≤ _ := Finset.single_le_sum (f := fun a => f a g) (fun _ _ => Nat.zero_le _) ha
      _ = ∑ a ∈ s, ∑ g : G, f a g := Finset.sum_comm
      _ = _ := by simp [hcol]
  apply Nat.lt_irrefl (Fintype.card G * Fintype.card A)
  calc
    _ ≤ s.card * r * Fintype.card A := Nat.mul_le_mul_right _ hlower
    _ = Fintype.card A * r * s.card := by ac_rfl
    _ = Fintype.card G * (s.card * s.card) := by rw [hsum, Nat.mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left hs Fintype.card_pos

namespace Loop

variable {Q : Type*} (L : Loop Q)

/-- A whole orbit of small subsets for a doubly transitive group cannot be
labelled equivariantly by loop points. Injectivity is unnecessary. -/
theorem no_small_blocks (B : Q → A → Prop)
    (hB : ∀ g ∈ L.mlt, ∃ p : Perm A, ∀ x i, B (g x) (p i) ↔ B x i)
    [IsMultiplyPretransitive G A 2] (s : Finset A)
    (hs : s.card * s.card < Fintype.card A) (hs₂ : 1 < s.card)
    (hfull : ∀ g : G, ∃ x, ∀ i, B x (g • i) ↔ i ∈ s) : False := by
  have : IsPretransitive G A := isPretransitive_of_is_two_pretransitive
  obtain ⟨g, hg⟩ := exists_disjoint_translate G s hs
  obtain ⟨a, ha⟩ := hfull 1
  simp only [one_smul] at ha
  obtain ⟨b, hb⟩ := hfull g
  refine L.no_covering_blocks B hB ?_ (a := a) (b := b) ?_
  · obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hs₂
    refine ⟨i, fun k => ?_⟩
    by_cases hik : i = k
    · exact ⟨a, (ha _).mpr hi, (ha _).mpr (hik ▸ hi)⟩
    obtain ⟨t, hti, htj⟩ :=
      (MulAction.is_two_pretransitive_iff.mp (inferInstance : IsMultiplyPretransitive G A 2)) hij hik
    obtain ⟨x, hx⟩ := hfull t
    exact ⟨x, hti ▸ (hx i).mpr hi, htj ▸ (hx j).mpr hj⟩
  · intro i hai hbi
    obtain ⟨j, rfl⟩ := (MulAction.toPerm g : Perm A).surjective i
    exact hg j ((hb _).mp hbi) ((ha _).mp hai)

/-- §3.4 with the auxiliary geometry given by fixed points. -/
theorem no_small_fixed_sets (d : Q → Perm A) (hd : L.Conjugates d)
    [IsMultiplyPretransitive G A 2] (s : Finset A)
    (hs : s.card * s.card < Fintype.card A) (hs₂ : 1 < s.card)
    (hfull : ∀ g : G, ∃ x, ∀ i, d x (g • i) = g • i ↔ i ∈ s) : False := by
  apply L.no_small_blocks (fun x i => d x i = i) _ s hs hs₂ hfull
  intro g hg
  obtain ⟨p, hp⟩ := hd g hg
  exact ⟨p, fun x i => by simp [hp x]⟩

end Loop
end Palomar
