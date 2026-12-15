module

public import Palomar.CharacterMultiplicity
public import Palomar.CharacterExpansion

/-!
# The character test

If a finite group action contains the translations of a loop, its fixed
point counts are sums of distinct irreducible character values. This yields
the numerical bound of Section 4.1. The real-part formulation works at
arbitrary elements, and the summands are integers at involutions.
-/

@[expose] public section

namespace Palomar.Character

universe u

variable {G Q : Type u} [Group G]

theorem permCoeff_zero_or_one [Fintype G] [Finite Q] (L : Loop Q)
    (p : G →* Equiv.Perm Q) (hp : L.mlt ≤ p.range) {χ : G → ℂ} (hχ : Irreducible χ) :
    coeff χ (permRep p ℂ).character = 0 ∨ coeff χ (permRep p ℂ).character = 1 := by
  obtain ⟨_, _, _, _, σ, _, rfl⟩ := hχ
  rw [coeff_apply, Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  have h := permRep_multiplicity_le_one L p hp σ
  have hd : Module.finrank ℂ (σ.IntertwiningMap (permRep p ℂ)) = 0 ∨
      Module.finrank ℂ (σ.IntertwiningMap (permRep p ℂ)) = 1 := by omega
  rcases hd with h0 | h1
  · exact Or.inl (by rw [h0, Nat.cast_zero])
  exact Or.inr (by rw [h1, Nat.cast_one])

/-- The same subset of irreducible characters accounts for the fixed points
of every group element. -/
theorem fixedPoints_eq_sum [Finite G] [Finite Q] (L : Loop Q)
    (p : G →* Equiv.Perm Q) (hp : L.mlt ≤ p.range) :
    ∃ s ⊆ irreducibles G, ∀ g : G,
      (Nat.card {x : Q // p g x = x} : ℂ) = ∑ χ ∈ s, χ g := by
  classical
  let _ := Fintype.ofFinite G
  let φ := (permRep p ℂ).character
  refine ⟨(irreducibles G).filter (fun χ => coeff χ φ = 1),
    Finset.filter_subset _ _, fun g => ?_⟩
  rw [← permRep_character p ℂ g, expansion, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ hχ
  rcases permCoeff_zero_or_one L p hp (mem_irreducibles.mp hχ) with h0 | h1
  · simp [φ, h0]
  simp [φ, h1]

/-- The positive-value upper bound. It holds also for non-involutions if
the real part of each character value is taken. -/
theorem fixedPoints_le_character_sum [Finite G] [Finite Q] (L : Loop Q)
    (p : G →* Equiv.Perm Q) (hp : L.mlt ≤ p.range) (g : G) :
    (Nat.card {x : Q // p g x = x} : ℝ) ≤
      ∑ χ ∈ irreducibles G, max 0 (χ g).re := by
  obtain ⟨s, hs, h⟩ := fixedPoints_eq_sum L p hp
  have hr := congrArg Complex.re (h g)
  rw [Complex.natCast_re, Complex.re_sum] at hr
  rw [hr]
  exact (Finset.sum_le_sum (s := s) (fun χ _ => le_max_right 0 (χ g).re)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_left _ _))

/-- Character values on involutions are integers. Each eigenvalue in the
trace is either `1` or `-1`. -/
theorem integer_of_square_one {χ : G → ℂ} (hχ : Irreducible χ)
    {g : G} (hg : g ^ 2 = 1) : ∃ z : ℤ, χ g = z := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  rw [Representation.character, Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits _)]
  have integer_sum : ∀ s : Multiset ℂ, (∀ x ∈ s, x ^ 2 = 1) → ∃ z : ℤ, s.sum = z := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | cons a s ih =>
      intro hs
      obtain ⟨z, hz⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.sum_cons, hz]
      rcases sq_eq_one_iff.mp (hs a (Multiset.mem_cons_self _ _)) with h | h
      · exact ⟨1 + z, by rw [h, Int.cast_add, Int.cast_one]⟩
      exact ⟨-1 + z, by rw [h, Int.cast_add, Int.cast_neg, Int.cast_one]⟩
  apply integer_sum
  intro x hx
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
    (Polynomial.isRoot_of_mem_roots hx)).exists_hasEigenvector
  apply smul_left_injective (R := ℂ) hv.2
  change x ^ 2 • v = (1 : ℂ) • v
  rw [← hv.pow_apply, ← map_pow, hg, map_one, one_smul]
  rfl

end Palomar.Character
