module

public import Palomar.CharacterCross

/-!
# A character-table obstruction using mixed tensors

For every nonlinear constituent of the permutation representation, its
endomorphism representation must contain an irreducible absent from the
permutation representation and from every mixed Hom between two different
constituents. This uses only the loop translations, with no automorphic or
simplicity assumption.
-/

@[expose] public section

namespace Palomar.Character

open Representation

universe u
variable {Q : Type u} {L : Loop Q} [Fintype Q]

/-- The sum over the translations vanishes on every nontrivial
constituent of the permutation representation. -/
theorem constituent_sum_zero {χ : L.mlt → ℂ} (hc : Constituent L χ)
    (hn : χ ≠ fun _ => 1) : ∑ x, χ (lx L x) = 0 := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl, f, hf⟩ := hc
  let A := ∑ x, ρ (lx L x)
  have hfix (v : V) (y : Q) : f (A v) y = ∑ x, f v x := by
    simp only [A, LinearMap.sum_apply, map_sum, Finset.sum_apply, f.isIntertwining]
    exact Fintype.sum_equiv (L.solveFor y) _ _ (fun _ => rfl)
  have ha (v : V) (g : L.mlt) : ρ g (A v) = A v := by
    apply hf
    rw [f.isIntertwining]
    funext y
    exact (hfix v (g.val⁻¹ y)).trans (hfix v y).symm
  have hzero : A = 0 := by
    apply LinearMap.ext
    intro v
    let s := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (A v)
    have hs (g : L.mlt) : s ∘ₗ Representation.trivial ℂ L.mlt ℂ g = ρ g ∘ₗ s := by
      apply LinearMap.ext
      intro c
      change c • A v = ρ g (c • A v)
      rw [map_smul, ha]
    let F : (Representation.trivial ℂ L.mlt ℂ).IntertwiningMap ρ := ⟨s, hs⟩
    rcases IsIrreducible.surjective_or_eq_zero F with h | h
    · exfalso
      have hd := LinearMap.finrank_le_finrank_of_surjective (f := s) h
      rw [Module.finrank_self] at hd
      have hd' : Module.finrank ℂ V = 1 := hd.antisymm (degree_pos L ρ)
      apply hn
      funext g
      have he : ρ g = ρ 1 := by
        apply LinearMap.ext
        intro w
        obtain ⟨c, rfl⟩ := h w
        rw [← F.isIntertwining, ← F.isIntertwining]
        rfl
      change LinearMap.trace ℂ V (ρ g) = 1
      rw [he]
      change ρ.character 1 = 1
      rw [char_one, hd', Nat.cast_one]
    have hz : (1 : ℂ) • A v = 0 :=
      congrArg (fun T : (Representation.trivial ℂ L.mlt ℂ).IntertwiningMap ρ => T 1) h
    rw [one_smul] at hz
    exact hz
  unfold A at hzero
  simp only [Representation.character, ← map_sum, hzero, map_zero]

variable [Fintype L.mlt]

/-- The ordinary character coefficient of `τ` in `Hom(χ,ψ)`. -/
noncomputable def homCoeff (L : Loop Q) [Fintype L.mlt] (τ χ ψ : L.mlt → ℂ) : ℂ :=
  coeff τ (fun g => χ g⁻¹ * ψ g)

/-- Every irreducible occurring in a mixed Hom is annihilated by the
translation sum. -/
theorem mixed_sum_zero {χ ψ τ : L.mlt → ℂ} (hc : Constituent L χ)
    (hp : Constituent L ψ) (hne : χ ≠ ψ) (ht : Irreducible τ)
    (hn : homCoeff L τ χ ψ ≠ 0) : ∑ x, τ (lx L x) = 0 := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl, f, hf⟩ := hc
  obtain ⟨W, _, _, _, σ, hirr', rfl, g, hg⟩ := hp
  obtain ⟨U, _, _, _, η, hirr'', rfl⟩ := ht
  have hs := average_linHom_zero f hf g hg hne
  have hnon : Nontrivial (η.IntertwiningMap (linHom ρ σ)) := by
    by_contra! h
    apply hn
    rw [homCoeff, show (fun q => ρ.character q⁻¹ * σ.character q) =
      (linHom ρ σ).character by funext q; exact (char_linHom ρ σ q).symm]
    rw [coeff_apply, card_inv_mul_sum_char_mul_char_eq_finrank,
      Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]
  obtain ⟨i, hi⟩ := exists_ne (0 : η.IntertwiningMap (linHom ρ σ))
  have hinj := (IsIrreducible.injective_or_eq_zero i).resolve_right hi
  have hz : ∑ x, η (lx L x) = 0 := by
    apply LinearMap.ext
    intro w
    apply hinj
    simp only [LinearMap.sum_apply, map_sum, i.isIntertwining, LinearMap.zero_apply, map_zero]
    rw [← LinearMap.sum_apply, hs, LinearMap.zero_apply]
  simp only [Representation.character, ← map_sum, hz, map_zero]

/-- The trace of the translation sum on the endomorphism representation
is the loop order times the degree. -/
theorem diagonal_sum {χ : L.mlt → ℂ} (hc : Constituent L χ) :
    ∑ τ ∈ irreducibles L.mlt, homCoeff L τ χ χ * ∑ x, τ (lx L x) =
      (Nat.card Q : ℂ) * χ 1 := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl, f, hf⟩ := hc
  have he (x : Q) := expansion (linHom ρ ρ) (lx L x)
  rw [← sum_char_lx_mul_inv L f hf]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm (ρ.character (lx L x)), ← char_linHom, he]
  simp only [homCoeff, show (fun q => ρ.character q⁻¹ * ρ.character q) =
    (linHom ρ ρ).character by funext q; exact (char_linHom ρ ρ q).symm]

/-- A nontrivial constituent in the endomorphism representation with
nonzero character sum on left translations. -/
theorem diagonal_witness_data {χ : L.mlt → ℂ} (hc : Constituent L χ) (hd : χ 1 ≠ 1) :
    ∃ τ ∈ irreducibles L.mlt, τ ≠ (fun _ => 1) ∧ (∑ x, τ (lx L x)) ≠ 0 ∧ ¬ Constituent L τ ∧ homCoeff L τ χ χ ≠ 0 ∧
      ∀ σ ψ : L.mlt → ℂ, Constituent L σ → Constituent L ψ → σ ≠ ψ →
        homCoeff L τ σ ψ = 0 := by
  classical
  have : Nonempty Q := ⟨L.e⟩
  have hn : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hirr : Irreducible χ := by
    obtain ⟨V, _, _, _, ρ, hρ, hχ, _⟩ := hc
    exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, hχ⟩
  let triv : L.mlt → ℂ := fun _ => 1
  have ht : homCoeff L triv χ χ = 1 := by
    rw [homCoeff, coeff_apply, ← coeff_self hirr, coeff_apply]
    simp only [triv, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  have hdiag := diagonal_sum hc
  have hw : ∃ τ ∈ irreducibles L.mlt, τ ≠ triv ∧
      homCoeff L τ χ χ * (∑ x, τ (lx L x)) ≠ 0 := by
    by_contra! hz
    by_cases hm : triv ∈ irreducibles L.mlt
    · rw [Finset.sum_eq_single_of_mem triv hm hz, ht, one_mul] at hdiag
      simp only [triv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card] at hdiag
      exact hd (mul_left_cancel₀ hn hdiag.symm)
    rw [Finset.sum_eq_zero (fun τ hτ => hz τ hτ (fun he => hm (he ▸ hτ)))] at hdiag
    exact (mul_ne_zero hn (degree_ne_zero hirr)) hdiag.symm
  obtain ⟨τ, hτ, hne, ht'⟩ := hw
  obtain ⟨hcoeff, hsum⟩ := mul_ne_zero_iff.mp ht'
  refine ⟨τ, hτ, hne, hsum, fun h => hsum (constituent_sum_zero h hne), hcoeff,
    fun σ ψ hσ hψ hne' => ?_⟩
  by_contra h
  exact hsum (mixed_sum_zero hσ hψ hne' (mem_irreducibles.mp hτ) h)

/-- Character-table obstruction. The conclusion involves only the group
and the permutation constituents, not a choice of translation transversal. -/
theorem diagonal_witness {χ : L.mlt → ℂ} (hc : Constituent L χ) (hd : χ 1 ≠ 1) :
    ∃ τ ∈ irreducibles L.mlt, ¬ Constituent L τ ∧ homCoeff L τ χ χ ≠ 0 ∧
      ∀ σ ψ : L.mlt → ℂ, Constituent L σ → Constituent L ψ → σ ≠ ψ →
        homCoeff L τ σ ψ = 0 := by
  obtain ⟨τ, ht, _, _, hh⟩ := diagonal_witness_data hc hd
  exact ⟨τ, ht, hh⟩

end Palomar.Character
