module

public import Palomar.CharacterSupport

/-!
# A necessary fusion condition for loop multiplication groups

For each nonlinear permutation constituent `χ`, there must be a
nonspherical irreducible `τ` in `χ* χ` and a nontrivial permutation
constituent `ψ` such that every product of permutation constituents
containing `τ` also contains both the trivial character and `ψ`.

All data in the test can be taken from the ordinary character table
and the permutation character.
-/

@[expose] public section

namespace Palomar.Character

open Representation

universe u
variable {Q : Type u} {L : Loop Q} [Fintype Q] [Fintype L.mlt]

/-- Irreducibility is preserved by the dual character.
Nonzero multiplicity in the dual gives embeddings in both directions
after dualizing, hence equality of the two degrees. -/
theorem irreducible_dual {χ : L.mlt → ℂ} (hc : Irreducible χ) :
    Irreducible (fun g => χ g⁻¹) := by
  have hne := degree_ne_zero hc
  obtain ⟨V, _, _, _, ρ, hirr, rfl⟩ := hc
  have he : ρ.dual.character = fun g => ρ.character g⁻¹ := funext (char_dual ρ)
  rw [← he]
  have hsum : (∑ ψ ∈ irreducibles L.mlt, coeff ψ ρ.dual.character * ψ 1) ≠ 0 := by
    rw [← expansion, char_dual, inv_one]
    exact hne
  obtain ⟨ψ, hp, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hcoeff := (mul_ne_zero_iff.mp hh).1
  have hψ := mem_irreducibles.mp hp
  obtain ⟨W, _, _, _, σ, hirr', rfl⟩ := hψ
  have heq : coeff ρ.character σ.dual.character = coeff σ.character ρ.dual.character := by
    rw [coeff_apply, coeff_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [char_dual, char_dual, mul_comm]
  obtain ⟨i, hi⟩ := embedding_of_coeff (ρ := σ) (σ := ρ.dual) hcoeff
  obtain ⟨j, hj⟩ := embedding_of_coeff (ρ := ρ) (σ := σ.dual) (heq ▸ hcoeff)
  have h₁ := LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) hi
  have h₂ := LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) hj
  rw [Subspace.dual_finrank_eq] at h₂
  have hdim := h₁.antisymm ((Subspace.dual_finrank_eq (K := ℂ) (V := V)).le.trans h₂)
  have hs : Function.Surjective i :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := i.toLinearMap)).mp hi
  exact ⟨W, inferInstance, inferInstance, inferInstance, σ, hirr',
    (char_iso (i.ofBijective ⟨hi, hs⟩)).symm⟩

theorem constituent_coeff {χ : L.mlt → ℂ} (hc : Constituent L χ) :
    coeff χ (action L).character = 1 := by
  have hp : L.mlt ≤ L.mlt.subtype.range := fun g hg => ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨V, _, _, _, ρ, hirr, rfl, f, hf⟩ := hc
  have hρ : Irreducible ρ.character :=
    ⟨V, inferInstance, inferInstance, inferInstance, ρ, hirr, rfl⟩
  have : Nontrivial V := Module.finrank_pos_iff.mp (degree_pos L ρ)
  have hne : f ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hf (by rw [he]; rfl))
  exact (permCoeff_zero_or_one L L.mlt.subtype hp hρ).resolve_left
    (coeff_of_intertwiner f hne)

/-- The permutation character is self-dual, as is its set of constituents. -/
theorem constituent_dual {χ : L.mlt → ℂ} (hc : Constituent L χ) :
    Constituent L (fun g => χ g⁻¹) := by
  have hirr : Irreducible χ := by
    obtain ⟨V, _, _, _, ρ, hρ, he, _⟩ := hc
    exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, he⟩
  have hinv (g : L.mlt) : (action L).character g⁻¹ = (action L).character g := by
    rw [action, permRep_character, permRep_character, map_inv]
    congr 1
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun _ => Equiv.Perm.inv_eq_iff_eq.trans eq_comm
  apply constituent_of_coeff (irreducible_dual (L := L) hirr)
  rw [← constituent_coeff hc, coeff_apply, coeff_apply]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv L.mlt)
  intro g
  simp only [Equiv.inv_apply, hinv]

/-- A nonzero translation sum forces the trivial character in all
products of permutation constituents containing the given irreducible. -/
theorem trivial_of_sum_ne_zero {τ φ : L.mlt → ℂ} (hτ : Irreducible τ)
    (hs : (∑ x, τ (lx L x)) ≠ 0) (hφ : SphericalProduct L φ) (hc : coeff τ φ ≠ 0) :
    coeff (fun _ => 1) φ ≠ 0 := by
  classical
  obtain ⟨A, _, _, _, η, hη, rfl⟩ := hτ
  obtain ⟨B, _, _, _, ξ, rfl, T, hT⟩ := hφ.factors (lx L) (rx L) (fun _ _ => rfl)
  obtain ⟨i, hi⟩ := embedding_of_coeff (ρ := η) (σ := ξ) hc
  let u : Q → ℂ := fun _ => 1
  have hu : u = ∑ x : Q, (Pi.single x 1 : Q → ℂ) := by
    funext z
    simp [u, Pi.single_apply, Finset.sum_apply]
  have hne : T u ≠ 0 := by
    intro hz
    apply hs
    have he : ∑ x, η (lx L x) = 0 := by
      apply LinearMap.ext
      intro v
      apply hi
      obtain ⟨D, hD⟩ := hT (i v)
      rw [hu, map_sum] at hz
      simp only [LinearMap.sum_apply, map_sum, i.isIntertwining, hD,
        ← map_sum D, hz, LinearMap.zero_apply, map_zero]
    simp only [Representation.character, ← map_sum, he, map_zero]
  have hfix (g : L.mlt) : ξ g (T u) = T u := by
    rw [← T.isIntertwining]
    rfl
  let F := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (T u)
  have hF (g : L.mlt) : F ∘ₗ Representation.trivial ℂ L.mlt ℂ g = ξ g ∘ₗ F := by
    apply LinearMap.ext
    intro c
    change c • T u = ξ g (c • T u)
    rw [map_smul, hfix]
  let U : (Representation.trivial ℂ L.mlt ℂ).IntertwiningMap ξ := ⟨F, hF⟩
  have hn : U ≠ 0 := by
    intro h
    have hz : (1 : ℂ) • T u = 0 :=
      congrArg (fun a : (Representation.trivial ℂ L.mlt ℂ).IntertwiningMap ξ => a 1) h
    rw [one_smul] at hz
    exact hne hz
  have ht : (Representation.trivial ℂ L.mlt ℂ).character = fun _ => 1 := by
    funext g
    change LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = 1
    simp
  rw [← ht]
  exact coeff_of_intertwiner U hn

/-- The ordinary table criterion. The witness `τ` occurs in the
endomorphism representation of `χ` and in no mixed Hom. In addition,
every spherical product containing it includes both `1` and the same
nontrivial spherical constituent `ψ`. -/
theorem fusion_obstruction {χ : L.mlt → ℂ} (hc : Constituent L χ) (hd : χ 1 ≠ 1) :
    ∃ τ ∈ irreducibles L.mlt, ¬ Constituent L τ ∧ homCoeff L τ χ χ ≠ 0 ∧
      (∀ α β : L.mlt → ℂ, Constituent L α → Constituent L β → α ≠ β →
        homCoeff L τ α β = 0) ∧
      ∃ ψ, Constituent L ψ ∧ ψ ≠ (fun _ => 1) ∧ homCoeff L ψ χ χ ≠ 0 ∧
        ∀ φ, SphericalProduct L φ → coeff τ φ ≠ 0 →
          coeff (fun _ => 1) φ ≠ 0 ∧ coeff ψ φ ≠ 0 := by
  obtain ⟨τ, ht, hne, hs, hn, hdiag, hmix⟩ := diagonal_witness_data hc hd
  have hirr := mem_irreducibles.mp ht
  obtain ⟨ψ, hp, hψ, hall⟩ := common_spherical_support (L := L) hirr hne
  have he : SphericalProduct L ((fun g => χ g⁻¹) * χ) :=
    .mul (.single (constituent_dual hc)) (.single hc)
  exact ⟨τ, ht, hn, hdiag, hmix, ψ, hp, hψ, hall _ he hdiag,
    fun _ hφ hcoeff => ⟨trivial_of_sum_ne_zero hirr hs hφ hcoeff, hall _ hφ hcoeff⟩⟩

end Palomar.Character
