module

public import Palomar.CharacterTensor

/-!
# Translation matrix coefficients in tensor products

For every irreducible permutation constituent, its left translation
matrices are linear functions of the projected point vectors. The reason
is that translating a basis point by `Lₓ` also translates `x` by a right
translation. The analogous statement holds with left and right exchanged.
The factorization is preserved by tensor products.
-/

@[expose] public section

namespace Palomar.Character

open Representation
open scoped TensorProduct

universe u
variable {Q : Type u} {L : Loop Q} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Fintype Q] [DecidableEq Q]

/-- Linear extension from the point vectors of the permutation module. -/
noncomputable def onPoints (u : Q → V) : (Q → ℂ) →ₗ[ℂ] V :=
  (Pi.basisFun ℂ Q).constr ℂ u

@[simp] theorem onPoints_single (u : Q → V) (x : Q) :
    onPoints u (Pi.single x 1) = u x := by
  simpa only [onPoints, Pi.basisFun_apply] using (Pi.basisFun ℂ Q).constr_basis ℂ u x

theorem onPoints_ext {A B : (Q → ℂ) →ₗ[ℂ] V}
    (h : ∀ x, A (Pi.single x 1) = B (Pi.single x 1)) : A = B := by
  apply (Pi.basisFun ℂ Q).ext
  simpa only [Pi.basisFun_apply] using h

/-- Matrix coefficients of the translations factor through a single
equivariant linear image of the point vectors. -/
def FactorsThroughPoints (t : Q → L.mlt) (ρ : Representation ℂ L.mlt V) : Prop :=
  ∃ T : (action L).IntertwiningMap ρ, ∀ v : V, ∃ B : Module.End ℂ V, ∀ x,
    ρ (t x) v = B (T (Pi.single x 1))

variable {ρ : Representation ℂ L.mlt V} {σ : Representation ℂ L.mlt W}

theorem factors_of_constituent (t s : Q → L.mlt)
    (ht : ∀ x y, (t x).val y = (s y).val x)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    FactorsThroughPoints (L := L) t ρ := by
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  refine ⟨r, fun v => ⟨∑ y, f v y • ρ (s y), fun x => ?_⟩⟩
  have hexp : f v = ∑ y, f v y • (Pi.single y 1 : Q → ℂ) := by
    funext z
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  have he : ρ (t x) v = r (action L (t x) (f v)) := by rw [r.isIntertwining, hr]
  rw [he]
  conv_lhs => rw [hexp]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← r.isIntertwining]
  simp only [action, permRep_single, Subgroup.coe_subtype, ht]

/-- The factorization persists for arbitrary tensor products. -/
theorem FactorsThroughPoints.tensor {t : Q → L.mlt}
    (hρ : FactorsThroughPoints (L := L) t ρ) (hσ : FactorsThroughPoints (L := L) t σ) :
    FactorsThroughPoints (L := L) t (tprod ρ σ) := by
  obtain ⟨T, hT⟩ := hρ
  obtain ⟨S, hS⟩ := hσ
  let U : Q → V ⊗[ℂ] W := fun x => T (Pi.single x 1) ⊗ₜ[ℂ] S (Pi.single x 1)
  have hU (g : L.mlt) : onPoints U ∘ₗ action L g = tprod ρ σ g ∘ₗ onPoints U := by
    apply onPoints_ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, onPoints_single, Representation.tprod_apply]
    change onPoints U (action L g (Pi.single x 1)) =
      TensorProduct.map (ρ g) (σ g) (T (Pi.single x 1) ⊗ₜ[ℂ] S (Pi.single x 1))
    rw [TensorProduct.map_tmul, ← T.isIntertwining, ← S.isIntertwining]
    simp only [action, permRep_single, onPoints_single, U]
  refine ⟨⟨onPoints U, hU⟩, ?_⟩
  intro w
  change ∃ B : Module.End ℂ (V ⊗[ℂ] W), ∀ x,
    tprod ρ σ (t x) w = B (onPoints U (Pi.single x 1))
  induction w using TensorProduct.inductionOn with
  | tmul v w =>
    obtain ⟨A, hA⟩ := hT v
    obtain ⟨B, hB⟩ := hS w
    exact ⟨TensorProduct.map A B, fun x => by
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hA, hB, onPoints_single]
      exact (TensorProduct.map_tmul _ _ _ _).symm⟩
  | add v w hv hw =>
    obtain ⟨A, hA⟩ := hv
    obtain ⟨B, hB⟩ := hw
    exact ⟨A + B, fun x => by rw [map_add, hA, hB, LinearMap.add_apply]⟩

/-- Products of irreducible permutation constituents, allowing repeated
factors and any positive length. -/
inductive SphericalProduct (L : Loop Q) : (L.mlt → ℂ) → Prop
  | single {χ : L.mlt → ℂ} : Constituent L χ → SphericalProduct L χ
  | mul {χ ψ : L.mlt → ℂ} : SphericalProduct L χ → SphericalProduct L ψ →
      SphericalProduct L (χ * ψ)

theorem SphericalProduct.factors {χ : L.mlt → ℂ} (hc : SphericalProduct L χ)
    (t s : Q → L.mlt) (ht : ∀ x y, (t x).val y = (s y).val x) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (η : Representation ℂ L.mlt U), χ = η.character ∧ FactorsThroughPoints (L := L) t η := by
  induction hc with
  | single hc =>
    obtain ⟨A, _, _, _, η, _, he, f, hf⟩ := hc
    exact ⟨A, inferInstance, inferInstance, inferInstance, η, he,
      factors_of_constituent t s ht f hf⟩
  | mul _ _ ha hb =>
    obtain ⟨A, _, _, _, η, he, hη⟩ := ha
    obtain ⟨B, _, _, _, ξ, he', hξ⟩ := hb
    exact ⟨A ⊗[ℂ] B, inferInstance, inferInstance, inferInstance, tprod η ξ,
      by rw [char_tensor, he, he'], hη.tensor hξ⟩

end Palomar.Character
