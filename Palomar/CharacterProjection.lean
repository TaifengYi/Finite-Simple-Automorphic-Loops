module

public import Palomar.CharacterOrbital

/-!
# Projections onto permutation constituents

A loop displacement acts uniformly on ordered pairs of points. A character
value on it therefore gives a single matrix coefficient of the projection
onto the corresponding permutation constituent. Orthogonality on the set
of translations follows by squaring this projection.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} (L : Loop Q) [Fintype Q]

/-- A projection in the commutant of the loop action. -/
structure IsProjection (P : Matrix Q Q ℂ) : Prop where
  idempotent : P * P = P
  invariant : ∀ g ∈ L.mlt, ∀ x y, P (g x) (g y) = P x y

theorem displacement_trace [DecidableEq Q]
    (P : (action L).IntertwiningMap (action L)) (x y : Q) :
    LinearMap.trace ℂ (Q → ℂ) (P.toLinearMap ∘ₗ action L (lx L y * (lx L x)⁻¹)) =
      (Nat.card Q : ℂ) * LinearMap.toMatrix' P.toLinearMap x y := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Q)]
  change Matrix.trace (LinearMap.toMatrix' (P.toLinearMap ∘ₗ _)) = _
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    action, permRep_single, Subgroup.coe_subtype]
  let c := P.toLinearMap (Pi.single y 1) x
  have hconst : (Nat.card Q : ℂ) * c = ∑ _ : Q, c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [hconst]
  symm
  apply Fintype.sum_equiv (L.left x)
  intro t
  have he : (lx L y * (lx L x)⁻¹).val (L.left x t) = L.mul y t := by
    change (L.left y * (L.left x)⁻¹) (L.left x t) = L.mul y t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, L.left_apply]
  rw [he]
  simpa only [c, LinearMap.toMatrix'_apply, Subgroup.coe_subtype, rx_apply, Loop.left_apply] using
    (matrix_invariant L.mlt.subtype P (rx L t) x y).symm

variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V}

/-- Projection coordinates in terms of character values at displacements. -/
theorem exists_projection (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    ∃ P : Matrix Q Q ℂ, IsProjection L P ∧
      ∀ x y, ρ.character (lx L y * (lx L x)⁻¹) = (Nat.card Q : ℂ) * P x y := by
  classical
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  let A := f.comp r
  have hA : A.comp A = A := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact congrArg f (hr (r v))
  refine ⟨LinearMap.toMatrix' A.toLinearMap, ⟨?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← IntertwiningMap.comp_toLinearMap, hA]
  · intro g hg
    exact matrix_invariant L.mlt.subtype A ⟨g, hg⟩
  intro x y
  rw [← displacement_trace]
  have he (g : L.mlt) : ρ g = (r.toLinearMap ∘ₗ action L g) ∘ₗ f.toLinearMap := by
    apply LinearMap.ext
    intro v
    change ρ g v = r (action L g (f v))
    rw [← f.isIntertwining, hr]
  rw [Representation.character, he, LinearMap.trace_comp_comm']
  rfl

/-- The inverse displacement evaluates to the character at the left
translation by the solution of `x * t = e`. No inverse law is needed. -/
theorem char_lx_inv (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (x : Q) :
    ρ.character (lx L x)⁻¹ = ρ.character (lx L (L.solveFor L.e x)) := by
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  have hx : P x L.e = P L.e (L.solveFor L.e x) := by
    simpa using hp.invariant _ (L.left_mem x) L.e (L.solveFor L.e x)
  simpa [hx] using (hc x L.e).trans
    ((congrArg ((Nat.card Q : ℂ) * ·) hx).trans (hc L.e (L.solveFor L.e x)).symm)

/-- Orthogonality on left translations. The degree is the value at the identity. -/
theorem sum_char_lx_mul_inv (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    ∑ x, ρ.character (lx L x) * ρ.character (lx L x)⁻¹ =
      (Nat.card Q : ℂ) * ρ.character 1 := by
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  have hleft (x : Q) : ρ.character (lx L x) = (Nat.card Q : ℂ) * P L.e x := by
    simpa using hc L.e x
  have hright (x : Q) : ρ.character (lx L x)⁻¹ = (Nat.card Q : ℂ) * P x L.e := by
    simpa using hc x L.e
  have hd : ρ.character 1 = (Nat.card Q : ℂ) * P L.e L.e := by
    simpa using hc L.e L.e
  simp only [hleft, hright, hd]
  have hm := congrArg (fun A : Matrix Q Q ℂ => A L.e L.e) hp.idempotent
  simp only [Matrix.mul_apply] at hm
  rw [← hm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Palomar.Character
