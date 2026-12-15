module

public import Palomar.CharacterFixed

/-!
# Translation averages of mixed tensor products

For any loop, averaging conjugates of a matrix unit by all left translations
gives a single displacement by right translations. Thus the averaging
operator sends the whole matrix space into the linear span of the group
action. In particular, the average on Hom between distinct constituents
vanishes as a linear map.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V W : Type*} {L : Loop Q}

noncomputable def matrixUnit [DecidableEq Q] (a b : Q) : Module.End ℂ (Q → ℂ) :=
  (LinearMap.proj b).smulRight (Pi.single a 1)

theorem matrixUnit_apply [DecidableEq Q] (a b : Q) (v : Q → ℂ) :
    matrixUnit a b v = v b • (Pi.single a 1 : Q → ℂ) := rfl

variable [Fintype Q]

theorem matrixUnit_decompose [DecidableEq Q] (A : Module.End ℂ (Q → ℂ)) :
    A = ∑ a, ∑ b, (A (Pi.single b 1) a) • matrixUnit a b := by
  apply LinearMap.toMatrix'.injective
  ext i j
  simp only [LinearMap.toMatrix'_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, matrixUnit_apply, Pi.smul_apply, smul_eq_mul]
  simp [Pi.single_apply]

/-- Conjugating a matrix unit by the left translations and summing
gives the matrix of the right displacement. -/
theorem matrixUnit_average [DecidableEq Q] (a b : Q) :
    (∑ x, (linHom (action L) (action L)) (lx L x) (matrixUnit a b)) =
      action L (rx L a * (rx L b)⁻¹) := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.sum_apply, Finset.sum_apply, linHom_apply, LinearMap.comp_apply,
    matrixUnit_apply, map_smul, action, permRep_single, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single ((L.right a)⁻¹ i)]
  · have he : L.mlt.subtype (lx L ((L.right a)⁻¹ i)) a = i :=
      (L.right a).apply_symm_apply i
    rw [he, Pi.single_eq_same, mul_one, permRep_apply, permRep_apply,
      Subgroup.coe_subtype, Subgroup.coe_inv, inv_inv]
    change v (L.mul ((L.right a)⁻¹ i) b) = v ((L.right a * (L.right b)⁻¹)⁻¹ i)
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, L.right_apply]
  intro x hx
  have he : i ≠ L.mlt.subtype (lx L x) a := fun h =>
    hx ((Equiv.Perm.inv_eq_iff_eq.mpr (show i = L.right a x from h)).symm)
  rw [Pi.single_eq_of_ne he, mul_zero]

/-- The full averaging operator has image in the span of the group action. -/
theorem average_formula [DecidableEq Q] (A : Module.End ℂ (Q → ℂ)) :
    ∑ x, linHom (action L) (action L) (lx L x) A =
      ∑ a, ∑ b, (A (Pi.single b 1) a) • action L (rx L a * (rx L b)⁻¹) := by
  conv_lhs => arg 2; ext x; rw [matrixUnit_decompose A]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, matrixUnit_average]

variable [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ L.mlt V} {σ : Representation ℂ L.mlt W}
  [ρ.IsIrreducible] [σ.IsIrreducible]

/-- A mixed tensor of distinct constituents is annihilated by the sum over
the left translations. This is stronger than a zero character sum. -/
theorem average_linHom_zero (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (g : σ.IntertwiningMap (action L)) (hg : Function.Injective g)
    (hne : ρ.character ≠ σ.character) : ∑ x, linHom ρ σ (lx L x) = 0 := by
  classical
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  obtain ⟨s, hs⟩ := intertwiner_retraction g hg
  have hzero (v : V) : s (f v) = 0 := by
    rcases IsIrreducible.bijective_or_eq_zero (s.comp f) with h | h
    · exact (hne (char_iso ((s.comp f).ofBijective h))).elim
    exact congrArg (fun F : ρ.IntertwiningMap σ => F v) h
  apply LinearMap.ext
  intro B
  apply LinearMap.ext
  intro v
  let A := g.toLinearMap ∘ₗ B ∘ₗ r.toLinearMap
  have he := congrArg (fun U : Module.End ℂ (Q → ℂ) => s (U (f v)))
    (average_formula (L := L) A)
  have hl (x : Q) :
      s ((linHom (action L) (action L) (lx L x) A) (f v)) = (linHom ρ σ (lx L x) B) v := by
    simp only [linHom_apply, LinearMap.comp_apply]
    change s (action L (lx L x) (g (B (r (action L (lx L x)⁻¹ (f v)))))) = _
    rw [← f.isIntertwining, hr, ← g.isIntertwining, hs]
  have hright (p : L.mlt) : s (action L p (f v)) = 0 := by
    rw [← f.isIntertwining, hzero]
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sum,
    map_smul, hl, hright, smul_zero, Finset.sum_const_zero] using he

end Palomar.Character
