module

public import Palomar.CharacterVanishing

/-!
# A sufficient condition for the square-degree identity

For groups, conjugating by all loop elements gives the uniform average
over each suborbit. Under this same hypothesis on the inner maps
`Tᵧ = Lᵧ⁻¹ Rᵧ`, the inversion trace of a self-dual permutation constituent
squares to its degree. The trace is zero on the other constituents.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} {L : Loop Q} [Fintype Q]

/-- The inner maps given by comparing a left and right translation
average each point uniformly over its stabilizer orbit. -/
def UniformTwists (L : Loop Q) : Prop :=
  ∀ x : Q, ∀ F : Q → ℂ, ∀ _ : Fintype (suborbit L x),
    (subdegree L x : ℂ) * (∑ y, F (L.twist y x)) =
      (Nat.card Q : ℂ) * ∑ z : suborbit L x, F z.val

variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V} [ρ.IsIrreducible]

/-- The product formula for the average over all twists. -/
theorem UniformTwists.product (hu : UniformTwists L)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (a b : Q) :
    (∑ y, ρ.character (lx L (L.twist y b) * (lx L a)⁻¹)) * ρ.character 1 =
      (Nat.card Q : ℂ) * (ρ.character (lx L a)⁻¹ * ρ.character (lx L b)) := by
  classical
  have : Nonempty (suborbit L b) := ⟨⟨b, MulAction.mem_orbit_self b⟩⟩
  have hn : (subdegree L b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (degree_pos L ρ).ne'
  have he : ∑ z : suborbit L b, ρ.character (lx L z.val * (lx L a)⁻¹) =
      ((subdegree L b : ℂ) * (ρ.character (lx L b) / Module.finrank ℂ V)) *
        ρ.character (lx L a)⁻¹ := by
    simp only [Representation.character, map_mul ρ]
    rw [← map_sum, ← Finset.sum_mul, suborbit_scalar f hf b, smul_mul_assoc, one_mul,
      map_smul, smul_eq_mul]
    rfl
  have h := hu b (fun x => ρ.character (lx L x * (lx L a)⁻¹)) inferInstance
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, h, he, char_one]
  field_simp

/-- A trace formula for a permutation constituent, assuming uniformity. -/
theorem UniformTwists.trace_square (hu : UniformTwists L) (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) :
    (Nat.card Q : ℂ) * (tracePart (L := L) ρ.character (L.inversion ha)) ^ 2 =
      ∑ x, ρ.character (lx L x)⁻¹ * ρ.character (lx L x)⁻¹ := by
  have : Nonempty Q := ⟨L.e⟩
  have hn : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← twist_trace_sq ha f hf]
  simp only [tracePart, Equiv.Perm.mul_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hu.product f hf x (L.inversion ha x), inv_mul_cancel_left₀ hn]
  have hx : L.inversion ha x = L.solveFor L.e x := rfl
  rw [hx, ← char_lx_inv L f hf x]

variable [Fintype L.mlt]

/-- When twisting is uniform, the squared inversion trace equals the
degree precisely on the self-dual constituents, and vanishes otherwise. -/
theorem UniformTwists.indicator (hu : UniformTwists L) (ha : L.Automorphic)
    {χ : L.mlt → ℂ} (hc : Constituent L χ) :
    (χ = (fun g => χ g⁻¹) ∧ (tracePart (L := L) χ (L.inversion ha)) ^ 2 = χ 1) ∨
    (χ ≠ (fun g => χ g⁻¹) ∧ tracePart (L := L) χ (L.inversion ha) = 0) := by
  have : Nonempty Q := ⟨L.e⟩
  have hn : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdual := constituent_dual hc
  obtain ⟨A, _, _, _, η, hirr, rfl, f, hf⟩ := hc
  have he := hu.trace_square ha f hf
  by_cases h : η.character = (fun g => η.character g⁻¹)
  · refine Or.inl ⟨h, mul_left_cancel₀ hn (he.trans ?_)⟩
    rw [← sum_char_lx_mul_inv L f hf]
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (· * η.character (lx L x)⁻¹) (congrFun h (lx L x)).symm
  refine Or.inr ⟨h, sq_eq_zero_iff.mp ?_⟩
  obtain ⟨B, _, _, _, ξ, hirr', hξ, g, hg⟩ := hdual
  have hne : η.character ≠ ξ.character := fun hh => h (hh.trans hξ.symm)
  have hz := congrArg (LinearMap.trace ℂ (A →ₗ[ℂ] B)) (average_linHom_zero f hf g hg hne)
  rw [map_sum, map_zero] at hz
  change (∑ x, (linHom η ξ).character (lx L x)) = 0 at hz
  simp only [char_linHom, ← hξ] at hz
  exact (mul_eq_zero.mp (he.trans hz)).resolve_left hn

end Palomar.Character
