module

public import Palomar.CharacterSubdegree

/-!
# Vanishing tests for translations

A nonzero translation character value must survive both the integral
suborbit multiplier and the inversion multiplier. Thus a subdegree
coprime to the degree forces vanishing in a simple loop. The inversion
trace can further reduce the common divisor. Orthogonality guarantees
a shared nonzero suborbit for each pair of nonlinear constituents.
-/

@[expose] public section

namespace Palomar.Character

open Representation

theorem integral_gcd_pair {z : ℂ} {a b : ℕ}
    (ha : IsIntegral ℤ ((a : ℂ) * z)) (hb : IsIntegral ℤ ((b : ℂ) * z)) :
    IsIntegral ℤ ((a.gcd b : ℂ) * z) := by
  have hg := congrArg (Int.cast (R := ℂ)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hg
  rw [hg, add_mul, mul_comm (a : ℂ), mul_comm (b : ℂ), mul_assoc, mul_assoc]
  exact ((isIntegral_intCast _).mul ha).add ((isIntegral_intCast _).mul hb)

variable {Q V W : Type*} {L : Loop Q} [Fintype Q] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V} [ρ.IsIrreducible]

/-- Pointwise version of the integral multiplier bound. -/
theorem pointwise_bound (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) {x : Q} (hx : x ≠ L.e)
    (hnz : ρ.character (lx L x) ≠ 0) {u : ℕ} (hu : 0 < u)
    (hint : IsIntegral ℤ ((u : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V))) :
    subdegree L x * Module.finrank ℂ V ≤ u ^ 2 * (Nat.card Q - Module.finrank ℂ V) ∧
      (L.Simple → 1 < u) := by
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  have hd₀ := degree_pos L ρ
  have hd' := degree_lt_card f hf hd
  have hn : 0 < Nat.card Q := hd₀.trans hd'
  have hn₀ : (0 : ℝ) < Nat.card Q := Nat.cast_pos.mpr hn
  have halg (a b : Q) : IsIntegral ℚ (P a b) := by
    have h : P a b = ρ.character (lx L b * (lx L a)⁻¹) / Nat.card Q := by
      rw [hc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [h]
    exact ((ρ.isIntegral_character _).tower_top).div (isIntegral_natCast _)
  have hdiag (z : Q) : P z z = (Module.finrank ℂ V : ℂ) / Nat.card Q := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm, ← hc, mul_inv_cancel, char_one]
  have he : ρ.character (lx L x) = (Nat.card Q : ℂ) * P L.e x := by
    simpa using hc L.e x
  rw [he] at hnz hint
  obtain ⟨R, hR, hr, hb⟩ := hp.large_conjugate halg hd₀ hu hdiag (mul_ne_zero_iff.mp hnz).2 hint
  have hr' (z : Q) : R z z = (((Module.finrank ℂ V : ℝ) / Nat.card Q : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, hr]
  have hpos := div_pos (Nat.cast_pos (α := ℝ) |>.mpr hd₀) hn₀
  refine ⟨orbit_norm_arithmetic hd₀ hd' (hR.orbit_bound hpos.le hr' hx) hb, fun hs => ?_⟩
  by_contra! h
  have hu' : u = 1 := by omega
  rw [hu', Nat.cast_one, one_mul] at hb
  have hsize : 1 < (Nat.card Q : ℝ) * (Module.finrank ℂ V / (Nat.card Q : ℝ)) := by
    rw [mul_div_cancel₀ _ hn₀.ne']
    exact_mod_cast hd
  exact (hR.norm_lt hs hpos hsize hr' hx.symm).not_ge hb

/-- Coprime subdegree and degree imply vanishing. -/
theorem vanish_of_coprime (hs : L.Simple)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) {x : Q} (hx : x ≠ L.e)
    (hcop : Nat.Coprime (Module.finrank ℂ V) (subdegree L x)) :
    ρ.character (lx L x) = 0 := by
  have hi : IsIntegral ℤ ((Module.finrank ℂ V : ℂ) *
      (ρ.character (lx L x) / Module.finrank ℂ V)) := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (degree_pos L ρ).ne')]
    exact ρ.isIntegral_character _
  have h := integral_gcd_pair hi (suborbit_integral f hf x)
  rw [hcop.gcd_eq_one] at h
  by_contra hne
  exact (lt_irrefl 1) ((pointwise_bound f hf hd hx hne Nat.zero_lt_one h).2 hs)

/-- At every supported suborbit the common divisor of the degree, the
inversion trace and the subdegree is a valid multiplier. -/
theorem joint_subdegree_bound (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) :
    ∃ t : ℤ, tracePart (L := L) ρ.character (L.inversion ha) = t ∧
      ∀ x, x ≠ L.e → ρ.character (lx L x) ≠ 0 →
        let u := Nat.gcd (Int.gcd (Module.finrank ℂ V) t) (subdegree L x)
        subdegree L x * Module.finrank ℂ V ≤ u ^ 2 * (Nat.card Q - Module.finrank ℂ V) ∧
          (L.Simple → 1 < u) := by
  obtain ⟨t, ht, hi⟩ := inversion_integral ha f hf
  refine ⟨t, ht, fun x hx hne => ?_⟩
  have hp := Int.gcd_pos_of_ne_zero_left t
    (Int.natCast_ne_zero.mpr (degree_pos L ρ).ne')
  exact pointwise_bound f hf hd hx hne (Nat.gcd_pos_of_pos_left _ hp)
    (integral_gcd_pair (integral_gcd_of_integral hi x) (suborbit_integral f hf x))

/-- Distinct permutation constituents have a common nonzero
displacement away from the identity. -/
theorem shared_translation [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ L.mlt W} [σ.IsIrreducible]
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (g : σ.IntertwiningMap (action L)) (hg : Function.Injective g)
    (hne : ρ.character ≠ σ.character) :
    ∃ x, x ≠ L.e ∧ ρ.character (lx L x) ≠ 0 ∧ σ.character (lx L x) ≠ 0 := by
  have : Nonempty Q := ⟨L.e⟩
  have hs := congrArg (LinearMap.trace ℂ (V →ₗ[ℂ] W)) (average_linHom_zero f hf g hg hne)
  rw [map_sum, map_zero] at hs
  change ∑ x, (linHom ρ σ).character (lx L x) = 0 at hs
  simp only [char_linHom] at hs
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  by_contra! hn
  rw [Fintype.sum_eq_single L.e, lx_e, inv_one, char_one, char_one] at hs
  · exact (mul_ne_zero (Nat.cast_ne_zero.mpr (degree_pos L ρ).ne')
      (Nat.cast_ne_zero.mpr (degree_pos L σ).ne')) hs
  intro x hx
  by_cases h : ρ.character (lx L x) = 0
  · have hh : (Nat.card Q : ℂ) * P L.e x = 0 := by
      simpa only [lx_e, inv_one, mul_one, h] using (hc L.e x).symm
    have hz : P L.e x = 0 :=
      (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr
        Nat.card_pos.ne')
    have hi : P x L.e = 0 := by rw [← hp.hermitian.apply, hz, star_zero]
    have he : ρ.character (lx L x)⁻¹ = 0 := by
      simpa only [lx_e, one_mul, hi, mul_zero] using hc x L.e
    rw [he, zero_mul]
  rw [hn x hx h, mul_zero]

end Palomar.Character
