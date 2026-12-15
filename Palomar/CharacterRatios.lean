module

public import Palomar.CharacterProjection
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Integrality constraints from stabilizer averages

Write `d` for the degree and `t` for the trace of a stabilizer-centralizing
operator on a permutation constituent. Whenever its translates have
integral traces, all `t χ(Lₓ) / d` are algebraic integers. If `t` is a
rational integer, orthogonality implies that `d` divides `n t²`.
-/

@[expose] public section

namespace Palomar.Character

open Representation

/-- A rational number known to be an algebraic integer has denominator one. -/
theorem dvd_of_integral_ratio {d a : ℤ} (hd : d ≠ 0)
    (hint : IsIntegral ℤ ((a : ℂ) / d)) : d ∣ a := by
  have h : IsIntegral ℤ ((a : ℚ) / d) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    simpa only [Rat.cast_div, Rat.cast_intCast] using hint
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (b : ℚ) = (a : ℚ) / d at hb
  rw [eq_div_iff (Int.cast_ne_zero.mpr hd)] at hb
  exact ⟨b, Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, mul_comm, hb])⟩

variable {Q V : Type*} (L : Loop Q) [Finite Q]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V}

omit [Finite Q] in
theorem degree_pos (ρ : Representation ℂ L.mlt V) [ρ.IsIrreducible] :
    0 < Module.finrank ℂ V := by
  have : Nontrivial V := by
    by_contra! hs
    have : Subsingleton (Submodule ℂ V) := (Submodule.subsingleton_iff _).mpr hs
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.ext (Subsingleton.elim _ _))
  exact Module.finrank_pos

/-- An element of an ambient finite group centralizing the stabilizer
gives algebraic integers after multiplication by every normalized
translation character value. -/
theorem integral_ratios [ρ.IsIrreducible] (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    {T : Type*} [Group T] [Finite T] (i : L.mlt →* T) (σ : Representation ℂ T V)
    (he : ∀ g, σ (i g) = ρ g) (α : T) (hα : ∀ h : stab L, Commute α (i h.val)) (x : Q) :
    IsIntegral ℤ (σ.character α * (ρ.character (lx L x) / Module.finrank ℂ V)) := by
  have hc (h : stab L) : Commute (σ α) (ρ h.val) := by
    rw [← he]
    exact (hα h).map σ
  have hr := orbital_trace L ha f hf (σ α) hc x
  rw [char_one] at hr
  have hh : σ.character (α * i (lx L x)) =
      σ.character α * (ρ.character (lx L x) / Module.finrank ℂ V) := by
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr (degree_pos L ρ).ne')]
    unfold Representation.character
    rw [map_mul σ, he]
    exact hr
  rw [← hh]
  exact σ.isIntegral_character _

/-- Integrality persists on replacing a multiplier by any integral linear
combination of it and the degree. -/
theorem integral_linear_combination {t u a b : ℤ}
    (ht : ∀ x, IsIntegral ℤ ((t : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)))
    (hd : 0 < Module.finrank ℂ V) (hu : a * t + b * Module.finrank ℂ V = u) (x : Q) :
    IsIntegral ℤ ((u : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)) := by
  rw [← hu, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
    mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  exact ((isIntegral_intCast a).mul (ht x)).add
    ((isIntegral_intCast b).mul (ρ.isIntegral_character _))

/-- Products of two integral multipliers yield a degree divisibility.
In particular the same multiplier can be used twice. -/
theorem degree_dvd_product (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 0 < Module.finrank ℂ V) {t u : ℤ}
    (ht : ∀ x, IsIntegral ℤ ((t : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)))
    (hu : ∀ x, IsIntegral ℤ ((u : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V))) :
    (Module.finrank ℂ V : ℤ) ∣ (Nat.card Q : ℤ) * t * u := by
  let _ := Fintype.ofFinite Q
  have hd' : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply dvd_of_integral_ratio (Int.natCast_ne_zero.mpr hd.ne')
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have horth := sum_char_lx_mul_inv L f hf
  rw [char_one] at horth
  let d := (Module.finrank ℂ V : ℂ)
  have he : (Nat.card Q : ℂ) * t * u / d =
      ∑ x, ((t : ℂ) * (ρ.character (lx L x) / d)) *
        ((u : ℂ) * (ρ.character (lx L x)⁻¹ / d)) := by
    calc
      _ = ((t : ℂ) * u / d ^ 2) * ((Nat.card Q : ℂ) * d) := by
        unfold d
        field_simp
      _ = _ := by
        rw [← horth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
  rw [he]
  apply IsIntegral.sum
  intro x _
  rw [char_lx_inv L f hf x]
  exact (ht x).mul (hu _)

/-- Degree test for an element centralizing the point stabilizer. -/
theorem degree_dvd_card_mul_sq [ρ.IsIrreducible] (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    {T : Type*} [Group T] [Finite T] (i : L.mlt →* T) (σ : Representation ℂ T V)
    (he : ∀ g, σ (i g) = ρ g) (α : T) (hα : ∀ h : stab L, Commute α (i h.val))
    {t : ℤ} (ht : σ.character α = t) :
    (Module.finrank ℂ V : ℤ) ∣ (Nat.card Q : ℤ) * t ^ 2 := by
  have hi := integral_ratios L ha f hf i σ he α hα
  rw [ht] at hi
  rw [sq, ← mul_assoc]
  exact degree_dvd_product L f hf (degree_pos L ρ) hi hi

end Palomar.Character
