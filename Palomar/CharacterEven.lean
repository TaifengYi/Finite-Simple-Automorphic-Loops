module

public import Palomar.CharacterFixed
public import Palomar.InnerAction

/-!
# An obstruction in even order

A simple noncommutative automorphic loop of even order has a nonlinear
permutation constituent of composite degree with strictly positive
inversion trace. The trace, degree and size of a suborbit satisfy joint
arithmetic restrictions.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q : Type*} (L : Loop Q) [Fintype Q]

theorem tracePart_one (a : Equiv.Perm Q) :
    tracePart (L := L) (fun _ => 1) a = 1 := by
  have : Nonempty Q := ⟨L.e⟩
  rw [tracePart, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem positive_tracePart (a : Equiv.Perm Q) (hfix : 1 < Nat.card {x : Q // a x = x}) :
    ∃ χ : L.mlt → ℂ, Constituent L χ ∧ χ ≠ (fun _ => 1) ∧
      0 < (tracePart (L := L) χ a).re := by
  classical
  obtain ⟨s, _, hc, _, he⟩ := fixed_eq_traceParts L
  have h := congrArg Complex.re (he a)
  rw [Complex.natCast_re, Complex.re_sum] at h
  by_contra! hn
  have hle (χ : L.mlt → ℂ) (hχ : χ ∈ s) :
      (tracePart (L := L) χ a).re ≤ if χ = (fun _ => 1) then 1 else 0 := by
    split
    · next ht =>
      rw [ht, tracePart_one, Complex.one_re]
    next ht => exact hn χ (hc χ hχ) ht
  have h' := Finset.sum_le_sum hle
  rw [← h, Finset.sum_ite_eq'] at h'
  have hh : (1 : ℝ) < Nat.card {x : Q // a x = x} := by exact_mod_cast hfix
  split at h' <;> linarith

/-- Even order forces a nonlinear constituent with a positive integral
trace at inversion. This also rules out permutation actions in which
all nonlinear constituents have prime degree. -/
theorem even_obstruction (ha : L.Automorphic) (hs : L.Simple)
    (hnc : ¬ L.Commutative) (heven : Even (Nat.card Q)) :
    ∃ (χ : L.mlt → ℂ) (d t : ℕ) (x : Q),
      Constituent L χ ∧ χ 1 = d ∧ tracePart (L := L) χ (L.inversion ha) = t ∧
      1 < t ∧ t < d ∧ d < Nat.card Q ∧ ¬ d.Prime ∧
      1 < d.gcd t ∧ d ∣ Nat.card Q * t ^ 2 ∧ x ≠ L.e ∧
      Nat.card (MulAction.orbit (stab L) x) * d ≤ (d.gcd t) ^ 2 * (Nat.card Q - d) := by
  classical
  obtain ⟨a, ha', hne⟩ := L.exists_fixed_inversion ha heven
  have hfix : 1 < Nat.card {x : Q // L.inversion ha x = x} := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨a, ha'⟩, ⟨L.e, L.inv_e⟩, fun h => hne (congrArg Subtype.val h)⟩
  obtain ⟨χ, hc, hn, hp⟩ := positive_tracePart L (L.inversion ha) hfix
  obtain ⟨V, _, _, _, ρ, hirr, rfl, f, hf⟩ := hc
  have hd₀ := degree_pos L ρ
  have hd : 1 < Module.finrank ℂ V :=
    lt_of_le_of_ne hd₀ (fun h => hn (linear_constituent hs hnc f h.symm hf))
  obtain ⟨z, hz, hdvd, ⟨x, hx, horb⟩, hg⟩ := inversion_constraints ha f hf hd
  rw [hz, Complex.intCast_re] at hp
  have hz₀ : 0 < z := by exact_mod_cast hp
  let t := z.toNat
  have ht : z = (t : ℤ) := (Int.toNat_of_nonneg hz₀.le).symm
  have ht₀ : 0 < t := by omega
  rw [ht, Int.cast_natCast] at hz
  rw [ht, Int.gcd_natCast_natCast] at horb hg
  rw [ht, ← Nat.cast_pow, ← Nat.cast_mul, Int.natCast_dvd_natCast] at hdvd
  have hlt := tracePart_norm_lt hs f hf hd (L.inversion_ne_one ha hnc)
  rw [hz, Complex.norm_natCast] at hlt
  have ht' := Nat.cast_lt.mp hlt
  have hg' := Nat.le_of_dvd ht₀ (Nat.gcd_dvd_right (Module.finrank ℂ V) t)
  have hprime : ¬(Module.finrank ℂ V).Prime := by
    intro hpr
    have he := (hpr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ t)).resolve_left (hg hs).ne'
    exact (hg'.trans_lt ht').ne he
  refine ⟨ρ.character, Module.finrank ℂ V, t, x, ?_, char_one ρ, hz, (hg hs).trans_le hg',
    ht', degree_lt_card f hf hd, hprime, hg hs, hdvd, hx, horb⟩
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hirr, rfl, f, hf⟩

end Palomar.Character
