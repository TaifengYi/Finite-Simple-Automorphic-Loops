module

public import Palomar.CharacterRatios
public import Palomar.CharacterNorm

/-!
# Galois conjugates of invariant projections

A nonzero algebraic integer has some conjugate of absolute value at
least one. Applying that embedding simultaneously to all coefficients
of an invariant projection preserves idempotence and invariance, and
hence gives another Hermitian projection.
-/

@[expose] public section

namespace Palomar.Character

/-- One embedding makes a nonzero algebraic integer at least one in modulus. -/
theorem large_embedding {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ) {z : K}
    (hne : z ≠ 0) (hint : IsIntegral ℤ z) : ∃ φ : K →+* ℂ, 1 ≤ ‖φ z‖ := by
  by_contra! h
  obtain ⟨m, hm, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hne hint
    (fun φ => (h φ).le)
  have hpow : (ι z) ^ m = 1 := by rw [← map_pow, he, map_one]
  exact (h ι).ne (Complex.norm_eq_one_of_pow_eq_one hpow hm.ne')

variable {Q : Type*} {L : Loop Q} [Fintype Q] {P : Matrix Q Q ℂ}

/-- For any nonzero entry whose specified multiple is integral, an
embedding makes the corresponding multiple at least one in modulus. -/
theorem IsProjection.large_conjugate (hP : IsProjection L P)
    (halg : ∀ x y, IsIntegral ℚ (P x y)) {d u : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hdiag : ∀ x, P x x = (d : ℂ) / Nat.card Q)
    {x y : Q} (hxy : P x y ≠ 0)
    (hint : IsIntegral ℤ ((u : ℂ) * ((Nat.card Q : ℂ) * P x y / d))) :
    ∃ R : Matrix Q Q ℂ, IsProjection L R ∧
      (∀ z, R z z = (d : ℂ) / Nat.card Q) ∧
      (d : ℝ) / Nat.card Q ≤ (u : ℝ) * ‖R x y‖ := by
  have : Nonempty Q := ⟨x⟩
  have hn : 0 < Nat.card Q := Nat.card_pos
  let s := Set.range (fun xy : Q × Q => P xy.1 xy.2)
  have : Finite s := (Set.finite_range _).to_subtype
  let K := IntermediateField.adjoin ℚ s
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact halg a b)
  have : NumberField K := NumberField.mk
  let T : Matrix Q Q K := Matrix.of fun a b =>
    ⟨P a b, IntermediateField.subset_adjoin ℚ s ⟨(a, b), rfl⟩⟩
  let ι : K →+* ℂ := K.val.toRingHom
  have hT (a b : Q) : ι (T a b) = P a b := rfl
  have ht : T * T = T := by
    apply Matrix.ext
    intro a b
    apply ι.injective
    rw [Matrix.mul_apply, map_sum]
    simp only [map_mul, hT, ← Matrix.mul_apply, hP.idempotent]
  have ht' (g : Equiv.Perm Q) (hg : g ∈ L.mlt) (a b : Q) : T (g a) (g b) = T a b :=
    ι.injective (hP.invariant g hg a b)
  have htd (a : Q) : T a a = (d : K) / Nat.card Q := by
    apply ι.injective
    rw [hT, hdiag, map_div₀, map_natCast, map_natCast]
  let z : K := (u : K) * ((Nat.card Q : K) * T x y / d)
  have hz : ι z = (u : ℂ) * ((Nat.card Q : ℂ) * P x y / d) := by
    simp only [z, map_mul, map_natCast, map_div₀, hT]
  have hnz : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hu.ne')
      (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hxy)
        (Nat.cast_ne_zero.mpr hd.ne'))) hz.symm
  have hiz : IsIntegral ℤ z := by
    rw [← isIntegral_algebraMap_iff (B := ℂ)]
    change IsIntegral ℤ (ι z)
    rw [hz]
    exact hint
  obtain ⟨φ, hφ⟩ := large_embedding ι hnz hiz
  refine ⟨T.map φ, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Matrix.map_mul, ht]
  · intro g hg a b
    rw [Matrix.map_apply, ht' g hg, Matrix.map_apply]
  · intro a
    rw [Matrix.map_apply, htd, map_div₀, map_natCast, map_natCast]
  simp only [z, map_mul, map_natCast, map_div₀, norm_mul, norm_div, Complex.norm_natCast] at hφ
  rw [Matrix.map_apply, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hd), one_mul] at hφ
  exact hφ.trans_eq (by ring)

open Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V}

/-- An integral multiplier gives a large off-diagonal coefficient on a
conjugate projection, provided the original constituent is proper. -/
theorem exists_large_translation (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 0 < Module.finrank ℂ V) (hd' : Module.finrank ℂ V < Nat.card Q)
    {u : ℕ} (hu : 0 < u)
    (hint : ∀ x, IsIntegral ℤ ((u : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V))) :
    ∃ (R : Matrix Q Q ℂ) (x : Q), x ≠ L.e ∧ IsProjection L R ∧
      (∀ z, R z z = (((Module.finrank ℂ V : ℝ) / Nat.card Q : ℝ) : ℂ)) ∧
      (Module.finrank ℂ V : ℝ) / Nat.card Q ≤ (u : ℝ) * ‖R L.e x‖ := by
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  have hn : 0 < Nat.card Q := hd.trans hd'
  have halg (x y : Q) : IsIntegral ℚ (P x y) := by
    have h : P x y = ρ.character (lx L y * (lx L x)⁻¹) / Nat.card Q := by
      rw [hc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [h]
    exact ((ρ.isIntegral_character _).tower_top).div (isIntegral_natCast _)
  have hdiag (z : Q) : P z z = (Module.finrank ℂ V : ℂ) / Nat.card Q := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm, ← hc, mul_inv_cancel, char_one]
  have hdg (z : Q) : P z z = (((Module.finrank ℂ V : ℝ) / Nat.card Q : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, hdiag]
  have hpos : 0 < (Module.finrank ℂ V : ℝ) / Nat.card Q :=
    div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn)
  have hlt : (Module.finrank ℂ V : ℝ) / Nat.card Q < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hd')
  obtain ⟨x, hx, hpx⟩ := hp.exists_nonzero hpos hlt hdg L.e
  have he : ρ.character (lx L x) = (Nat.card Q : ℂ) * P L.e x := by
    simpa using hc L.e x
  obtain ⟨R, hR, hr, hb⟩ := hp.large_conjugate halg hd hu hdiag hpx (he ▸ hint x)
  exact ⟨R, x, hx, hR, fun z => by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, hr], hb⟩

end Palomar.Character
