module

public import Palomar.CharacterEmbedding

/-!
# Restrictions on permutation constituents of automorphic loops

Let `d > 1` be the degree of a permutation constituent and `t` its extended
trace at an element centralizing the identity stabilizer. Write `u = gcd(d,t)`.
When `t` is a rational integer, some nontrivial suborbit has size at most
`u²(n-d)/d`. If the loop is simple, also `u > 1`.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} {L : Loop Q} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V}

/-- A permutation constituent of degree greater than one is proper. -/
theorem degree_lt_card [Finite Q] [ρ.IsIrreducible]
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) : Module.finrank ℂ V < Nat.card Q := by
  let _ := Fintype.ofFinite Q
  have : Nonempty Q := ⟨L.e⟩
  rw [Nat.card_eq_fintype_card, ← Module.finrank_pi ℂ]
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf)
  intro heq
  obtain ⟨v, hv⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq (f := f.toLinearMap)).mp
      hf (fun _ => 1)
  let s : V →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ x, f w x
      map_add' := fun w z => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum] }
  have hs (g : L.mlt) : s ∘ₗ ρ g = (Representation.trivial ℂ L.mlt ℂ g) ∘ₗ s := by
    apply LinearMap.ext
    intro w
    change (∑ x, f (ρ g w) x) = ∑ x, f w x
    rw [f.isIntertwining]
    exact Fintype.sum_equiv (g.val⁻¹) _ _ (fun _ => rfl)
  let S : ρ.IntertwiningMap (Representation.trivial ℂ L.mlt ℂ) := ⟨s, hs⟩
  rcases IsIrreducible.injective_or_eq_zero S with hinj | hzero
  · have h := LinearMap.finrank_le_finrank_of_injective (f := s) hinj
    rw [Module.finrank_self] at h
    exact hd.not_ge h
  have hz : S v = 0 := by rw [hzero]; rfl
  change ∑ x, f.toLinearMap v x = 0 at hz
  rw [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hz
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hz

/-- The contribution of a single suborbit to the squared row norm. -/
theorem IsProjection.orbit_bound [Fintype Q] {P : Matrix Q Q ℂ} (hP : IsProjection L P)
    {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ x, P x x = (c : ℂ)) {x : Q} (hx : x ≠ L.e) :
    c ^ 2 + (Nat.card (MulAction.orbit (stab L) x) : ℝ) * ‖P L.e x‖ ^ 2 ≤ c := by
  classical
  let S := MulAction.orbit (stab L) x
  have he : L.e ∉ S.toFinset := by
    rw [Set.mem_toFinset]
    rintro ⟨g, hg⟩
    exact hx (g.val.val.injective (hg.trans (Eq.symm (show g.val.val L.e = L.e from g.property))))
  have heq : ∑ z ∈ S.toFinset, ‖P L.e z‖ ^ 2 =
      (Nat.card S : ℝ) * ‖P L.e x‖ ^ 2 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp hz
    have hh := hP.invariant _ g.val.property L.e x
    rw [show g.val.val L.e = L.e from g.property] at hh
    change ‖P L.e (g.val.val x)‖ ^ 2 = _
    rw [hh]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => ‖P L.e z‖ ^ 2)
    (Finset.subset_univ (insert L.e S.toFinset)) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert he, heq, hP.sum_row_sq, norm_diag hc hdiag, hdiag, Complex.ofReal_re] at h
  exact h

theorem orbit_norm_arithmetic {m d n u : ℕ} (hd : 0 < d) (hd' : d < n) {w : ℝ}
    (horbit : ((d : ℝ) / n) ^ 2 + m * w ^ 2 ≤ (d : ℝ) / n)
    (hlarge : (d : ℝ) / n ≤ u * w) : m * d ≤ u ^ 2 * (n - d) := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hd')
  have ha := mul_le_mul_of_nonneg_left horbit (sq_nonneg (u : ℝ))
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_pos hd₀ hn₀).le hlarge 2) (Nat.cast_nonneg (α := ℝ) m)
  have hi : (u : ℝ) ^ 2 * ((d : ℝ) / n) ^ 2 + m * ((d : ℝ) / n) ^ 2 ≤
      (u : ℝ) ^ 2 * (d / n) := by
    apply le_trans _ ha
    rw [mul_add, mul_pow] at *
    nlinarith
  field_simp at hi
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hd'.le]
  nlinarith

variable [Finite Q] [ρ.IsIrreducible]

/-- A positive integral multiplier controls at least one nontrivial suborbit. -/
theorem exists_short_orbit (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) {u : ℕ} (hu : 0 < u)
    (hint : ∀ x, IsIntegral ℤ ((u : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V))) :
    ∃ x, x ≠ L.e ∧ Nat.card (MulAction.orbit (stab L) x) * Module.finrank ℂ V ≤
      u ^ 2 * (Nat.card Q - Module.finrank ℂ V) := by
  let _ := Fintype.ofFinite Q
  have hd' := degree_lt_card f hf hd
  have hd₀ : 0 < Module.finrank ℂ V := Nat.zero_lt_of_lt hd
  obtain ⟨R, x, hx, hp, hdiag, hlarge⟩ := exists_large_translation f hf hd₀ hd' hu hint
  exact ⟨x, hx, orbit_norm_arithmetic hd₀ hd' (hp.orbit_bound (by positivity) hdiag hx) hlarge⟩

/-- A normalized translation character cannot take only algebraic-integer
values on a simple loop in degree greater than one. -/
theorem not_all_integral (hs : L.Simple) (f : ρ.IntertwiningMap (action L))
    (hf : Function.Injective f) (hd : 1 < Module.finrank ℂ V) :
    ¬ ∀ x, IsIntegral ℤ (ρ.character (lx L x) / Module.finrank ℂ V) := by
  intro hint
  let _ := Fintype.ofFinite Q
  have hd' := degree_lt_card f hf hd
  have hd₀ : 0 < Module.finrank ℂ V := Nat.zero_lt_of_lt hd
  have hn : (0 : ℝ) < Nat.card Q := Nat.cast_pos.mpr (hd₀.trans hd')
  have hsize : 1 < (Nat.card Q : ℝ) * (Module.finrank ℂ V / (Nat.card Q : ℝ)) := by
    rw [mul_div_cancel₀ _ hn.ne']
    exact_mod_cast hd
  obtain ⟨R, x, hx, hp, hdiag, hlarge⟩ := exists_large_translation f hf hd₀ hd' (u := 1)
    Nat.zero_lt_one (by simpa only [Nat.cast_one, one_mul])
  rw [Nat.cast_one, one_mul] at hlarge
  exact (hp.norm_lt hs (div_pos (Nat.cast_pos.mpr hd₀) hn) hsize hdiag (Ne.symm hx)).not_ge hlarge

/-- The gcd with the degree is also an integral multiplier. -/
theorem integral_gcd_of_integral {t : ℤ}
    (hi : ∀ x, IsIntegral ℤ ((t : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V)))
    (x : Q) : IsIntegral ℤ ((Int.gcd (Module.finrank ℂ V) t : ℂ) *
      (ρ.character (lx L x) / Module.finrank ℂ V)) := by
  have hg := Int.gcd_eq_gcd_ab (Module.finrank ℂ V) t
  rw [add_comm, mul_comm t, mul_comm (Module.finrank ℂ V : ℤ)] at hg
  simpa only [Int.cast_natCast] using
    integral_linear_combination L hi (degree_pos L ρ) hg.symm x

/-- Constraints for any integral multiplier. -/
theorem constraints_of_integral (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) {t : ℤ}
    (h : ∀ x, IsIntegral ℤ ((t : ℂ) * (ρ.character (lx L x) / Module.finrank ℂ V))) :
    (Module.finrank ℂ V : ℤ) ∣ (Nat.card Q : ℤ) * t ^ 2 ∧
    (∃ x, x ≠ L.e ∧ Nat.card (MulAction.orbit (stab L) x) * Module.finrank ℂ V ≤
      Int.gcd (Module.finrank ℂ V) t ^ 2 * (Nat.card Q - Module.finrank ℂ V)) ∧
    (L.Simple → 1 < Int.gcd (Module.finrank ℂ V) t) := by
  have hi := integral_gcd_of_integral h
  have hdvd : (Module.finrank ℂ V : ℤ) ∣ (Nat.card Q : ℤ) * t ^ 2 := by
    rw [sq, ← mul_assoc]
    exact degree_dvd_product L f hf (degree_pos L ρ) h h
  have hpos := Int.gcd_pos_of_ne_zero_left t
    (Int.natCast_ne_zero.mpr (degree_pos L ρ).ne')
  refine ⟨hdvd, exists_short_orbit f hf hd hpos hi, ?_⟩
  intro hs
  by_contra! h
  have heq : Int.gcd (Module.finrank ℂ V) t = 1 := by omega
  rw [heq, Nat.cast_one] at hi
  exact not_all_integral hs f hf hd (by simpa only [one_mul] using hi)

/-- For an extension to a stabilizer-centralizing element of integral trace,
the gcd of its trace and the degree is a valid multiplier. -/
theorem integral_gcd (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    {T : Type*} [Group T] [Finite T] (i : L.mlt →* T) (σ : Representation ℂ T V)
    (he : ∀ g, σ (i g) = ρ g) (α : T) (hα : ∀ h : stab L, Commute α (i h.val))
    {t : ℤ} (ht : σ.character α = t) (x : Q) :
    IsIntegral ℤ ((Int.gcd (Module.finrank ℂ V) t : ℂ) *
      (ρ.character (lx L x) / Module.finrank ℂ V)) := by
  have hi := integral_ratios L ha f hf i σ he α hα
  rw [ht] at hi
  exact integral_gcd_of_integral hi x

/-- The combined arithmetic test for permutation constituents. -/
theorem stabilizer_constraints (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (hd : 1 < Module.finrank ℂ V)
    {T : Type*} [Group T] [Finite T] (i : L.mlt →* T) (σ : Representation ℂ T V)
    (he : ∀ g, σ (i g) = ρ g) (α : T) (hα : ∀ h : stab L, Commute α (i h.val))
    {t : ℤ} (ht : σ.character α = t) :
    (Module.finrank ℂ V : ℤ) ∣ (Nat.card Q : ℤ) * t ^ 2 ∧
    (∃ x, x ≠ L.e ∧ Nat.card (MulAction.orbit (stab L) x) * Module.finrank ℂ V ≤
      Int.gcd (Module.finrank ℂ V) t ^ 2 * (Nat.card Q - Module.finrank ℂ V)) ∧
    (L.Simple → 1 < Int.gcd (Module.finrank ℂ V) t) := by
  apply constraints_of_integral f hf hd
  rw [← ht]
  exact integral_ratios L ha f hf i σ he α hα

end Palomar.Character
