module

public import Palomar.CharacterFrame
public import Palomar.CharacterWitness

/-!
# Common spherical support for every irreducible

For a finite loop, fix any nontrivial irreducible character of its
multiplication group. There is a single nontrivial permutation constituent
occurring in every product of permutation constituents in which the
fixed irreducible occurs. This is a necessary condition on the ordinary
character table and the permutation character alone.
-/

@[expose] public section

namespace Palomar.Character

open Representation

universe u
variable {Q : Type u} {L : Loop Q} [Fintype Q] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A column of the constituent projection, multiplied by the order. -/
noncomputable def column (L : Loop Q) (χ : L.mlt → ℂ) (x y : Q) : ℂ :=
  χ (lx L x * (lx L y)⁻¹)

theorem column_mem [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V}
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (x : Q) :
    ∃ v, f v = column L ρ.character x := by
  classical
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  refine ⟨(Nat.card Q : ℂ) • r (Pi.single x 1), ?_⟩
  funext y
  rw [map_smul, Pi.smul_apply, smul_eq_mul, column, ← tracePart_mlt f hf,
    tracePart_eq f r hr, compressed_trace]
  exact (displacement_trace L (f.comp r) y x).symm

theorem column_sum [DecidableEq Q] {s : Finset (L.mlt → ℂ)}
    (he : ∀ g : L.mlt, (Nat.card {x : Q // g.val x = x} : ℂ) = ∑ χ ∈ s, χ g) (x : Q) :
    ∑ χ ∈ s, column L χ x = (Nat.card Q : ℂ) • (Pi.single x 1 : Q → ℂ) := by
  funext y
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  unfold column
  rw [← he, fixed_displacement]
  by_cases h : x = y
  · simp [h]
  simp [h, Ne.symm h]

/-- A nonconstant linear image of the points detects at least one
nontrivial permutation constituent. -/
theorem exists_detected [DecidableEq Q] (L : Loop Q) (F : (Q → ℂ) →ₗ[ℂ] V)
    {x : Q} (hn : F (Pi.single x 1) ≠ F (Pi.single L.e 1)) :
    ∃ χ, Constituent L χ ∧ χ ≠ (fun _ => 1) ∧
      F (column L χ x) ≠ F (column L χ L.e) := by
  obtain ⟨s, _, hc, he, _⟩ := fixed_eq_traceParts L
  have : Nonempty Q := ⟨L.e⟩
  by_contra! h
  have hh : F (∑ χ ∈ s, column L χ x) = F (∑ χ ∈ s, column L χ L.e) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    by_cases ht : χ = (fun _ => 1)
    · rw [ht]
      rfl
    exact h χ (hc χ hχ) ht
  rw [column_sum he, column_sum he, map_smul, map_smul] at hh
  exact hn (smul_right_injective V (show (Nat.card Q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne') hh)

/-- If an irreducible representation is nontrivial, at least one of the
two translation families is nonconstant on a suitable vector. -/
theorem exists_moving_family {η : Representation ℂ L.mlt V}
    [FiniteDimensional ℂ V] (hη : Irreducible η.character)
    (hn : η.character ≠ fun _ => 1) :
    ∃ (t s : Q → L.mlt) (v : V) (x : Q), (∀ a b, (t a).val b = (s b).val a) ∧
      η (t x) v ≠ η (t L.e) v := by
  by_contra! h
  have hl (x : Q) : η (lx L x) = 1 := by
    apply LinearMap.ext
    intro v
    simpa only [lx_e, map_one] using
      h (lx L) (rx L) v x (fun _ _ => rfl)
  have hr (x : Q) : η (rx L x) = 1 := by
    apply LinearMap.ext
    intro v
    simpa only [rx_e, map_one] using
      h (rx L) (lx L) v x (fun _ _ => rfl)
  have he (g : L.mlt) : η g = 1 := by
    have hp : ∃ hg : g.val ∈ L.mlt, η ⟨g.val, hg⟩ = 1 := by
      apply L.mlt_induction (P := fun p => ∃ h : p ∈ L.mlt, η ⟨p, h⟩ = 1)
        (fun x => ⟨L.left_mem x, hl x⟩) (fun x => ⟨L.right_mem x, hr x⟩)
        ⟨L.mlt.one_mem, map_one η⟩ _ _ g.property
      · rintro p q ⟨hp, he⟩ ⟨hq, hf⟩
        refine ⟨L.mlt.mul_mem hp hq, ?_⟩
        change η ((⟨p, hp⟩ : L.mlt) * ⟨q, hq⟩) = 1
        rw [map_mul, he, hf, one_mul]
      rintro p ⟨hp, he⟩
      refine ⟨L.mlt.inv_mem hp, ?_⟩
      have h := map_mul η (⟨p, hp⟩ : L.mlt) (⟨p, hp⟩ : L.mlt)⁻¹
      rw [mul_inv_cancel, map_one, he, one_mul] at h
      exact h.symm
    exact hp.choose_spec
  have hc (g : L.mlt) : η.character g = (Module.finrank ℂ V : ℂ) := by
    rw [← char_one η]
    exact congrArg (LinearMap.trace ℂ V) ((he g).trans (map_one η).symm)
  let _ := Fintype.ofFinite L.mlt
  have hh := coeff_self hη
  simp only [coeff_apply, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at hh
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ← sq] at hh
  rcases sq_eq_one_iff.mp hh with hz | hz
  · exact hn (funext fun g => (hc g).trans hz)
  have hi := congrArg Complex.re hz
  rw [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hi
  exact (Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ V)).not_gt (by rw [hi]; norm_num)

variable [Fintype L.mlt] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ L.mlt V} {σ : Representation ℂ L.mlt W}

theorem embedding_of_coeff [ρ.IsIrreducible]
    (hc : coeff ρ.character σ.character ≠ 0) :
    ∃ i : ρ.IntertwiningMap σ, Function.Injective i := by
  have hnon : Nontrivial (ρ.IntertwiningMap σ) := by
    by_contra! h
    apply hc
    rw [coeff_apply, card_inv_mul_sum_char_mul_char_eq_finrank,
      Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]
  obtain ⟨i, hi⟩ := exists_ne (0 : ρ.IntertwiningMap σ)
  exact ⟨i, (IsIrreducible.injective_or_eq_zero i).resolve_right hi⟩

theorem coeff_of_intertwiner (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) :
    coeff ρ.character σ.character ≠ 0 := by
  have : Nontrivial (ρ.IntertwiningMap σ) := ⟨⟨f, 0, hf⟩⟩
  rw [coeff_apply, card_inv_mul_sum_char_mul_char_eq_finrank]
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

omit [FiniteDimensional ℂ V] in
/-- A detected constituent occurs in every representation through which
the point function factors, even after a linear injection of its target. -/
theorem coeff_of_detected {χ : L.mlt → ℂ} (hc : Constituent L χ)
    (F : (Q → ℂ) →ₗ[ℂ] V) {x : Q} (hn : F (column L χ x) ≠ F (column L χ L.e))
    (i : V →ₗ[ℂ] W) (hi : Function.Injective i) (T : (action L).IntertwiningMap σ)
    (B : Module.End ℂ W) (hB : i ∘ₗ F = B ∘ₗ T.toLinearMap) :
    coeff χ σ.character ≠ 0 := by
  obtain ⟨U, _, _, _, ξ, _, rfl, f, hf⟩ := hc
  obtain ⟨v, hv⟩ := column_mem f hf x
  obtain ⟨w, hw⟩ := column_mem f hf L.e
  apply coeff_of_intertwiner (T.comp f)
  intro h
  apply hn
  apply hi
  rw [← hv, ← hw]
  change (i ∘ₗ F) (f v) = (i ∘ₗ F) (f w)
  rw [hB]
  change B ((T.comp f) v) = B ((T.comp f) w)
  rw [h]
  rfl

/-- A necessary support condition on products of permutation constituents.
The same nontrivial `χ` works simultaneously for all product lengths. -/
theorem common_spherical_support {τ : L.mlt → ℂ} (hτ : Irreducible τ)
    (hn : τ ≠ fun _ => 1) :
    ∃ χ : L.mlt → ℂ, Constituent L χ ∧ χ ≠ (fun _ => 1) ∧
      ∀ φ, SphericalProduct L φ → coeff τ φ ≠ 0 → coeff χ φ ≠ 0 := by
  classical
  have hτ' := hτ
  obtain ⟨A, _, _, _, η, hirr, rfl⟩ := hτ
  obtain ⟨t, s, v, x, ht, hx⟩ := exists_moving_family (η := η) hτ' hn
  let F := onPoints (fun y => η (t y) v)
  have hF : F (Pi.single x 1) ≠ F (Pi.single L.e 1) := by
    simpa only [F, onPoints_single] using hx
  obtain ⟨χ, hc, hne, hd⟩ := exists_detected L F hF
  refine ⟨χ, hc, hne, fun φ hφ hocc => ?_⟩
  obtain ⟨B, _, _, _, ξ, rfl, T, hT⟩ := hφ.factors t s ht
  obtain ⟨i, hi⟩ := embedding_of_coeff (ρ := η) (σ := ξ) hocc
  obtain ⟨D, hD⟩ := hT (i v)
  refine coeff_of_detected hc F hd i.toLinearMap hi T D ?_
  apply onPoints_ext
  intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, show F (Pi.single y 1) = η (t y) v
    from onPoints_single _ _]
  exact (IntertwiningMap.isIntertwining η ξ i (t y) v).trans (hD y)

end Palomar.Character
