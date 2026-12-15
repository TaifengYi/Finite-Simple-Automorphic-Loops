module

public import Palomar.CharacterInversion

/-!
# Decomposing fixed point counts

The trace contributions of the permutation constituents add up to the
fixed point count of every permutation of the loop. For a nonidentity
inversion on a simple loop the absolute value of each contribution in
degree greater than one is strictly less than the degree.
-/

@[expose] public section

namespace Palomar.Character

open Representation

universe u
variable {Q : Type u} {L : Loop Q}

/-- A complex irreducible occurring in the permutation representation. -/
def Constituent (L : Loop Q) (χ : L.mlt → ℂ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ L.mlt V), ρ.IsIrreducible ∧ χ = ρ.character ∧
    ∃ f : ρ.IntertwiningMap (action L), Function.Injective f

theorem constituent_of_coeff [Finite Q] [Fintype L.mlt] {χ : L.mlt → ℂ}
    (hc : Irreducible χ) (ha : coeff χ (action L).character = 1) : Constituent L χ := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl⟩ := hc
  rw [coeff_apply, card_inv_mul_sum_char_mul_char_eq_finrank] at ha
  have hn : Nontrivial (ρ.IntertwiningMap (action L)) := by
    by_contra! hs
    rw [Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero] at ha
    exact zero_ne_one ha
  obtain ⟨f, hf⟩ := exists_ne (0 : ρ.IntertwiningMap (action L))
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hirr, rfl, f, (IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

theorem fixed_displacement [Finite Q] [DecidableEq Q] (x y : Q) :
    Nat.card {z : Q // (lx L y * (lx L x)⁻¹).val z = z} =
      if y = x then Nat.card Q else 0 := by
  by_cases h : y = x
  · subst y
    simp
  have : IsEmpty {z : Q // (lx L y * (lx L x)⁻¹).val z = z} := by
    refine ⟨fun z => ?_⟩
    have hn := L.displacement_left (· ≠ ·) (fun g _ _ _ h => g.injective.ne h)
      (Ne.symm h) z.val
    exact hn z.property.symm
  rw [ite_eq_right h]
  exact Nat.card_of_isEmpty

/-- All the fixed point counts, even outside the multiplication group,
are sums of the same constituents' trace contributions. -/
theorem fixed_eq_traceParts [Fintype Q] (L : Loop Q) :
    ∃ s ⊆ irreducibles L.mlt, (∀ χ ∈ s, Constituent L χ) ∧
      (∀ g : L.mlt, (Nat.card {x : Q // g.val x = x} : ℂ) = ∑ χ ∈ s, χ g) ∧
      ∀ a : Equiv.Perm Q, (Nat.card {x : Q // a x = x} : ℂ) =
        ∑ χ ∈ s, tracePart (L := L) χ a := by
  classical
  let _ := Fintype.ofFinite L.mlt
  have : Nonempty Q := ⟨L.e⟩
  let s := (irreducibles L.mlt).filter (fun χ => coeff χ (action L).character = 1)
  have hc (χ : L.mlt → ℂ) (hχ : χ ∈ s) : Constituent L χ :=
    constituent_of_coeff (mem_irreducibles.mp (Finset.mem_filter.mp hχ).1)
      (Finset.mem_filter.mp hχ).2
  have he (g : L.mlt) : (Nat.card {x : Q // g.val x = x} : ℂ) = ∑ χ ∈ s, χ g := by
    change (Nat.card {x : Q // L.mlt.subtype g x = x} : ℂ) = _
    rw [← permRep_character L.mlt.subtype ℂ g, expansion]
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hp : L.mlt ≤ L.mlt.subtype.range := fun g hg => ⟨⟨g, hg⟩, rfl⟩
    rcases permCoeff_zero_or_one L L.mlt.subtype hp (mem_irreducibles.mp hχ) with h | h
    · simp [action, h]
    simp [action, h]
  refine ⟨s, Finset.filter_subset _ _, hc, he, fun a => ?_⟩
  unfold tracePart
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← he, fixed_displacement, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.mul_sum]
  have hs (x : Q) : (Nat.card Q : ℂ)⁻¹ * (if a x = x then (Nat.card Q : ℂ) else 0) =
      if a x = x then 1 else 0 := by
    split
    · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact mul_zero _
  simp only [hs, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V}

/-- Every linear constituent is trivial on a noncommutative simple loop. -/
theorem linear_constituent (hs : L.Simple) (hnc : ¬L.Commutative)
    (f : ρ.IntertwiningMap (action L)) (hd : Module.finrank ℂ V = 1) (hf : Function.Injective f) :
    ρ.character = fun _ => 1 := by
  let r (x y : Q) := ∀ v, f v x = f v y
  have he : Equivalence r :=
    ⟨fun _ _ => rfl, fun h z => (h z).symm, fun ha hb z => (ha z).trans (hb z)⟩
  have hi : L.Invariant r := by
    intro g hg x y h v
    have hh := h (ρ (⟨g, hg⟩ : L.mlt)⁻¹ v)
    rw [f.isIntertwining] at hh
    exact (by simpa only [action, permRep_apply, Subgroup.coe_subtype, Subgroup.coe_inv,
      inv_inv] using hh)
  have hall : ∀ x y, r x y := by
    rcases hs r he hi with eq | all
    · exfalso
      by_cases hz : ∀ v, f v L.e = 0
      · have hr (x : Q) : r x L.e := by
          intro v
          have h := hz (ρ (lx L x)⁻¹ v)
          rw [f.isIntertwining] at h
          simpa only [action, permRep_apply, Subgroup.coe_subtype, Subgroup.coe_inv,
            inv_inv, lx_apply, L.mul_one, hz] using h
        exact hnc fun x y => (eq (hr _)).trans (eq (hr _)).symm
      push Not at hz
      obtain ⟨v, hv⟩ := hz
      let p := (LinearMap.proj L.e).comp f.toLinearMap
      have hp : Function.Surjective p := by
        intro c
        refine ⟨(c / f v L.e) • v, ?_⟩
        change f ((c / f v L.e) • v) L.e = c
        rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]
      have hinj : Function.Injective p :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hd.trans (Module.finrank_self ℂ).symm)).mpr hp
      have hfix (g : L.mlt) (hg : g.val L.e = L.e) (x : Q) : g.val x = x := by
        apply eq
        intro w
        have hw : ρ g⁻¹ w = w := by
          apply hinj
          change f (ρ g⁻¹ w) L.e = f w L.e
          rw [f.isIntertwining]
          simp only [action, permRep_apply, Subgroup.coe_subtype, Subgroup.coe_inv,
            inv_inv, hg]
        have h := congrArg (fun v => f v x) hw
        simpa only [f.isIntertwining, action, permRep_apply, Subgroup.coe_subtype,
          Subgroup.coe_inv, inv_inv] using h
      apply hnc
      intro x y
      have h := hfix ((lx L x)⁻¹ * rx L x)
        (by
          change (L.left x)⁻¹ (L.mul L.e x) = L.e
          rw [Equiv.Perm.inv_eq_iff_eq, L.left_apply, L.one_mul, L.mul_one]) y
      change (L.left x)⁻¹ (L.mul y x) = y at h
      exact (Equiv.Perm.inv_eq_iff_eq.mp h).symm
    exact all
  funext g
  have hg : ρ g = 1 := by
    apply LinearMap.ext
    intro v
    apply hf
    rw [f.isIntertwining]
    funext x
    exact hall _ _ v
  rw [Representation.character, hg, ← map_one ρ]
  change ρ.character 1 = 1
  rw [char_one, hd, Nat.cast_one]

/-- Every nonidentity permutation contributes strictly less than the
degree in modulus on each nonlinear constituent of a simple loop. -/
theorem tracePart_norm_lt [Fintype Q] (hs : L.Simple)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : 1 < Module.finrank ℂ V) {a : Equiv.Perm Q} (ha : a ≠ 1) :
    ‖tracePart (L := L) ρ.character a‖ < (Module.finrank ℂ V : ℝ) := by
  have : Nonempty Q := ⟨L.e⟩
  have hn : (0 : ℝ) < Nat.card Q := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨P, hp, hc⟩ := exists_projection L f hf
  let c := (Module.finrank ℂ V : ℝ) / Nat.card Q
  have hpos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hd)) hn
  have hsize : (Nat.card Q : ℝ) * c = Module.finrank ℂ V := mul_div_cancel₀ _ hn.ne'
  have hdiag (x : Q) : P x x = (c : ℂ) := by
    unfold c
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
      eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_comm, ← hc, mul_inv_cancel, char_one]
  have hlt (x : Q) (h : a x ≠ x) : ‖P x (a x)‖ < c :=
    hp.norm_lt hs hpos (hsize.symm ▸ (by exact_mod_cast hd)) hdiag h.symm
  have he : tracePart (L := L) ρ.character a = ∑ x, P x (a x) := by
    simp only [tracePart, hc, ← Finset.mul_sum]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') _
  rw [he]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  have hsum : (Module.finrank ℂ V : ℝ) = ∑ _ : Q, c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hsize]
  rw [hsum]
  apply Finset.sum_lt_sum
  · intro x _
    by_cases hx : a x = x
    · rw [hx, IsProjection.norm_diag hpos.le hdiag]
    exact (hlt x hx).le
  have hn : ∃ x, a x ≠ x := by
    by_contra! h
    exact ha (Equiv.Perm.ext h)
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, Finset.mem_univ _, hlt x hx⟩

end Palomar.Character
