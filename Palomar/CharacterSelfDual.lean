module

public import Palomar.CharacterIndicator

/-!
# Inversion and duality

Inversion reverses the ordered-pair orbit associated to a character
coefficient. On the permutation module it exchanges the projections to
dual constituents. A non-self-dual constituent contributes zero trace,
and on a self-dual constituent inversion has trace congruent to the
degree modulo two.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V W : Type*} {L : Loop Q} [Fintype Q] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ L.mlt V}

/-- Inversion transposes the ordered-pair coefficient of every constituent. -/
theorem inversion_column (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f) (x y : Q) :
    column L ρ.character (L.inv y) (L.inv x) = column L ρ.character x y := by
  let a := (L.left y)⁻¹ x
  have he : L.left y a = x := (L.left y).apply_symm_apply x
  have h₁ := displacement_invariant f hf (L.left_mem y) L.e a
  have h₂ := displacement_invariant f hf (L.inversion_conj_mem ha (L.left_mem y))
    (L.inv a) L.e
  have hl : (L.inversion ha * L.left y * (L.inversion ha)⁻¹) (L.inv a) = L.inv x := by
    rw [Equiv.Perm.mul_apply, L.inversion_inv, L.inversion_apply, L.inv_inv ha,
      Equiv.Perm.mul_apply, he, L.inversion_apply]
  have hr : (L.inversion ha * L.left y * (L.inversion ha)⁻¹) L.e = L.inv y := by
    simp
  have hy : L.left y L.e = y := L.mul_one y
  rw [he, hy, lx_e, inv_one, mul_one] at h₁
  rw [hl, hr, lx_e, one_mul, char_lx_inv L f hf (L.inv a)] at h₂
  change ρ.character (lx L (L.inv y) * (lx L (L.inv x))⁻¹) =
    ρ.character (lx L (L.inv (L.inv a))) at h₂
  rw [L.inv_inv ha] at h₂
  exact h₂.trans h₁.symm

theorem column_entry [DecidableEq Q] (f : ρ.IntertwiningMap (action L))
    (r : (action L).IntertwiningMap ρ) (hr : ∀ v, r (f v) = v) (x y : Q) :
    (Nat.card Q : ℂ) * f (r (Pi.single x 1)) y = column L ρ.character x y := by
  have hf : Function.Injective f := Function.LeftInverse.injective hr
  rw [column, ← tracePart_mlt f hf, tracePart_eq f r hr, compressed_trace]
  exact (displacement_trace L (f.comp r) y x).symm

theorem inversion_projection (ha : L.Automorphic) (f : ρ.IntertwiningMap (action L))
    (r : (action L).IntertwiningMap ρ) (hr : ∀ v, r (f v) = v)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ L.mlt W} (g : σ.IntertwiningMap (action L))
    (s : (action L).IntertwiningMap σ) (hs : ∀ w, s (g w) = w)
    (hd : σ.character = fun p => ρ.character p⁻¹) :
    (f.comp r).toLinearMap * whole Q (L.inversion ha) =
      whole Q (L.inversion ha) * (g.comp s).toLinearMap := by
  classical
  have : Nonempty Q := ⟨L.e⟩
  have hf : Function.Injective f := Function.LeftInverse.injective hr
  apply onPoints_ext
  intro x
  funext y
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change f (r (whole Q (L.inversion ha) (Pi.single x 1))) y =
    whole Q (L.inversion ha) (g (s (Pi.single x 1))) y
  simp only [whole, permRep_single, permRep_apply, MonoidHom.id_apply, L.inversion_inv,
    L.inversion_apply]
  apply mul_left_cancel₀ (show (Nat.card Q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [column_entry f r hr, column_entry g s hs, hd]
  have he := inversion_column ha f hf (L.inv y) x
  rw [L.inv_inv ha] at he
  simpa only [column, mul_inv_rev, inv_inv] using he

/-- On a self-dual summand the compressed inversion squares to the identity. -/
theorem compressed_inversion_sq (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (r : (action L).IntertwiningMap ρ)
    (hr : ∀ v, r (f v) = v) (hd : ρ.character = fun p => ρ.character p⁻¹) :
    compressed f r (L.inversion ha) ^ 2 = 1 := by
  have hf : Function.Injective f := Function.LeftInverse.injective hr
  have he (v : V) :
      f (compressed f r (L.inversion ha) v) = whole Q (L.inversion ha) (f v) := by
    have h := DFunLike.congr_fun (inversion_projection ha f r hr f r hr hd) (f v)
    change f (compressed f r (L.inversion ha) v) =
      whole Q (L.inversion ha) (f (r (f v))) at h
    rwa [hr] at h
  rw [sq]
  apply LinearMap.ext
  intro v
  apply hf
  rw [mul_apply_eq_comp, he, he, ← mul_apply_eq_comp, ← map_mul, L.inversion_mul_self, map_one]
  rfl

theorem trace_involution_parity {A : Module.End ℂ V} (ha : A ^ 2 = 1) :
    ∃ m : ℕ, LinearMap.trace ℂ V A = (Module.finrank ℂ V : ℂ) - 2 * m := by
  let E : Module.End ℂ V := (2⁻¹ : ℂ) • (1 - A)
  have he : IsIdempotentElem E := by
    have hh : (1 - A) * (1 - A) = (1 - A) + (1 - A) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, ← sq, ha, sub_eq_add_neg _ (A - 1), neg_sub]
    show E * E = E
    unfold E
    rw [smul_mul_assoc, mul_smul_comm, hh, smul_add, ← add_smul,
      show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
  refine ⟨Module.finrank ℂ (LinearMap.range E), ?_⟩
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem E).mpr he).trace
  rw [← ht]
  unfold E
  rw [map_smul, map_sub, LinearMap.trace_one, smul_eq_mul]
  ring

theorem selfDual_trace (ha : L.Automorphic)
    (f : ρ.IntertwiningMap (action L)) (hf : Function.Injective f)
    (hd : ρ.character = fun p => ρ.character p⁻¹) :
    ∃ m : ℕ, tracePart (L := L) ρ.character (L.inversion ha) =
      (Module.finrank ℂ V : ℂ) - 2 * m := by
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  rw [tracePart_eq f r hr]
  exact trace_involution_parity (compressed_inversion_sq ha f r hr hd)

/-- No trace contribution from an exchanged pair. -/
theorem trace_eq_zero_of_not_selfDual (ha : L.Automorphic)
    {χ : L.mlt → ℂ} (hc : Constituent L χ) (hd : χ ≠ fun p => χ p⁻¹) :
    tracePart (L := L) χ (L.inversion ha) = 0 := by
  let _ := Fintype.ofFinite L.mlt
  have hh := constituent_dual hc
  obtain ⟨A, _, _, _, η, hη, rfl, f, hf⟩ := hc
  obtain ⟨B, _, _, _, ξ, hξ, he, g, hg⟩ := hh
  obtain ⟨r, hr⟩ := intertwiner_retraction f hf
  obtain ⟨s, hs⟩ := intertwiner_retraction g hg
  have hz : s.comp f = 0 := by
    apply (IsIrreducible.bijective_or_eq_zero (s.comp f)).resolve_left
    intro hi
    exact hd ((char_iso ((s.comp f).ofBijective hi)).trans he.symm)
  have hzero : compressed f r (L.inversion ha) = 0 := by
    apply LinearMap.ext
    intro v
    apply hf
    have h := DFunLike.congr_fun (inversion_projection ha f r hr g s hs he.symm) (f v)
    change f (compressed f r (L.inversion ha) v) =
      whole Q (L.inversion ha) (g ((s.comp f) v)) at h
    rw [hz] at h
    change f (compressed f r (L.inversion ha) v) = whole Q (L.inversion ha) (g 0) at h
    rw [map_zero, map_zero] at h
    rw [LinearMap.zero_apply, map_zero, h]
  rw [tracePart_eq f r hr, hzero, map_zero]

end Palomar.Character
