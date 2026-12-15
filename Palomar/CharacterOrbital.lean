module

public import Palomar.CharacterClass

/-!
# Orbital averages of translations

For an automorphic loop the average of a left translation over the identity
stabilizer belongs to the permutation commutant. This gives a trace identity
on every constituent, including with an inserted operator commuting with the
stabilizer. The operator need not itself lie in the multiplication group.
-/

@[expose] public section

namespace Palomar.Character

open Representation

variable {Q V : Type*} (L : Loop Q)

noncomputable abbrev stab := MulAction.stabilizer L.mlt L.e
noncomputable abbrev action := permRep L.mlt.subtype ℂ
noncomputable def lx (x : Q) : L.mlt := ⟨L.left x, L.left_mem x⟩
noncomputable def rx (x : Q) : L.mlt := ⟨L.right x, L.right_mem x⟩

@[simp] theorem lx_apply (x y : Q) : (lx L x).val y = L.mul x y := rfl
@[simp] theorem rx_apply (x y : Q) : (rx L x).val y = L.mul y x := rfl
@[simp] theorem lx_e : lx L L.e = 1 := Subtype.ext L.left_e
@[simp] theorem rx_e : rx L L.e = 1 := Subtype.ext L.right_e

theorem conj_lx_apply (ha : L.Automorphic) (h : stab L) (x y : Q) :
    (h.val * lx L x * h.val⁻¹).val y = L.mul (h.val.val x) y := by
  have hfix : h.val.val L.e = L.e := h.property
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, lx_apply,
    ha _ h.val.property hfix x _, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- For each column of the permutation matrices, an element of the
stabilizer reindexes the orbit sum. -/
theorem conj_lx_reindex (ha : L.Automorphic) (g : L.mlt) (y : Q) :
    ∃ k : stab L, ∀ (h : stab L) (x : Q),
      g.val ((h.val * lx L x * h.val⁻¹).val y) =
      ((k * h).val * lx L x * (k * h).val⁻¹).val (g.val y) := by
  let k := (rx L (g.val y))⁻¹ * g * rx L y
  have hk : k ∈ stab L := by
    change k.val L.e = L.e
    simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, rx_apply,
      L.one_mul, Equiv.Perm.inv_eq_iff_eq]
  refine ⟨⟨k, hk⟩, fun h x => ?_⟩
  rw [conj_lx_apply L ha, conj_lx_apply L ha]
  change g.val (L.mul (h.val.val x) y) = (rx L (g.val y)).val (k.val (h.val.val x))
  simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply, rx_apply]

variable [Finite Q]

theorem orbital_commutes (ha : L.Automorphic) [Fintype (stab L)] (x : Q) (g : L.mlt) :
    action L g * (∑ h : stab L, action L (h.val * lx L x * h.val⁻¹)) =
    (∑ h : stab L, action L (h.val * lx L x * h.val⁻¹)) * action L g := by
  classical
  let _ := Fintype.ofFinite Q
  apply LinearMap.toMatrix'.injective
  ext z y
  obtain ⟨k, hk⟩ := conj_lx_reindex L ha g y
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, Finset.mul_sum, Finset.sum_mul,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Fintype.sum_equiv (Equiv.mulLeft k)
  intro h
  simp only [mul_apply_eq_comp, action, permRep_single, Subgroup.coe_subtype,
    hk h x]
  rfl

variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ L.mlt V} [ρ.IsIrreducible]

/-- Each stabilizer average acts by a scalar on any constituent. -/
theorem orbital_scalar (ha : L.Automorphic) (f : ρ.IntertwiningMap (action L))
    (hf : Function.Injective f) [Fintype (stab L)] (x : Q) :
    ∃ c : ℂ, c • (1 : Module.End ℂ V) = ∑ h : stab L, ρ (h.val * lx L x * h.val⁻¹) := by
  let S : Module.End ℂ V := ∑ h : stab L, ρ (h.val * lx L x * h.val⁻¹)
  have hS (g : L.mlt) : S ∘ₗ ρ g = (ρ g) ∘ₗ S := by
    apply LinearMap.ext
    intro v
    apply hf
    have he := DFunLike.congr_fun (orbital_commutes L ha x g).symm (f v)
    simpa only [S, LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.sum_apply,
      map_sum, f.isIntertwining] using he
  let T : ρ.IntertwiningMap ρ := ⟨S, hS⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  exact ⟨c, congrArg (fun t : ρ.IntertwiningMap ρ => t.toLinearMap) hc⟩

/-- A trace identity for every operator in the commutant of the point stabilizer. -/
theorem orbital_trace (ha : L.Automorphic) (f : ρ.IntertwiningMap (action L))
    (hf : Function.Injective f) (B : Module.End ℂ V)
    (hB : ∀ h : stab L, Commute B (ρ h.val)) (x : Q) :
    LinearMap.trace ℂ V (B * ρ (lx L x)) * ρ.character 1 =
      LinearMap.trace ℂ V B * ρ.character (lx L x) := by
  let _ := Fintype.ofFinite (stab L)
  obtain ⟨c, hc⟩ := orbital_scalar L ha f hf x
  have hmul (h : stab L) : LinearMap.trace ℂ V (B * ρ (h.val * lx L x * h.val⁻¹)) =
      LinearMap.trace ℂ V (B * ρ (lx L x)) := by
    rw [map_mul ρ, map_mul ρ, ← mul_assoc, ← mul_assoc, (hB h).eq, mul_assoc, mul_assoc,
      LinearMap.trace_mul_comm, mul_assoc, mul_assoc (ρ (lx L x)), ← map_mul ρ,
      inv_mul_cancel, map_one, mul_one]
  have ht := congrArg (LinearMap.trace ℂ V) (congrArg (B * ·) hc)
  simp only [mul_smul_comm, mul_one, map_smul, smul_eq_mul, Finset.mul_sum, map_sum,
    hmul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have ht' := congrArg (LinearMap.trace ℂ V) hc
  have he : c * ρ.character 1 = Fintype.card (stab L) * ρ.character (lx L x) := by
    rw [map_smul, map_sum, smul_eq_mul] at ht'
    change c * LinearMap.trace ℂ V (ρ 1) =
      Fintype.card (stab L) * ρ.character (lx L x)
    rw [map_one, ht']
    change ∑ h : stab L, ρ.character (h.val * lx L x * h.val⁻¹) = _
    simp only [char_conj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr (Fintype.card_pos (α := stab L)).ne')
  rw [← mul_assoc, ← ht, mul_right_comm, he, mul_right_comm, mul_assoc, mul_comm _ (ρ.character _)]

end Palomar.Character
