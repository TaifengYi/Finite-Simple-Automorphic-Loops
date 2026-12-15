module

public import Palomar.DiagonalTransport
import Mathlib.Tactic.Group

/-!
# Pairs of points with the inverse property

A commutator of a right translation and a left translation at points with
the inverse property is an inner mapping fixing both points. Inversion
then shows symmetry under exchanging the two translation families.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q)

/-- A point with the inverse property on both sides. -/
structure InversePoint (x : Q) : Prop where
  right : L.right (L.inv x) = (L.right x)⁻¹
  left : L.left (L.inv x) = (L.left x)⁻¹

variable (ha : L.Automorphic) {x y : Q}

theorem inverse_point_of_step_inverted [Finite Q] {c : Q} (hc : L.inv c = c)
    (hi : Function.Injective (L.coreStep ha)) (ht : L.coreStep ha c x = L.inv x)
    (ho : Odd (orderOf (L.coreStep ha x))) : L.InversePoint x := by
  constructor
  · simpa only [power_neg_one, zpow_neg_one] using
      L.right_power_of_step_inverted ha hc hi ht ho (-1)
  · simpa only [power_neg_one, zpow_neg_one] using
      L.left_power_of_step_inverted ha hc hi ht ho (-1)

include ha

theorem inverse_point_inv (hx : L.InversePoint x) : L.InversePoint (L.inv x) :=
  ⟨by rw [L.inv_inv ha, hx.right, _root_.inv_inv],
    by rw [L.inv_inv ha, hx.left, _root_.inv_inv]⟩

theorem inverse_point_inner (hx : L.InversePoint x) {g : Perm Q} (hg : g ∈ L.inn) :
    L.InversePoint (g x) := by
  have h := ha _ (L.inn_le_mlt hg) (L.inn_fix hg)
  have hl (z : Q) : L.left (g z) = g * L.left z * g⁻¹ :=
    (mul_inv_eq_iff_eq_mul.mpr (Equiv.ext (h z))).symm
  have hr (z : Q) : L.right (g z) = g * L.right z * g⁻¹ :=
    (mul_inv_eq_iff_eq_mul.mpr (Equiv.ext fun w => h w z)).symm
  have hi : L.inv (g x) = g (L.inv x) :=
    Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)).symm.eq x
  exact ⟨by rw [hi, hr, hr, hx.right, conj_inv],
    by rw [hi, hl, hl, hx.left, conj_inv]⟩

/-- A one-sided version at an arbitrary test point. -/
theorem inverse_point_conjugate (hx : L.InversePoint x) (z : Q) :
    let M := (L.left z)⁻¹ * L.right x * L.left z
    Commute M (L.right x) ∧ Commute M (L.left x) ∧ Commute M (L.coreStep ha x) := by
  let M := (L.left z)⁻¹ * L.right x * L.left z
  let h := M * (L.right x)⁻¹
  have hh : h ∈ L.inn := by
    refine L.mem_inn.mpr ⟨L.mlt.mul_mem (L.mlt.mul_mem
      (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) (L.right_mem _)) (L.left_mem _))
      (L.mlt.inv_mem (L.right_mem _)), ?_⟩
    have he : (L.right x)⁻¹ L.e = L.inv x := Perm.inv_eq_iff_eq.mpr (L.inv_mul ha x).symm
    have hz : L.right x (L.mul z (L.inv x)) = z := by
      change L.right x (L.right (L.inv x) z) = _
      rw [hx.right, Perm.inv_def, apply_symm_apply]
    unfold h M
    rw [Perm.mul_apply, he, Perm.mul_apply, Perm.mul_apply, left_apply, hz,
      Perm.inv_eq_iff_eq, left_apply, L.mul_one]
  have hf : h x = x := by
    have he : (L.right x)⁻¹ x = L.e := Perm.inv_eq_iff_eq.mpr (L.one_mul x).symm
    unfold h M
    rw [Perm.mul_apply, he, Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one,
      Perm.inv_eq_iff_eq]
    rfl
  obtain ⟨hl,hr⟩ := L.commute_translations (ha _ (L.inn_le_mlt hh) (L.inn_fix hh)) hf
  have hre : M = h * L.right x := (inv_mul_cancel_right _ _).symm
  have ht : Commute M (L.right x) := hre.symm ▸ hr.mul_left (Commute.refl _)
  have hs : Commute M (L.left x) := hre.symm ▸ hl.mul_left (L.commute_left_right ha x).symm
  exact ⟨ht, hs, by rw [L.coreStep_translations ha, hx.right, _root_.inv_inv]; exact hs.mul_right ht⟩

variable (hx : L.InversePoint x) (hy : L.InversePoint y)

include hx hy

/-- The two mixed commutators coincide and fix both translation points. -/
theorem inverse_pair :
    ⁅L.right x, L.left y⁆ ∈ L.inn ∧ ⁅L.right x, L.left y⁆ x = x ∧
      ⁅L.right x, L.left y⁆ y = y ∧ ⁅L.right x, L.left y⁆ = ⁅L.left x, L.right y⁆ := by
  let k := ⁅L.right x, L.left y⁆
  have h₁ : L.left y (L.mul (L.inv y) (L.inv x)) = L.inv x := by
    change L.left y (L.left (L.inv y) (L.inv x)) = _
    rw [hy.left, Perm.inv_def, apply_symm_apply]
  have h₂ (z : Q) : (L.right x)⁻¹ (L.mul z x) = z := Perm.inv_eq_iff_eq.mpr rfl
  have hm : k ∈ L.inn := by
    refine L.mem_inn.mpr ⟨L.mlt.mul_mem (L.mlt.mul_mem
      (L.mlt.mul_mem (L.right_mem _) (L.left_mem _)) (L.mlt.inv_mem (L.right_mem _)))
      (L.mlt.inv_mem (L.left_mem _)), ?_⟩
    unfold k
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
      ← hy.left, ← hx.right, L.left_apply (L.inv y), L.mul_one, L.right_apply (L.inv x), h₁, right_apply, L.inv_mul ha]
  have hfx : k x = x := by
    unfold k
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
      ← hy.left, L.left_apply (L.inv y), h₂, left_apply, L.mul_inv, right_apply, L.one_mul]
  have hfy : k y = y := by
    have he : (L.left y)⁻¹ y = L.e := Perm.inv_eq_iff_eq.mpr (L.mul_one y).symm
    have hf : (L.right x)⁻¹ L.e = L.inv x := Perm.inv_eq_iff_eq.mpr (L.inv_mul ha x).symm
    have he' : L.right x (L.mul y (L.inv x)) = y := by
      change L.right x (L.right (L.inv x) y) = _
      rw [hx.right, Perm.inv_def, apply_symm_apply]
    unfold k
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, he, hf,
      left_apply, he']
  have hJ := (L.commute_inversion ha (L.inn_le_mlt hm) (L.inn_fix hm)).symm
  have he : k = ⁅(L.left x)⁻¹, (L.right y)⁻¹⁆ := by
    have he' := hJ.mul_inv_cancel.symm
    unfold k at he'
    rwa [conjugate_commutatorElement, L.inversion_conj_right ha, L.inversion_conj_left ha,
      hx.left, hy.right] at he'
  have hg := ha _ (L.inn_le_mlt hm) (L.inn_fix hm)
  have h₃ := (L.commute_translations hg hfx).1
  have h₄ := (L.commute_translations hg hfy).2
  refine ⟨hm,hfx,hfy,?_⟩
  change k = _
  calc
    k = (L.left x * L.right y) * k * (L.left x * L.right y)⁻¹ :=
      (h₃.mul_right h₄).symm.mul_inv_cancel.symm
    _ = _ := by rw [he,commutatorElement_def,commutatorElement_def]; group

/-- Each of the four translations commutes with the mixed commutator. -/
theorem inverse_pair_commutes :
    let k := ⁅L.right x, L.left y⁆
    Commute k (L.left x) ∧ Commute k (L.right x) ∧
      Commute k (L.left y) ∧ Commute k (L.right y) := by
  obtain ⟨hm,hfx,hfy,-⟩ := L.inverse_pair ha hx hy
  have h := ha _ (L.inn_le_mlt hm) (L.inn_fix hm)
  obtain ⟨h₁,h₂⟩ := L.commute_translations h hfx
  exact ⟨h₁,h₂,L.commute_translations h hfy⟩

end Palomar.Loop
