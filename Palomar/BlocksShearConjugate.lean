module

public import Palomar.BlocksShear

/-!
# Conjugacy of nonidentity transvections

Two elementary changes of coordinates suffice. The first matches the
direction vectors. The second fixes the common direction and changes
the defining functional.
-/

@[expose] public section

open Module

namespace Palomar.Shear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {u v : V} {f g : Dual F V}

/-- Prescribe a value on one nonzero vector and require the value
on another nonzero vector to remain nonzero. -/
theorem functional_pair (F : Type*) [Field F] [Module F V] (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ a : Dual F V, a u = 1 ∧ a v ≠ 0 := by
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one F hu
  obtain ⟨b, hb⟩ := Module.Projective.exists_dual_eq_one F hv
  by_cases ha' : a v = 0
  · by_cases hb' : b u = 0
    · exact ⟨a+b, by simp [ha,hb'], by simp [ha',hb]⟩
    exact ⟨(b u)⁻¹ • b, by simp [hb'], by simp [hb,hb']⟩
  exact ⟨a, ha, ha'⟩

theorem vector_pair (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x : V, f x = 1 ∧ g x ≠ 0 := by
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero hf 1
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_ne_zero hg 1
  by_cases hx' : g x = 0
  · by_cases hy' : f y = 0
    · exact ⟨x+y, by simp [hx,hy'], by simp [hx',hy]⟩
    exact ⟨(f y)⁻¹ • y, by simp [hy'], by simp [hy,hy']⟩
  exact ⟨x, hx, hx'⟩

theorem equiv_vector (F : Type*) [Field F] [Module F V] (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ e : V ≃ₗ[F] V, e u = v := by
  obtain ⟨a, ha, ha'⟩ := functional_pair F hu hv
  have he : IsUnit (1 + a (v-u)) := by rw [map_sub, ha, add_sub_cancel]; exact isUnit_iff_ne_zero.mpr ha'
  exact ⟨LinearEquiv.dilatransvection he, by rw [LinearEquiv.dilatransvection.apply, ha,
    one_smul, add_sub_cancel]⟩

theorem equiv_flag (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfu : f u = 0) (hgv : g v = 0) :
    ∃ e : V ≃ₗ[F] V, e u = v ∧ ∀ z, g (e z) = f z := by
  obtain ⟨e, he⟩ := equiv_vector F hu hv
  let l := f.comp e.symm.toLinearMap
  have he' (z : V) : l (e z) = f z := by simp [l]
  have hl : l ≠ 0 := by
    intro h
    exact hf (LinearMap.ext fun z => (he' z).symm.trans (by rw [h]; rfl))
  have hlv : l v = 0 := by rw [← he, he', hfu]
  obtain ⟨x, hx, hx'⟩ := vector_pair hg hl
  have hd : IsUnit (1 + (l-g) x) := by
    rw [LinearMap.sub_apply, hx, add_sub_cancel]
    exact isUnit_iff_ne_zero.mpr hx'
  refine ⟨e.trans (LinearEquiv.dilatransvection hd), ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, he, LinearEquiv.dilatransvection.apply,
      LinearMap.sub_apply, hlv, hgv, sub_self, zero_smul, add_zero]
  · intro z
    rw [LinearEquiv.trans_apply, LinearEquiv.dilatransvection.apply, map_add, map_smul,
      LinearMap.sub_apply, he', hx, smul_eq_mul, mul_one, add_sub_cancel]

theorem trans_congr (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfu : f u = 0) (hgv : g v = 0) :
    ∃ e : V ≃ₗ[F] V, SpecialLinearGroup.congr_linearEquiv e (trans hfu) = trans hgv := by
  obtain ⟨e, he, he'⟩ := equiv_flag hu hv hf hg hfu hgv
  refine ⟨e, ext fun z => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective z
  change e (trans hfu • (e.symm (e w))) = trans hgv • e w
  rw [LinearEquiv.symm_apply_apply, trans_smul, trans_smul, map_add,
    map_smul e (f w) u, he, he']

end Palomar.Shear
