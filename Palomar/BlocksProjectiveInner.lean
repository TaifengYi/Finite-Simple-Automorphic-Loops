module

public import Palomar.BlocksProjectiveAction
import Mathlib.LinearAlgebra.Center

/-!
# Compatibility with the natural projective action
-/

@[expose] public section

open Module MulAction Projectivization Subgroup

namespace Palomar.Shear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

local notation "S" => SpecialLinearGroup F V
local notation "PS" => PSL F V
local notation "P" => Point F V
local notation "H" => Plane F V
local notation "W" => Vertex F V

theorem center_iff_point {g : S} : g ∈ center S ↔ ∀ i : P, g • i = i := by
  constructor
  · intro h i
    obtain ⟨r, _, hr⟩ := SpecialLinearGroup.mem_center_iff.mp h
    induction i using Projectivization.ind with
    | _ u hu =>
      rw [smul_mk, mk_eq_mk_iff']
      exact ⟨r, (LinearMap.congr_fun hr u).symm⟩
  · intro h
    let l := g.val.toLinearMap
    obtain ⟨r, hr⟩ := l.exists_eq_smul_id_of_forall_notLinearIndependent fun u => by
      by_cases hu : u = 0
      · simp [hu, linearIndependent_fin2]
      obtain ⟨r, hr⟩ := (mk_eq_mk_iff' F _ _ _ _).mp (h (Projectivization.mk F u hu))
      exact fun he => (LinearIndependent.pair_iff' hu).mp he r hr
    have hscalar (v : V) : g • v = r • v := LinearMap.congr_fun hr v
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact ext fun v => by rw [mul_smul, mul_smul, hscalar, hscalar, smul_comm x]

noncomputable def pointPerm : PS →* Equiv.Perm P :=
  QuotientGroup.lift _ (toPermHom S P) (by
    intro x hx
    exact MonoidHom.mem_ker.mpr (Equiv.ext (center_iff_point.mp hx)))

noncomputable scoped instance pointAction :
    MulAction (PSL F V) (Point F V) := MulAction.compHom _ pointPerm

theorem proj_point (g : S) (i : P) : proj g • i = g • i := rfl

scoped instance faithfulPoint : FaithfulSMul (PSL F V) (Point F V) := by
  constructor
  intro x y he
  obtain ⟨g,rfl⟩ := proj_surjective x
  obtain ⟨k,rfl⟩ := proj_surjective y
  apply QuotientGroup.eq.mpr
  apply center_iff_point.mpr
  intro i
  change ∀ i : P, g • i = k • i at he
  rw [mul_smul, ← he, inv_smul_smul]

scoped instance twoPoint : IsMultiplyPretransitive (PSL F V) (Point F V) 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g, hg, hg'⟩ := is_two_pretransitive_iff.mp
    (Projectivization.specialLinearGroup_is_two_pretransitive F V) hab hcd
  exact ⟨proj g, hg, hg'⟩

variable [Finite F] [Nontrivial V]

theorem Root.inner (g : S) (x : Root F V) :
    (MulAut.conj (proj g) • x).point = g • x.point ∧
    (MulAut.conj (proj g) • x).plane = g.val.symm.dualMap • x.plane := by
  let u := x.data.u
  let f := x.data.f
  let l := g.val.symm.dualMap f
  have hgu : g • u ≠ 0 := (smul_ne_zero_iff_ne g).mpr x.data.hu
  have hl : l ≠ 0 := fun h => x.data.hf
    (g.val.symm.dualMap.injective (h.trans (map_zero _).symm))
  have hl' : l (g • u) = 0 := by
    change f (g⁻¹ • g • u) = 0
    rw [inv_smul_smul]
    exact x.data.h
  have he : trans hl' = g * trans x.data.h * g⁻¹ := by
    apply ext
    intro v
    rw [mul_smul, mul_smul, trans_smul, trans_smul, smul_add, smul_inv_smul, smul_comm g]
    rfl
  have hproj : proj (trans hl') = (MulAut.conj (proj g) • x).val := by
    rw [he, map_mul, map_mul, map_inv, x.data.eq, Root.smul_val, MulAut.conj_apply]
  obtain ⟨hp, hq⟩ := Root.point_plane hgu hl hl' hproj
  exact ⟨hp,hq⟩

variable [h3 : Fact (3 ≤ finrank F V)]

theorem inner_point (k : PS) (i : P) :
    k • (Sum.inl i : W) = Sum.inl (k • i) := by
  obtain ⟨g,rfl⟩ := proj_surjective k
  rw [← compatible]
  apply image_eq
  intro x
  change x.point = i ↔ (MulAut.conj (proj g) • x).point = g • i
  rw [(Root.inner g x).1]
  exact (MulAction.injective g).eq_iff.symm

theorem inner_plane (g : S) (i : H) :
    proj g • (Sum.inr i : W) = Sum.inr (g.val.symm.dualMap • i) := by
  rw [← compatible]
  apply image_eq
  intro x
  change x.plane = i ↔ (MulAut.conj (proj g) • x).plane = g.val.symm.dualMap • i
  rw [(Root.inner g x).2]
  exact (MulAction.injective _).eq_iff.symm

scoped instance faithfulVertex : FaithfulSMul (PSL F V) (Vertex F V) := by
  constructor
  intro x y he
  apply FaithfulSMul.eq_of_smul_eq_smul (α := P)
  intro i
  have h := he (Sum.inl i)
  rw [inner_point, inner_point] at h
  exact Sum.inl.inj h

/-- A nonidentity automorphism moves some point, including when the
automorphism can also interchange points and hyperplanes. -/
theorem moves_point {j : MulAut PS} (hj : j ≠ 1) :
    ∃ i : P, j • (Sum.inl i : W) ≠ Sum.inl i := by
  by_contra! h
  apply hj
  ext k
  apply FaithfulSMul.eq_of_smul_eq_smul (α := P)
  intro i
  have he := compatible.transport_point j k (Sum.inl i : W)
  rw [inner_point, h, h, inner_point] at he
  exact Sum.inl.inj he.symm

end Palomar.Shear
