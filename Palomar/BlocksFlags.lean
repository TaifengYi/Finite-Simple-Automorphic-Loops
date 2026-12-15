module

public import Palomar.BlocksShearProduct
public import Palomar.BlocksIncidence

/-!
# Projective flags and nonidentity transvections
-/

@[expose] public section

open Module MulAction Subgroup Projectivization
open scoped LinearAlgebra.Projectivization

namespace Palomar.Shear

abbrev Point (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := ℙ F V
abbrev Plane (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := ℙ F (Dual F V)

def Root (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  {x : PSL F V // IsProjectiveTransvection x ∧ x ≠ 1}

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {u v : V} {f g : Dual F V}

def Incident (a : Point F V) (b : Plane F V) : Prop := b.rep a.rep = 0

theorem incident_mk (hu : u ≠ 0) (hf : f ≠ 0) :
    Incident (Projectivization.mk F u hu) (Projectivization.mk F f hf) ↔ f u = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep F u hu
  obtain ⟨d, hd⟩ := exists_smul_eq_mk_rep F f hf
  unfold Incident
  rw [← hc, ← hd, Units.smul_def, LinearMap.smul_apply, Units.smul_def c,
    map_smul, smul_eq_mul, smul_eq_mul]
  simp [c.ne_zero, d.ne_zero]

theorem common_kernel (hn : 3 ≤ finrank F V) (f g : Dual F V) :
    ∃ u : V, u ≠ 0 ∧ f u = 0 ∧ g u = 0 := by
  by_contra! h
  have hi : Function.Injective (f.prod g) := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro v hv
    have he : (f v, g v) = (0,0) := hv
    exact (show v = 0 by
      by_contra hne
      exact h v hne (congrArg Prod.fst he) (congrArg Prod.snd he))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod, finrank_self] at hle
  omega

theorem common_plane [Module.Finite F V] (hn : 3 ≤ finrank F V) (u v : V) :
    ∃ f : Dual F V, f ≠ 0 ∧ f u = 0 ∧ f v = 0 :=
  common_kernel (by rw [Subspace.dual_finrank_eq]; exact hn)
    (Dual.eval F V u) (Dual.eval F V v)

namespace Root

structure Data (x : Root F V) where
  u : V
  f : Dual F V
  hu : u ≠ 0
  hf : f ≠ 0
  h : f u = 0
  eq : proj (trans h) = x.val

noncomputable def data (x : Root F V) : Data x := Classical.choice (by
  obtain ⟨y, he, u, f, h, rfl⟩ := x.property.1
  have hne : ¬ (u = 0 ∨ f = 0) := fun hn => x.property.2
    (by rw [← he, (trans_eq_one h).mpr hn, map_one])
  exact ⟨⟨u, f, (not_or.mp hne).1, (not_or.mp hne).2, h, he⟩⟩)

noncomputable def point (x : Root F V) : Point F V :=
  Projectivization.mk F x.data.u x.data.hu

noncomputable def plane (x : Root F V) : Plane F V :=
  Projectivization.mk F x.data.f x.data.hf

theorem incident (x : Root F V) : Incident x.point x.plane :=
  (incident_mk _ _).mpr x.data.h

variable [Finite F] [Module.Finite F V] [Nontrivial V]

noncomputable def mk (hu : u ≠ 0) (hf : f ≠ 0) (h : f u = 0) : Root F V :=
  ⟨proj (trans h), ⟨_, rfl, u, f, h, rfl⟩, proj_trans_ne hu hf h⟩

theorem point_plane {x : Root F V} (hu : u ≠ 0) (hf : f ≠ 0) (h : f u = 0)
    (he : proj (trans h) = x.val) :
    x.point = Projectivization.mk F u hu ∧ x.plane = Projectivization.mk F f hf := by
  have he' := proj_inj_p (trans_pow_char x.data.h) (trans_pow_char h) (x.data.eq.trans he.symm)
  have hall (v : V) : x.data.f v • x.data.u = f v • u := by
    apply add_left_cancel (a := v)
    rw [← trans_smul x.data.h, ← trans_smul h, he']
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero x.data.hf 1
  have he'' : f v • u = x.data.u := (hall v).symm.trans (by rw [hv, one_smul])
  refine ⟨(mk_eq_mk_iff' F _ _ _ _).mpr ⟨_,he''⟩, ?_⟩
  symm
  apply (mk_eq_mk_iff' F _ _ _ _).mpr
  refine ⟨f v, LinearMap.ext fun w => ?_⟩
  apply smul_left_injective F hu
  change ((f v • x.data.f) w) • u = f w • u
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_smul, he'', hall]

theorem realizes {a : Point F V} {b : Plane F V} (h : Incident a b) :
    ∃ x : Root F V, x.point = a ∧ x.plane = b := by
  let x := mk a.rep_ne_zero b.rep_ne_zero h
  have he := point_plane (x := x) a.rep_ne_zero b.rep_ne_zero h rfl
  exact ⟨x, he.1.trans (mk_rep _), he.2.trans (mk_rep _)⟩

theorem point_surj (hn : 3 ≤ finrank F V) : Function.Surjective (point (F := F) (V := V)) := by
  intro a
  obtain ⟨f, hf, h, _⟩ := common_plane hn a.rep a.rep
  let x := mk a.rep_ne_zero hf h
  exact ⟨x, (point_plane (x := x) a.rep_ne_zero hf h rfl).1.trans (mk_rep _)⟩

theorem plane_surj (hn : 3 ≤ finrank F V) : Function.Surjective (plane (F := F) (V := V)) := by
  intro b
  obtain ⟨u, hu, h, _⟩ := common_kernel hn b.rep b.rep
  let x := mk hu b.rep_ne_zero h
  exact ⟨x, (point_plane (x := x) hu b.rep_ne_zero h rfl).2.trans (mk_rep _)⟩

theorem geometry (hn : 3 ≤ finrank F V) :
    Incidence.Geometry (point (F := F) (V := V)) plane where
  row x := by
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero x.data.hf 1
    obtain ⟨g, hg, hu, hv'⟩ := common_plane hn x.data.u v
    let y := mk x.data.hu hg hu
    obtain ⟨hp,hq⟩ := point_plane (x := y) x.data.hu hg hu rfl
    refine ⟨y, hp, fun he => ?_⟩
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp (he.symm.trans hq)
    exact one_ne_zero (hv.symm.trans (by rw [← hc, LinearMap.smul_apply, hv', smul_zero]))
  col x := by
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one F x.data.hu
    obtain ⟨v, hv, hf, hg'⟩ := common_kernel hn x.data.f g
    let y := mk hv x.data.hf hf
    obtain ⟨hp,hq⟩ := point_plane (x := y) hv x.data.hf hf rfl
    refine ⟨y, hq, fun he => ?_⟩
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp (he.symm.trans hp)
    exact one_ne_zero (hg.symm.trans (by rw [← hc, map_smul, hg', smul_zero]))
  link x y := by
    obtain ⟨f, hf, hx, hy⟩ := common_plane hn x.data.u y.data.u
    let a := mk x.data.hu hf hx
    let b := mk y.data.hu hf hy
    obtain ⟨ha,ha'⟩ := point_plane (x := a) x.data.hu hf hx rfl
    obtain ⟨hb,hb'⟩ := point_plane (x := b) y.data.hu hf hy rfl
    exact ⟨a, b, ha, hb, ha'.trans hb'.symm⟩

theorem adjacent (x y : Root F V) :
    (Commute x.val y.val ∧ IsProjectiveTransvection (x.val * y.val)) ↔
    (x.point = y.point ∨ x.plane = y.plane) := by
  have he := projective_product x.data.hu y.data.hu x.data.hf y.data.hf x.data.h y.data.h
  rw [x.data.eq, y.data.eq] at he
  exact he

end Root

end Palomar.Shear
