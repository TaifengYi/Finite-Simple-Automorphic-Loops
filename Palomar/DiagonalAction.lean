module

public import Palomar.Inversion
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group

/-!
# Coordinates from a transitive normal subgroup

Let `σ : G →* Perm Q` be a faithful transitive action of a normal subgroup of
the multiplication group, normalized by inversion. Write `J` for the resulting
automorphism of `G`. A point represented by `u` has label `u (J u)⁻¹`.
The centralizer identity (2) makes these labels injective.

These formulas also apply before one knows whether the normal subgroup is simple.
-/

@[expose] public section

namespace Palomar.Diagonal

open Equiv Subgroup

/-- Data supplied by a transitive normal subgroup normalized by inversion. -/
structure Action {Q : Type*} (L : Loop Q) (ha : L.Automorphic) (G : Type*) [Group G] where
  simple : L.Simple
  nontrivial : L.inversion ha ≠ 1
  σ : G →* Perm Q
  faithful : Function.Injective σ
  mem : ∀ u, σ u ∈ L.mlt
  transitive : ∀ q, ∃ u, σ u L.e = q
  normal : L.mlt ≤ normalizer σ.range
  stable : L.inversion ha ∈ normalizer σ.range

namespace Action

variable {Q G : Type*} [Group G] {L : Loop Q} {ha : L.Automorphic}
    (A : Action L ha G)

/-- Conjugation, transported from the image to the abstract acting group. -/
noncomputable def induced (g : Perm Q) (hg : g ∈ normalizer A.σ.range) : MulAut G :=
  let e := MonoidHom.ofInjective A.faithful
  (e.trans (A.σ.range.normalizerMonoidHom ⟨g, hg⟩)).trans e.symm

theorem induced_apply (g : Perm Q) (hg : g ∈ normalizer A.σ.range) (u : G) :
    A.σ (A.induced g hg u) = g * A.σ u * g⁻¹ := by
  unfold induced
  dsimp only [MulEquiv.trans_apply]
  rw [MonoidHom.apply_ofInjective_symm]
  rfl

noncomputable def J : MulAut G := A.induced (L.inversion ha) A.stable

theorem J_apply (u : G) :
    A.σ (A.J u) = L.inversion ha * A.σ u * (L.inversion ha)⁻¹ :=
  A.induced_apply _ _ _

theorem J_involutive : Function.Involutive A.J := by
  intro u
  apply A.faithful
  rw [A.J_apply, A.J_apply, ← mul_assoc, ← mul_assoc, L.inversion_mul_self,
    one_mul, mul_assoc, L.inversion_inv, L.inversion_mul_self, mul_one]

theorem J_fix (u : G) : A.σ u L.e = L.e ↔ A.J u = u := by
  rw [← L.commute_inversion_iff ha A.simple A.nontrivial (A.mem u),
    ← A.faithful.eq_iff, A.J_apply, mul_inv_eq_iff_eq_mul]
  exact eq_comm

theorem same_point (u v : G) :
    A.σ u L.e = A.σ v L.e ↔ u * (A.J u)⁻¹ = v * (A.J v)⁻¹ := by
  have h := A.J_fix (v⁻¹ * u)
  rw [map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq, map_mul, map_inv] at h
  rw [h, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, inv_inv, mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- Coordinates of a point in the twisted conjugacy class. -/
noncomputable def label (x : Q) : G :=
  let u := (A.transitive x).choose
  u * (A.J u)⁻¹

theorem label_apply (u : G) : A.label (A.σ u L.e) = u * (A.J u)⁻¹ :=
  (A.same_point _ u).mp (A.transitive _).choose_spec

@[simp] theorem label_e : A.label L.e = 1 := by
  simpa using A.label_apply 1

theorem label_injective : Function.Injective A.label := by
  intro x y
  obtain ⟨u, rfl⟩ := A.transitive x
  obtain ⟨v, rfl⟩ := A.transitive y
  rw [A.label_apply, A.label_apply, A.same_point]
  exact id

theorem label_J (x : Q) : A.J (A.label x) = (A.label x)⁻¹ := by
  obtain ⟨u, rfl⟩ := A.transitive x
  rw [A.label_apply, map_mul, map_inv, A.J_involutive, mul_inv_rev, inv_inv]

theorem label_inv (x : Q) : A.label (L.inv x) = (A.label x)⁻¹ := by
  obtain ⟨u, rfl⟩ := A.transitive x
  have h : L.inv (A.σ u L.e) = A.σ (A.J u) L.e := by simp [A.J_apply]
  rw [h, A.label_apply, A.label_apply, A.J_involutive, mul_inv_rev, inv_inv]

theorem label_translate (u : G) (x : Q) :
    A.label (A.σ u x) = u * A.label x * (A.J u)⁻¹ := by
  obtain ⟨v, rfl⟩ := A.transitive x
  rw [← Perm.mul_apply, ← map_mul, A.label_apply, A.label_apply, map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- The stabilizer of the identity acts by automorphisms commuting with `J`. -/
theorem label_stabilizer (h : Perm Q) (hm : h ∈ L.mlt) (he : h L.e = L.e) :
    ∃ α : MulAut G, Function.Commute α A.J ∧ ∀ x, A.label (h x) = α (A.label x) := by
  let α := A.induced h (A.normal hm)
  have hh : ∀ u, A.σ (α u) = h * A.σ u * h⁻¹ := A.induced_apply _ _
  have hc := L.commute_inversion ha hm he
  have hj : Function.Commute α A.J := by
    intro u
    apply A.faithful
    rw [hh, A.J_apply, A.J_apply, hh]
    calc
      _ = (h * L.inversion ha) * A.σ u * (h * L.inversion ha)⁻¹ := by group
      _ = _ := by rw [hc.eq]; group
  refine ⟨α, hj, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := A.transitive x
  have hq : h (A.σ u L.e) = A.σ (α u) L.e := by
    rw [hh, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr he.symm]
  rw [hq, A.label_apply, A.label_apply, map_mul, map_inv, hj u]

/-- Factor a transporter into an element of the transitive subgroup and an
identity stabilizer. -/
theorem label_action (g : Perm Q) (hg : g ∈ L.mlt) :
    ∃ (u : G) (α : MulAut G), Function.Commute α A.J ∧
      ∀ x, A.label (g x) = u * α (A.label x) * (A.J u)⁻¹ := by
  obtain ⟨u, hu⟩ := A.transitive (g L.e)
  let h := (A.σ u)⁻¹ * g
  have hm : h ∈ L.mlt := L.mlt.mul_mem (L.mlt.inv_mem (A.mem u)) hg
  have he : h L.e = L.e := Perm.inv_eq_iff_eq.mpr hu.symm
  obtain ⟨α, hj, hα⟩ := A.label_stabilizer h hm he
  refine ⟨u, α, hj, fun x => ?_⟩
  rw [← hα, ← A.label_translate, ← Perm.mul_apply, show A.σ u * h = g by unfold h; group]

/-- A subgroup normal in the transitive group cannot be pointwise fixed
by `J` unless it is trivial. -/
theorem eq_one_of_fixed_conjugates {u : G}
    (h : ∀ v : G, A.J (v⁻¹ * u * v) = v⁻¹ * u * v) : u = 1 := by
  apply A.faithful
  rw [map_one]
  ext x
  obtain ⟨v, rfl⟩ := A.transitive x
  have hf := (A.J_fix _).mpr (h v)
  rwa [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq] at hf

end Action
end Palomar.Diagonal
