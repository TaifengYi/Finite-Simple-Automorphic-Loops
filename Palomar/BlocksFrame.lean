module

public import Palomar.BlocksOpposite

/-!
# Rank-two special linear blocks

A frame is a choice of two independent vectors and a retraction onto
their span. Acting on the two coordinates and fixing the complementary
kernel gives a copy of SL₂ in the abstract projective group if there
is at least one extra dimension.
-/

@[expose] public section

open Module MulAction Subgroup
open scoped MatrixGroups

namespace Palomar.Shear

structure Frame (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  i : (Fin 2 → F) →ₗ[F] V
  p : V →ₗ[F] (Fin 2 → F)
  retract (x : Fin 2 → F) : p (i x) = x

namespace Frame

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (B : Frame F V)

local notation "S" => SpecialLinearGroup F V
local notation "D" => Fin 2 → F

theorem i_injective : Function.Injective B.i := Function.LeftInverse.injective B.retract

noncomputable def E : V →ₗ[F] V := B.i.comp B.p

theorem E_apply (z : V) : B.E z = B.i (B.p z) := rfl

@[simp] theorem E_i (x : D) : B.E (B.i x) = B.i x := by rw [E_apply, retract]

@[simp] theorem p_E (z : V) : B.p (B.E z) = B.p z := B.retract _

@[simp] theorem E_E (z : V) : B.E (B.E z) = B.E z := B.E_i _

noncomputable def linear (M : SL(2,F)) : V →ₗ[F] V :=
  LinearMap.id + (B.i.comp ((Matrix.SpecialLinearGroup.toLin' M).toLinearMap - LinearMap.id)).comp B.p

theorem linear_apply (M : SL(2,F)) (z : V) : B.linear M z = z + B.i (M • B.p z - B.p z) :=
  rfl

theorem p_linear (M : SL(2,F)) (z : V) : B.p (B.linear M z) = M • B.p z := by
  rw [linear_apply, map_add, retract, add_sub_cancel]

theorem linear_i (M : SL(2,F)) (x : D) : B.linear M (B.i x) = B.i (M • x) := by
  rw [linear_apply, retract, map_sub, add_sub_cancel]

theorem linear_ker (M : SL(2,F)) {z : V} (hz : B.p z = 0) : B.linear M z = z := by
  rw [linear_apply, hz, smul_zero, sub_zero, map_zero, add_zero]

@[simp] theorem linear_one : B.linear 1 = LinearMap.id := by
  ext z
  rw [linear_apply, one_smul, sub_self, map_zero, add_zero, LinearMap.id_apply]

theorem linear_mul (M N : SL(2,F)) : B.linear (M * N) = (B.linear M).comp (B.linear N) := by
  ext z
  rw [LinearMap.comp_apply, B.linear_apply M, p_linear, B.linear_apply N, linear_apply,
    mul_smul, add_assoc, ← map_add, add_comm (N • B.p z - B.p z), sub_add_sub_cancel]

noncomputable def col (i : Fin 2) : V := B.i (Pi.single i 1)

noncomputable def row (j : Fin 2) : Dual F V := (LinearMap.proj j).comp B.p

theorem row_apply (j : Fin 2) (z : V) : B.row j z = B.p z j := rfl

theorem row_col (i : Fin 2) : B.row i (B.col i) = 1 := by
  rw [row_apply, col, retract, Pi.single_eq_same]

theorem row_col_zero {i j : Fin 2} (hij : i ≠ j) : B.row j (B.col i) = 0 := by
  rw [row_apply, col, retract, Pi.single_eq_of_ne hij.symm]

theorem row_ne_zero (j : Fin 2) : B.row j ≠ 0 := by
  intro he
  have h := B.row_col j
  rw [he, LinearMap.zero_apply] at h
  exact zero_ne_one h

theorem col_ne_zero (i : Fin 2) : B.col i ≠ 0 := by
  intro he
  have h := B.row_col i
  rw [he, map_zero] at h
  exact zero_ne_one h

theorem linear_trans {i j : Fin 2} (hij : i ≠ j) (c : F) :
    B.linear (Matrix.SpecialLinearGroup.transvection hij c) =
      LinearMap.transvection (c • B.row j) (B.col i) := by
  ext z
  rw [linear_apply, Matrix.SpecialLinearGroup.smul_def,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.smul_eq_mulVec, Matrix.add_mulVec,
    Matrix.single_mulVec_eq, Matrix.one_mulVec, add_sub_cancel_left, map_smul]
  rfl

variable [Module.Finite F V]

theorem linear_det (M : SL(2,F)) : LinearMap.det (B.linear M) = 1 := by
  refine Matrix.SL2.transvection_induction (fun M => LinearMap.det (B.linear M) = 1) ?_ ?_ M
  · intro i j hij c
    rw [linear_trans, LinearMap.transvection.det, LinearMap.smul_apply,
      row_col_zero _ hij, smul_zero, add_zero]
  · intro A B' hA hB
    rw [linear_mul, LinearMap.det_comp, hA, hB, one_mul]

noncomputable def lift : SL(2,F) →* S where
  toFun M := ⟨{
    toLinearMap := B.linear M
    invFun := B.linear M⁻¹
    left_inv z := by
      change B.linear M⁻¹ (B.linear M z) = z
      rw [← LinearMap.comp_apply, ← linear_mul, inv_mul_cancel, linear_one, LinearMap.id_apply]
    right_inv z := by
      change B.linear M (B.linear M⁻¹ z) = z
      rw [← LinearMap.comp_apply, ← linear_mul, mul_inv_cancel, linear_one, LinearMap.id_apply] },
    by rw [← Units.val_inj, LinearEquiv.coe_det, Units.val_one]; exact B.linear_det M⟩
  map_one' := Shear.ext fun z => by
    change B.linear 1 z = z
    rw [linear_one, LinearMap.id_apply]
  map_mul' M N := Shear.ext fun z => by
    change B.linear (M*N) z = B.linear M (B.linear N z)
    rw [linear_mul, LinearMap.comp_apply]

theorem lift_smul (M : SL(2,F)) (z : V) : B.lift M • z = B.linear M z := rfl

theorem lift_trans {i j : Fin 2} (hij : i ≠ j) (c : F) :
    B.lift (Matrix.SpecialLinearGroup.transvection hij c) =
      trans (show (c • B.row j) (B.col i) = 0 by rw [LinearMap.smul_apply,
        row_col_zero _ hij, smul_zero]) := by
  apply Shear.ext
  intro z
  rw [lift_smul, linear_trans]
  rfl

noncomputable def embed : SL(2,F) →* PSL F V := proj.comp B.lift

theorem embed_apply (M : SL(2,F)) : B.embed M = proj (B.lift M) := rfl

omit [Module.Finite F V] in
theorem kernel_vector (hn : 3 ≤ finrank F V) : ∃ z : V, z ≠ 0 ∧ B.p z = 0 := by
  obtain ⟨z,hz,h0,h1⟩ := common_kernel hn (B.row 0) (B.row 1)
  refine ⟨z,hz,funext fun j => ?_⟩
  fin_cases j
  · exact h0
  · exact h1

theorem embed_injective (hn : 3 ≤ finrank F V) : Function.Injective B.embed := by
  apply (injective_iff_map_eq_one B.embed).mpr
  intro M he
  have hcen : B.lift M ∈ center S := QuotientGroup.eq_one_iff _ |>.mp he
  obtain ⟨r,_,hr⟩ := SpecialLinearGroup.mem_center_iff.mp hcen
  have hscalar (z : V) : B.linear M z = r • z := LinearMap.congr_fun hr z
  obtain ⟨z,hz,hk⟩ := B.kernel_vector hn
  have h1 : r = 1 := smul_left_injective F hz (by
    change r • z = (1 : F) • z
    rw [← hscalar, linear_ker _ _ hk, one_smul])
  apply Matrix.SpecialLinearGroup.toLin'_equiv.injective
  rw [map_one]
  apply Shear.ext
  intro x
  change M • x = x
  apply B.i_injective
  rw [← linear_i, hscalar, h1, one_smul]

end Frame

end Palomar.Shear
