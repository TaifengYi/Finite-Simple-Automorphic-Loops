module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks on the manuscript's projective matrix examples

These statements record the scope of three clarifications on pages 3, 25
and 50. They do not enter the proof of the main theorem.
-/

@[expose] public section

namespace Palomar.Manuscript

open Matrix Subgroup
open scoped MatrixGroups

/-- On p. 3 the matrices on the two-dimensional block can be taken in SL₂.
Extending an arbitrary invertible matrix by the identity need not even give
a projective special linear transformation. Here we extend diag(2,1) over
the field of eleven elements. No scalar multiple has determinant one. -/
theorem no_special_representative (c : ZMod 11) :
    det (c • diagonal (fun i : Fin 5 => if i = 0 then (2 : ZMod 11) else 1)) ≠ 1 := by
  have h : ∀ z : ZMod 11, z ^ 5 * 2 ≠ 1 := by decide
  rw [det_smul, det_diagonal, Fintype.card_fin]
  simpa [Fin.prod_univ_succ] using h c

/-- The determinant comparison in paragraph 11 (p. 15) is strict precisely
outside the exceptional value noted in the text but grouped with the
subgeometry cases in Table 4. -/
theorem subgeometry_bound {s : ℕ} (hs : 2 ≤ s) :
    Nat.gcd 3 (s ^ 2 - 1) < s ^ 2 - s + 1 ↔ 3 ≤ s := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    decide
  · have hu : Nat.gcd 3 (s ^ 2 - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
    have hl : 3 * s ≤ s ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right s h
    omega

variable {F : Type*} [Field F]

/-- The corrected choice on p. 3 suffices for every inner automorphism
of PSL₂. Its block extension has determinant one and commutes with the
matrix used to take the centralizer. -/
theorem lift_inner_action (g : PSL(2,F)) :
    ∃ A : SL(2,F),
      det (fromBlocks A.val 0 0 (1 : Matrix (Fin 3) (Fin 3) F)) = 1 ∧
      Commute (fromBlocks A.val 0 0 (1 : Matrix (Fin 3) (Fin 3) F))
        (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) F) 0 0 1) ∧
      ∀ X : SL(2,F), (↑(A * X * A⁻¹) : PSL(2,F)) = g * ↑X * g⁻¹ := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (center SL(2,F)) g
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁, A.prop, det_one, one_mul]
  · rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]
    simp
  · intro X
    change QuotientGroup.mk' (center SL(2,F)) (A * X * A⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

/-- Projection modulo the scalar center. -/
noncomputable def proj (F : Type*) [Field F] : SL(3,F) →* PSL(3,F) :=
  QuotientGroup.mk' _

/-- Distinct root parameters give distinct projective classes. -/
theorem projective_transvection_injective {i j : Fin 3} (h : i ≠ j) :
    Function.Injective (fun a : F => proj F (Matrix.SpecialLinearGroup.transvection h a)) := by
  intro a b he
  have hmem : (Matrix.SpecialLinearGroup.transvection h a)⁻¹ *
      Matrix.SpecialLinearGroup.transvection h b ∈ center SL(3,F) := QuotientGroup.eq.mp he
  rw [Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add,
    Matrix.SpecialLinearGroup.transvection_mem_center_iff] at hmem
  exact (neg_add_eq_zero.mp hmem)

variable [Fintype F]

theorem eighth_eq_square (hF : Fintype.card F = 4) (a : F) : a ^ 8 = a ^ 2 := by
  have ha : a ^ 4 = a := hF ▸ FiniteField.pow_card a
  rw [show 8 = 4 * 2 by rfl, pow_mul, ha]

/-- The p. 25 representative calculation holds entrywise on every matrix. -/
theorem representative_independence (hF : Fintype.card F = 4) {ι κ : Type*}
    (A : Matrix ι κ F) :
    A.map (fun a => a ^ 8) = A.map (fun a => a ^ 2) := by
  ext i j
  exact eighth_eq_square hF _

/-- The one-matrix test on p. 25 proves nontriviality. -/
theorem moved_projective_class (hF : Fintype.card F = 4) {i j : Fin 3} (h : i ≠ j) :
    ∃ a : F, proj F (Matrix.SpecialLinearGroup.transvection h (a ^ 2)) ≠
      proj F (Matrix.SpecialLinearGroup.transvection h a) := by
  by_contra! hn
  have all (a : F) : a = 0 ∨ a = 1 := by
    have ha : a ^ 2 = a := projective_transvection_injective h (hn a)
    simpa [sub_eq_zero] using (mul_eq_zero.mp (show a * (a - 1) = 0 by
      rw [mul_sub, mul_one, ← pow_two, ha, sub_self]))
  classical
  let f (a : F) : Bool := decide (a = 0)
  have hf : Function.Injective f := by
    intro a b h
    rcases all a with rfl | rfl <;> rcases all b with rfl | rfl <;> simp_all [f]
  have hu := Fintype.card_le_of_injective f hf
  simp [hF] at hu

/-- The projective quotient for the exceptional degree in Table 3. -/
theorem card_psl_three_of_four (hF : Fintype.card F = 4) :
    Nat.card PSL(3,F) = 20160 := by
  have hs : Nat.card SL(3,F) = 60480 := by
    rw [card_SL_field, hF, Fin.prod_univ_three]
    decide
  have hu : Nat.card Fˣ = 3 := by rw [Nat.card_units, Nat.card_eq_fintype_card, hF]
  have hr : rootsOfUnity 3 F = ⊤ := by
    apply top_unique
    intro z _
    rw [mem_rootsOfUnity, ← hu]
    exact pow_card_eq_one'
  have hc : Nat.card (center SL(3,F)) = 3 := by
    rw [Nat.card_congr
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 3)).toEquiv,
      Fintype.card_fin, hr, Subgroup.card_top, hu]
  have hi := (center SL(3,F)).card_mul_index
  rw [hc, hs, Subgroup.index_eq_card] at hi
  change 3 * Nat.card PSL(3,F) = 60480 at hi
  omega

/-- Entrywise field action on the projective quotient. -/
noncomputable def fieldAction (σ : F ≃+* F) : MulAut PSL(3,F) :=
  let e := Matrix.SpecialLinearGroup.mapEquiv (Fin 3) σ
  QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)

omit [Fintype F] in
/-- Entrywise action on a transvection, including the case of squaring. -/
theorem fieldAction_transvection (σ : F ≃+* F) {i j : Fin 3} (h : i ≠ j) (a : F) :
    fieldAction σ (proj F (Matrix.SpecialLinearGroup.transvection h a)) =
      proj F (Matrix.SpecialLinearGroup.transvection h (σ a)) := by
  have hmap : Matrix.SpecialLinearGroup.mapEquiv (Fin 3) σ
      (Matrix.SpecialLinearGroup.transvection h a) =
      Matrix.SpecialLinearGroup.transvection h (σ a) := by
    apply Subtype.ext
    ext k l
    change σ ((Matrix.SpecialLinearGroup.transvection h a).val k l) = _
    simp [Matrix.SpecialLinearGroup.transvection_coe, single_apply, Matrix.one_apply, apply_ite σ]
  exact congrArg (proj F) hmap

theorem fieldAction_nontrivial (hF : Fintype.card F = 4) (σ : F ≃+* F)
    (hs : ∀ a : F, σ a = a ^ 2) : fieldAction σ ≠ 1 := by
  obtain ⟨a, ha⟩ := moved_projective_class hF (by decide : (0 : Fin 3) ≠ 1)
  intro h
  have ht := fieldAction_transvection σ (by decide : (0 : Fin 3) ≠ 1) a
  rw [hs, h] at ht
  exact ha ht.symm

/-- Fixed subgroup of the field action. -/
noncomputable def fixed (σ : F ≃+* F) : Subgroup PSL(3,F) :=
  (fieldAction σ).toMonoidHom.eqLocus (MonoidHom.id _)

omit [Fintype F] in
private theorem subfield_inj (f : ZMod 2 →+* F) :
    Function.Injective (fun x : SL(3,ZMod 2) => proj F (Matrix.SpecialLinearGroup.map f x)) := by
  have hm : Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 3) f) := by
    intro x y he
    apply Subtype.ext
    ext i j
    exact f.injective (congrArg (fun m : SL(3,F) => m.val i j) he)
  intro x y he
  have hxy : (Matrix.SpecialLinearGroup.map f x)⁻¹ * Matrix.SpecialLinearGroup.map f y ∈
      center SL(3,F) := QuotientGroup.eq.mp he
  rw [← map_inv, ← map_mul] at hxy
  have hc : x⁻¹ * y ∈ center SL(3,ZMod 2) := Subgroup.comap_center_le_center hm hxy
  obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr1 : r = 1 := by
    rw [Fintype.card_fin] at hr
    exact (by decide : ∀ a : ZMod 2, a ^ 3 = 1 → a = 1) r hr
  rw [hr1, map_one] at hr'
  exact (inv_mul_eq_one.mp (Subtype.ext hr'.symm))

/-- Pages 10 and 15. The subfield matrices give at least 168 fixed
projective elements and therefore degree at most 120 in the field case.
The inequality uses no classification or search for small loops. -/
theorem field_order_bound (hF : Fintype.card F = 4) (σ : F ≃+* F) :
    168 ≤ Nat.card (fixed σ) ∧ (fixed σ).index ≤ 120 := by
  have c : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [hF])
  let : CharP F 2 := c ▸ ringChar.charP F
  let f : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hf (a : ZMod 2) : σ (f a) = f a := by
    have h : a = 0 ∨ a = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a
    rcases h with rfl | rfl <;> simp
  have hm (x : SL(3,ZMod 2)) : proj F (Matrix.SpecialLinearGroup.map f x) ∈ fixed σ := by
    have h : Matrix.SpecialLinearGroup.mapEquiv (Fin 3) σ
        (Matrix.SpecialLinearGroup.map f x) = Matrix.SpecialLinearGroup.map f x := by
      apply Subtype.ext
      ext i j
      exact hf _
    exact congrArg (proj F) h
  let k (x : SL(3,ZMod 2)) : fixed σ := ⟨_, hm x⟩
  have hk : Function.Injective k := fun _ _ h => subfield_inj f (congrArg Subtype.val h)
  have he : Nat.card SL(3,ZMod 2) = 168 := by
    rw [card_SL_field, ZMod.card, Fin.prod_univ_three]
    decide
  have lo : 168 ≤ Nat.card (fixed σ) := he ▸ Nat.card_le_card_of_injective k hk
  refine ⟨lo, ?_⟩
  have hc := (fixed σ).card_mul_index
  rw [card_psl_three_of_four hF] at hc
  have hh := Nat.mul_le_mul_right (fixed σ).index lo
  omega

end Palomar.Manuscript
