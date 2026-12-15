module

public import Palomar.CharacterProjection

/-!
# Bounds on the coefficients of invariant projections

Commutativity of the permutation commutant makes every idempotent in
it Hermitian. Equality in the resulting entry bound forces two rows to
have identical absolute values. In a simple loop, this can only happen
off the diagonal in degree at most one.
-/

@[expose] public section

namespace Palomar.Character.IsProjection

open scoped ComplexOrder Matrix
open Matrix

variable {Q : Type*} {L : Loop Q} [Fintype Q] {P : Matrix Q Q ℂ}

/-- Normal idempotents are self-adjoint. -/
theorem hermitian (hP : IsProjection L P) : P.IsHermitian := by
  have hc : P * Pᴴ = Pᴴ * P :=
    L.invariant_matrices_commute P Pᴴ hP.invariant (fun g hg x y => by
      rw [conjTranspose_apply, conjTranspose_apply, hP.invariant g hg])
  have hzero : (P - Pᴴ * P)ᴴ * P = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, sub_mul,
      Matrix.mul_assoc, hP.idempotent, sub_self]
  have he : P = Pᴴ * P := by
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [← hc] at hzero
    rw [mul_sub, ← hc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul, sub_self]
  exact (congrArg Matrix.conjTranspose he).trans (by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← he])

theorem sum_row_sq (hP : IsProjection L P) (x : Q) :
    ∑ z, ‖P x z‖ ^ 2 = (P x x).re := by
  have hm : (∑ z, P x z * P z x) = P x x := Matrix.mul_apply.symm.trans
    (congrArg (fun A : Matrix Q Q ℂ => A x x) hP.idempotent)
  rw [← hm, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← hP.hermitian.apply z x]
  change ‖P x z‖ ^ 2 = (P x z * (starRingEnd ℂ) (P x z)).re
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- An entry bound with an explicit nonnegative error term. -/
theorem norm_defect (hP : IsProjection L P) (x y z : Q) :
    2 * ‖P x y‖ + (‖P x z‖ - ‖P y z‖) ^ 2 ≤ (P x x).re + (P y y).re := by
  have hm : (∑ t, P x t * P t y) = P x y := Matrix.mul_apply.symm.trans
    (congrArg (fun A : Matrix Q Q ℂ => A x y) hP.idempotent)
  have hs : ‖P x y‖ ≤ ∑ t, ‖P x t‖ * ‖P y t‖ := by
    rw [← hm]
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl
    intro t _
    rw [norm_mul, ← hP.hermitian.apply t y, norm_star]
  have hz : (‖P x z‖ - ‖P y z‖) ^ 2 ≤ ∑ t, (‖P x t‖ - ‖P y t‖) ^ 2 :=
    Finset.single_le_sum (f := fun t => (‖P x t‖ - ‖P y t‖) ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ z)
  apply (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) hz).trans_eq
  rw [← hP.sum_row_sq x, ← hP.sum_row_sq y, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype Q] in
theorem norm_diag {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ x, P x x = (c : ℂ)) (x : Q) :
    ‖P x x‖ = c := by rw [hdiag, Complex.norm_real, Real.norm_of_nonneg hc]

/-- An off-diagonal entry exists in every row of a nonzero proper projection
with constant diagonal. -/
theorem exists_nonzero (hP : IsProjection L P) {c : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hdiag : ∀ x, P x x = (c : ℂ)) (x : Q) :
    ∃ y, y ≠ x ∧ P x y ≠ 0 := by
  by_contra! hz
  have h := hP.sum_row_sq x
  rw [Fintype.sum_eq_single x, norm_diag hc.le hdiag, hdiag, Complex.ofReal_re] at h
  · nlinarith
  intro y hy
  simp [hz y hy]

/-- For a simple loop of degree greater than one, the entry bound is strict
off the diagonal. -/
theorem norm_lt (hP : IsProjection L P) (hs : L.Simple) {c : ℝ}
    (hc : 0 < c) (hsize : 1 < (Nat.card Q : ℝ) * c) (hdiag : ∀ x, P x x = (c : ℂ))
    {x y : Q} (hxy : x ≠ y) : ‖P x y‖ < c := by
  by_contra! hlarge
  let r (a b : Q) := ∀ z, ‖P a z‖ = ‖P b z‖
  have he : Equivalence r :=
    ⟨fun _ _ => rfl, fun h z => (h z).symm, fun ha hb z => (ha z).trans (hb z)⟩
  have hi : L.Invariant r := by
    intro g hg a b hab z
    obtain ⟨t, rfl⟩ := g.surjective z
    rw [hP.invariant g hg, hP.invariant g hg]
    exact hab t
  have hr : r x y := by
    intro z
    have hh := hP.norm_defect x y z
    rw [hdiag, hdiag, Complex.ofReal_re] at hh
    have hzero : (‖P x z‖ - ‖P y z‖) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hall := (hs r he hi).resolve_left (fun h => hxy (h hr))
  have hrow (z : Q) : ‖P x z‖ = c := (hall x z z).trans (norm_diag hc.le hdiag z)
  have h := hP.sum_row_sq x
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdiag, Complex.ofReal_re] at h
  rw [Nat.card_eq_fintype_card] at hsize
  nlinarith [mul_lt_mul_of_pos_right hsize hc]

end Palomar.Character.IsProjection
