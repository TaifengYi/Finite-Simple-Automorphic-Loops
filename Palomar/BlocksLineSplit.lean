module

public import Palomar.BlocksLineNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bisection attached to a nonsplit outer projective involution

When neither `t` nor `-t` is a square, the centralizer in the special
projective group of the map `x ↦ t/x` has exactly two orbits. Their
common size is odd. This gives a counting proof of the obstruction in
§3.3 without any polynomial zero estimate or lower bound on the field size.
-/

@[expose] public section

open Matrix MulAction
open scoped MatrixGroups Pointwise

namespace Palomar.Projective

open Loop.OrbitData

variable {F : Type*} [Field F]

local notation "K" => PSL(2, F)
local notation "A" => Line F
local notation "GL₂" => GL (Fin 2) F

theorem line_twice_odd [Fintype F] (hn : 4 ≤ Fintype.card F)
    {t : F} (hs : ¬ IsSquare t) (hs' : ¬ IsSquare (-t)) :
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ Nat.card A = 2 * m := by
  have ht : t ≠ 0 := fun h => hs (by rw [h]; exact IsSquare.zero)
  have h2 : ringChar F ≠ 2 := fun h => hs (FiniteField.isSquare_of_char_two h _)
  have hodd := FiniteField.odd_card_of_char_ne_two h2
  have hneg : IsSquare (-1 : F) := by
    have h := (nonsquare_mul hs hs').div (IsSquare.sq t)
    rwa [show t * -t / t ^ 2 = -1 by field_simp] at h
  have hmod := FiniteField.isSquare_neg_one_iff.mp hneg
  refine ⟨(Fintype.card F + 1) / 2, ?_, by omega, ?_⟩
  · exact ⟨Fintype.card F / 4, by omega⟩
  · rw [line_card]
    omega

variable [MulAction (MulAut PSL(2,F)) (Line F)] {j : MulAut PSL(2,F)} {t : F}

private theorem centralizer_member (hc : Compatible K A)
    (ht : t ≠ 0) (hj : ∀ i : A, j • i = reversal t ht • i)
    {g : K} {M : GL₂} (hg : ∀ i : A, g • i = M • i)
    (hcomm : M.val * (reversal t ht).val = (reversal t ht).val * M.val) :
    g ∈ innerCentralizer j := by
  rw [innerCentralizer_mem]
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro i
  obtain ⟨x, rfl⟩ := (toPerm j : Equiv.Perm A).surjective i
  change j g • (j • x) = g • (j • x)
  rw [← hc.transport_point, hj, hj, hg, hg, ← mul_smul, ← mul_smul]
  exact congrArg (fun a : GL₂ => a • x) (Units.ext hcomm.symm)

private theorem centralizer_separate (hc : Compatible K A)
    (ht : t ≠ 0) (hs : ¬ IsSquare t) (hs' : ¬ IsSquare (-t))
    (hj : ∀ i : A, j • i = reversal t ht • i) :
    pt (0 : F) ∉ orbit (innerCentralizer j) (infinity : A) := by
  rintro ⟨g, hg⟩
  let l : K := g
  change l • infinity = pt (0 : F) at hg
  have hcomm (i : A) : reversal t ht • (l • i) = l • (reversal t ht • i) := by
    rw [← hj, ← hj, hc.transport_point, show j l = l from g.2]
  have hg' : l • pt (0 : F) = infinity := by
    rw [← rev_inf ht, ← hcomm, hg, rev_zero]
  have hn : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨w, hw⟩ := realize (reversal (-1) hn) (by simp [reversal, det_fin_two_of])
  have hi : (l*w) • infinity = (infinity : A) := by rw [mul_smul, hw, rev_inf, hg']
  have hz : (l*w) • pt (0 : F) = pt 0 := by rw [mul_smul, hw, rev_zero, hg]
  obtain ⟨u, hu, hu'⟩ := stabilizer_scaling hi hz
  let d := -(u^2)
  have hd : d ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hu)
  have hact (x : F) (hx : x ≠ 0) : l • pt x = pt (d / x) := by
    have he := hu' (-1 / x)
    rw [mul_smul, hw, ← rev_pt hn hx, rev_sq] at he
    rw [he, mul_div_assoc', mul_neg_one]
  have he := hcomm (pt (1 : F))
  rw [hact 1 one_ne_zero, div_one, rev_pt ht hd, rev_pt ht one_ne_zero,
    div_one, hact t ht] at he
  have hsq : t^2 = d^2 := by
    rw [sq, sq]
    exact (div_eq_div_iff hd ht).mp (pt_injective he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact hs' (by rw [he, show -d = u^2 by simp [d]]; exact IsSquare.sq _)
  · exact hs (by rw [he, show -d = u^2 by simp [d]]; exact IsSquare.sq _)

private theorem centralizer_cover [Fintype F] (hc : Compatible K A)
    (ht : t ≠ 0) (hs : ¬ IsSquare t) (hs' : ¬ IsSquare (-t))
    (hj : ∀ i : A, j • i = reversal t ht • i) (i : A) :
    i ∈ orbit (innerCentralizer j) (infinity : A) ∨
    i ∈ orbit (innerCentralizer j) (pt (0 : F)) := by
  rcases cases_line i with rfl | ⟨b, rfl⟩
  · exact Or.inl (mem_orbit_self _)
  have hd : b*b - t*1 ≠ 0 := fun he => hs
    ⟨b, by simpa using (sub_eq_zero.mp he).symm⟩
  let M := matrix b t 1 b hd
  let J := reversal t ht
  have hM : M • infinity = pt b := matrix_infty (one_mul _)
  have hcomm : M.val * J.val = J.val * M.val := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [J, M, reversal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  by_cases h : IsSquare M.val.det
  · obtain ⟨g, hg⟩ := realize M h
    exact Or.inl ⟨⟨g, centralizer_member hc ht hj hg hcomm⟩, (hg infinity).trans hM⟩
  · have hJ : ¬ IsSquare J.val.det := by simpa [J, reversal, det_fin_two_of] using hs'
    have hMJ : IsSquare (M*J).val.det := by
      rw [GeneralLinearGroup.coe_mul, det_mul]
      exact nonsquare_mul h hJ
    have hcomm' : (M*J).val * J.val = J.val * (M*J).val := by
      rw [GeneralLinearGroup.coe_mul, hcomm, mul_assoc, ← hcomm]
    obtain ⟨g, hg⟩ := realize (M*J) hMJ
    refine Or.inr ⟨⟨g, centralizer_member hc ht hj hg hcomm'⟩, ?_⟩
    change g • pt (0 : F) = pt b
    rw [hg, mul_smul, show J • pt (0 : F) = infinity from rev_zero ht, hM]

theorem centralizer_complement [Fintype F] (hc : Compatible K A)
    (ht : t ≠ 0) (hs : ¬ IsSquare t) (hs' : ¬ IsSquare (-t))
    (hj : ∀ i : A, j • i = reversal t ht • i) :
    orbit (innerCentralizer j) (j • (infinity : A)) =
      (orbit (innerCentralizer j) (infinity : A))ᶜ := by
  rw [hj, rev_inf]
  ext i
  constructor
  · intro h h'
    have he := (orbit_eq_iff.mpr h).symm.trans (orbit_eq_iff.mpr h')
    exact centralizer_separate hc ht hs hs' hj (orbit_eq_iff.mp he)
  · intro h
    exact (centralizer_cover hc ht hs hs' hj i).resolve_left h

end Palomar.Projective
