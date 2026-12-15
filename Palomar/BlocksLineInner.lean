module

public import Palomar.BlocksLineNormal
public import Palomar.BlocksInner
import Mathlib.Tactic.Ring

/-!
# The inner nonsplit projective involution

This additional case can occur in a local descent formulation that has
not yet established outerness. We construct a distinct commuting conjugate
by solving a binary quadratic equation.
-/

@[expose] public section

open Matrix MulAction
open scoped MatrixGroups Pointwise

namespace Palomar.Projective

open Loop.OrbitData

variable {F : Type*} [Field F] [Fintype F]

local notation "K" => PSL(2, F)
local notation "A" => Line F
local notation "GL₂" => GL (Fin 2) F

private theorem inner_parameters {t : F} (ht : t ≠ 0) (hs : ¬ IsSquare t)
    (hs' : IsSquare (-t)) :
    ∃ a b : F, IsSquare a ∧ a ≠ 0 ∧ b ≠ 0 ∧ b^2 = t * (a^2 + 1) := by
  have hn : ¬ IsSquare (-1 : F) := fun h => hs (by simpa using h.mul hs')
  obtain ⟨x, y, hxy⟩ := binary_form 1 1 (-1 : F) one_ne_zero one_ne_zero
  rw [one_mul, one_mul] at hxy
  have hx : x ≠ 0 := fun he => hn ((isSquare_iff_exists_sq _).mpr
    ⟨y, by simpa [he] using hxy.symm⟩)
  have hy : y ≠ 0 := fun he => hn ((isSquare_iff_exists_sq _).mpr
    ⟨x, by simpa [he] using hxy.symm⟩)
  obtain ⟨a, ha, ha'⟩ : ∃ a : F, IsSquare a ∧ a^2 = x^2 := by
    by_cases h : IsSquare x
    · exact ⟨x, h, rfl⟩
    · exact ⟨-x, by simpa using nonsquare_mul hn h, neg_sq x⟩
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs'
  have hr' : r ≠ 0 := fun he => (neg_ne_zero.mpr ht) (by rw [hr, he, zero_pow (by decide)])
  refine ⟨a, r*y, ha, fun h => hx (sq_eq_zero_iff.mp (by rw [← ha', h]; simp)),
    mul_ne_zero hr' hy, ?_⟩
  rw [mul_pow, ← hr, ha', show y^2 = -1 - x^2 from
    eq_sub_of_add_eq (by rw [add_comm]; exact hxy)]
  ring

omit [Fintype F] in
private theorem inner_matrices {t a b : F} (ht : t ≠ 0) (ha : a ≠ 0)
    (hs : IsSquare a) (he : b^2 = t * (a^2 + 1)) :
    ∃ (g : K) (N : GL₂),
      (∀ i : A, g • (reversal t ht • ((g⁻¹) • i)) = N • i) ∧
      N • infinity = pt b ∧
      (∀ i : A, N • (reversal t ht • i) = reversal t ht • (N • i)) := by
  let J := reversal t ht
  let M := matrix a b 0 1 (by simpa using ha)
  have hd : b * -b - -t * 1 ≠ 0 := by
    rw [show b * -b - -t * 1 = -(b^2) + t by ring, he,
      show -(t * (a^2 + 1)) + t = -(t * a^2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero ht (pow_ne_zero _ ha))
  let N := matrix b (-t) 1 (-b) hd
  obtain ⟨g, hg⟩ := realize M (by simpa [M, det_fin_two_of] using hs)
  have hNM : (N*M).val = a • (M*J).val := by
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [M, N, J, reversal, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    rw [he]
    ring
  have hNJ : N.val * J.val = (-1 : F) • (J.val * N.val) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [N, J, reversal, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨g, N, fun i => ?_, matrix_infty (one_mul _), fun i => gl_commute hNJ i⟩
  have h := gl_eq_of_scalar (g := N*M) (h := M*J) hNM (g⁻¹ • i)
  rw [mul_smul, mul_smul, ← hg, smul_inv_smul, ← hg] at h
  exact h.symm

variable [MulAction (MulAut PSL(2,F)) (Line F)] {j : MulAut PSL(2,F)} {t : F}

theorem inner_commuting (hc : Compatible K A)
    (ht : t ≠ 0) (hs : ¬ IsSquare t) (hs' : IsSquare (-t))
    (hj : ∀ i : A, j • i = reversal t ht • i) :
    j ∈ (MulAut.conj : K →* MulAut K).range ∧
    ∃ u : K, MulAut.conj u * j * (MulAut.conj u)⁻¹ ≠ j ∧
      Commute j (MulAut.conj u * j * (MulAut.conj u)⁻¹) := by
  have := hc.faithful
  obtain ⟨k, hk⟩ := realize (reversal t ht) (by simpa [reversal, det_fin_two_of] using hs')
  refine ⟨⟨k, FaithfulSMul.eq_of_smul_eq_smul (α := A)
    (fun i => by rw [hc, hk, hj])⟩, ?_⟩
  obtain ⟨a, b, ha, ha', hb, he⟩ := inner_parameters ht hs hs'
  obtain ⟨g, N, hg, hN, hcomm⟩ := inner_matrices ht ha' ha he
  let j' := MulAut.conj g * j * (MulAut.conj g)⁻¹
  have hj' (i : A) : j' • i = N • i := by
    unfold j'
    rw [mul_smul, mul_smul, ← map_inv, hc, hc, hj, hg]
  refine ⟨g, ?_, ?_⟩
  · intro h
    change j' = j at h
    have he' := hj' infinity
    rw [h, hj, hN, rev_inf] at he'
    exact hb (pt_injective he'.symm)
  · change j * j' = j' * j
    apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
    intro i
    rw [mul_smul j j', mul_smul j' j, hj, hj', hj', hj, hcomm]

end Palomar.Projective
