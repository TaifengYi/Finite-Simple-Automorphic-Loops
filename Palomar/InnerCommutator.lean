module

public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Commutators of two copies of an abelian group

Suppose corresponding elements commute. A symmetry fixing one copy and
inverting the other forces every mixed commutator to commute with squares in
the first copy. The argument applies to homomorphic images as well.
-/

@[expose] public section

namespace Palomar.Paired

open scoped commutatorElement

variable {U G : Type*} [Group U] [Group G] (A B : U →* G)
    (h : ∀ u, Commute (A u) (B u))

include h

/-- Exchanging the two homomorphisms does not change the mixed commutator. -/
theorem exchange (u v : U) : ⁅A u, B v⁆ = ⁅B u, A v⁆ := by
  have h' := (h (u⁻¹ * v)).eq
  rw [map_mul, map_mul, map_inv, map_inv] at h'
  apply mul_left_cancel (a := (B u)⁻¹ * (A u)⁻¹)
  apply mul_right_cancel (b := B v * A v)
  calc
    _ = B u⁻¹ * B v * (A u⁻¹ * A v) := by
      simp only [commutatorElement_def, map_inv]
      group
    _ = A u⁻¹ * A v * (B u⁻¹ * B v) := by simpa only [map_inv] using h'.symm
    _ = _ := by
      rw [(h u).inv_left.inv_right.symm.eq, (h v).symm.eq]
      simp only [commutatorElement_def, map_inv]
      group

/-- Both copies act in exactly the same way on all mixed commutators. -/
theorem same_conjugation (w u v : U) :
    A w * ⁅A u, B v⁆ * (A w)⁻¹ = B w * ⁅A u, B v⁆ * (B w)⁻¹ := by
  apply mul_right_cancel (b := ⁅A w, B v⁆)
  calc
    _ = ⁅A (w * u), B v⁆ := by rw [map_mul, commutatorElement_mul_left_eq_conj_mul]
    _ = ⁅B (w * u), A v⁆ := exchange A B h _ _
    _ = _ := by
      rw [map_mul, commutatorElement_mul_left_eq_conj_mul, exchange A B h u,
        exchange A B h w]

theorem commute_cross_right [IsMulCommutative U] (u v : U) :
    Commute (B v) ⁅A u, B v⁆ := by
  have h₁ : Commute (B v) (B u) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm' v u]
  have h₂ := (h v).symm
  rw [exchange A B h, commutatorElement_def]
  exact ((h₁.mul_right h₂).mul_right h₁.inv_right).mul_right h₂.inv_right

variable [IsMulCommutative U] (J : G)
    (hA : ∀ u, J * A u * J⁻¹ = A u) (hB : ∀ u, J * B u * J⁻¹ = (B u)⁻¹)

include hA hB

theorem inverted (u v : U) :
    J * ⁅A u, B v⁆ * J⁻¹ = ⁅A u, B v⁆⁻¹ := by
  have h₁ := (commute_cross_right A B h u v).inv_left.inv_right.mul_inv_cancel
  rw [conjugate_commutatorElement, hA, hB, commutatorElement_inv_right, ← commutatorElement_inv]
  simpa only [inv_inv] using h₁

/-- Squares in the first copy centralize every mixed commutator. -/
theorem squares_commute (w u v : U) : Commute (A w ^ 2) ⁅A u, B v⁆ := by
  let z := ⁅A u, B v⁆
  have hv : J * z * J⁻¹ = z⁻¹ := inverted A B h J hA hB u v
  have he : A w * z * (A w)⁻¹ = B w * z * (B w)⁻¹ := same_conjugation A B h w u v
  have he' := congrArg (MulAut.conj J) he
  simp only [map_mul, map_inv, MulAut.conj_apply, hA, hB, hv, inv_inv] at he'
  have he'' := congrArg Inv.inv he'
  simp only [mul_inv_rev, inv_inv, mul_assoc] at he''
  apply mul_inv_eq_iff_eq_mul.mp
  change A w ^ 2 * z * (A w ^ 2)⁻¹ = z
  calc
    _ = A w * (A w * z * (A w)⁻¹) * (A w)⁻¹ := by simp only [sq, mul_inv_rev, mul_assoc]
    _ = A w * (B w * z * (B w)⁻¹) * (A w)⁻¹ := by rw [he]
    _ = B w * (A w * z * (A w)⁻¹) * (B w)⁻¹ := by
      simp only [← mul_assoc]
      rw [(h w).eq]
      rw [mul_assoc _ (B w)⁻¹, (h w).inv_left.inv_right.symm.eq, ← mul_assoc]
    _ = z := by rw [mul_assoc (A w), he'']; simp [mul_assoc]

/-- If every element admits a square root and the centralizer of the first
copy has only elements of square one among the elements inverted by `J`,
the second copy is trivial. It suffices to test this on any subgroup
containing the two images. -/
theorem trivial_of_centralizer (K : Subgroup G) (hKA : ∀ u, A u ∈ K) (hKB : ∀ u, B u ∈ K)
    (root : ∀ u : U, ∃ v : U, v ^ 2 = u)
    (hc : ∀ g ∈ K, J * g * J⁻¹ = g⁻¹ → (∀ u, Commute (A u) g) → g ^ 2 = 1)
    (v : U) : B v = 1 := by
  have hz (u w : U) : ⁅A u, B w⁆ ^ 2 = 1 := by
    apply hc _ _ (inverted A B h J hA hB u w)
    · intro i
      obtain ⟨j, rfl⟩ := root i
      rw [map_pow]
      exact squares_commute A B h J hA hB j u w
    · rw [commutatorElement_def]
      exact K.mul_mem (K.mul_mem (K.mul_mem (hKA u) (hKB w)) (K.inv_mem (hKA u)))
        (K.inv_mem (hKB w))
  have hcomm (u w : U) : Commute (A u) (B w) := by
    obtain ⟨k, rfl⟩ := root w
    rw [map_pow, ← commutatorElement_eq_one_iff_commute,
      ← (commute_cross_right A B h u k).commutatorElement_pow_right]
    exact hz u k
  obtain ⟨w, rfl⟩ := root v
  rw [map_pow]
  exact hc _ (hKB w) (hB w) fun u => hcomm u w

end Palomar.Paired
