module

public import Mathlib.GroupTheory.OrderOfElement

/-! # Inverse conjugacy for the diagonal power relation -/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T]

/-- The products of corresponding powers have square one. When the common
period is odd, the product over one period is fixed by the map z ↦ x z y. -/
theorem conjugate_inverse [Finite T] (x y : T) (ho : Odd (orderOf x)) (hy : y ^ orderOf x = 1)
    (h : ∀ n : ℕ, (x ^ n * y ^ n) ^ 2 = 1) : ∃ g : T, y = g * x⁻¹ * g⁻¹ := by
  let b (i : ℕ) := x ^ i * y ^ i
  have hinv (i : ℕ) : (b i)⁻¹ = b i :=
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using h i)
  have hs (i : ℕ) : x * b i * x⁻¹ * b 1 = b (i+1) := by
    unfold b
    rw [pow_one, pow_one, pow_succ' x i, pow_succ y i]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hc (i : ℕ) : Commute (x * b i * x⁻¹) (b 1) := by
    have hi := hinv (i+1)
    rw [← hs, mul_inv_rev _ (b 1), hinv 1, mul_inv_rev (x * b i) x⁻¹,
      mul_inv_rev x (b i), inv_inv, hinv i, ← mul_assoc x (b i) x⁻¹] at hi
    exact hi.symm
  -- Accumulate the factors b 0, ..., b (n-1) without reordering them.
  have hp (n : ℕ) : ∃ z : T, x * z * x⁻¹ * b 1 ^ n = z * b n := by
    induction n with
    | zero => exact ⟨1, by simp [b]⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z * b n, ?_⟩
      calc
        _ = x * z * x⁻¹ * (x * b n * x⁻¹) * b 1 ^ n * b 1 := by
          simp only [pow_succ, mul_assoc, inv_mul_cancel_left]
        _ = x * z * x⁻¹ * b 1 ^ n * (x * b n * x⁻¹) * b 1 := by
          rw [mul_assoc _ (x * b n * x⁻¹), ((hc n).pow_right n).eq,
            ← mul_assoc _ (b 1 ^ n)]
        _ = _ := by rw [hz, mul_assoc, hs]
  obtain ⟨z, hz⟩ := hp (orderOf x)
  have hb : b 1 ^ orderOf x = b 1 := by
    obtain ⟨m, hm⟩ := ho.exists_bit1
    rw [hm, pow_succ, pow_mul, show b 1 ^ 2 = 1 from h 1, one_pow, one_mul]
  rw [hb, show b (orderOf x) = 1 by simp [b, hy], mul_one,
    show b 1 = x * y by simp [b], ← mul_assoc, inv_mul_cancel_right] at hz
  refine ⟨z⁻¹, ?_⟩
  rw [inv_inv, ← mul_inv_rev, eq_inv_mul_iff_mul_eq]
  exact hz

end Palomar.Diagonal
