module

public import Palomar.CharacterClass

/-!
# Counting products of conjugacy classes

The character formula used in the product and character tests (Section 4.1).
It applies to arbitrary classes, using the value at the inverse of the
target. In the applications all three representatives are involutions.
-/

@[expose] public section

namespace Palomar.Character

variable {G : Type*} [Group G]

/-- Number of ordered ways of writing `h` as a product of conjugates of `d`
and `b`, respectively. -/
noncomputable def pairCount (d b h : G) : ℕ :=
  Nat.card {p : G × G // IsConj d p.1 ∧ IsConj b p.2 ∧ p.1 * p.2 = h}

theorem pairCount_pos_iff [Finite G] (d b h : G) :
    0 < pairCount d b h ↔ ∃ x y : G, IsConj d x ∧ IsConj b y ∧ x * y = h := by
  rw [pairCount, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨x, y⟩, hx, hy, hxy⟩, _⟩ => ⟨x, y, hx, hy, hxy⟩,
    fun ⟨x, y, hx, hy, hxy⟩ => ⟨⟨⟨(x, y), hx, hy, hxy⟩⟩, inferInstance⟩⟩

private theorem pairCount_eq (d b h : G) :
    pairCount d b h =
      Nat.card {p : conjugatesOf d × conjugatesOf b // p.1.val * p.2.val = h} :=
  Nat.card_congr
    { toFun := fun p => ⟨(⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.1⟩), p.property.2.2⟩
      invFun := fun p => ⟨(p.val.1.val, p.val.2.val), p.val.1.property, p.val.2.property, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Insert the regular character to detect equality with `h`. -/
private theorem pairCount_weighted [Finite G] (d b h : G)
    [Fintype (conjugatesOf d)] [Fintype (conjugatesOf b)] :
    (pairCount d b h : ℂ) * Nat.card G =
      ∑ x : conjugatesOf d, ∑ y : conjugatesOf b,
        ∑ χ ∈ irreducibles G, χ 1 * χ (x.val * y.val * h⁻¹) := by
  classical
  rw [pairCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← delta, mul_inv_eq_one]

/-- The two class sums supply the two scalar factors. -/
private theorem sum_pairs {χ : G → ℂ} (hχ : Irreducible χ) (d b h : G)
    [Fintype (conjugatesOf d)] [Fintype (conjugatesOf b)] :
    ∑ x : conjugatesOf d, ∑ y : conjugatesOf b, χ 1 * χ (x.val * y.val * h⁻¹) =
      (Nat.card (conjugatesOf d) : ℂ) * Nat.card (conjugatesOf b) *
        (χ d * χ b * χ h⁻¹ / χ 1) := by
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_conjugates_mul hχ d]
  rw [← Finset.mul_sum, sum_conjugates_mul hχ b]
  have hne := degree_ne_zero hχ
  field_simp

/-- Frobenius's class multiplication formula, with the centralizer
denominators used by the ATLAS calculations. -/
theorem product_formula [Finite G] (d b h : G) :
    (pairCount d b h : ℂ) =
      (Nat.card G : ℂ) /
        ((Nat.card (Subgroup.centralizer {d}) : ℂ) * Nat.card (Subgroup.centralizer {b})) *
      ∑ χ ∈ irreducibles G, χ d * χ b * χ h⁻¹ / χ 1 := by
  classical
  let _ := Fintype.ofFinite (conjugatesOf d)
  let _ := Fintype.ofFinite (conjugatesOf b)
  have hs := pairCount_weighted d b h
  have hr : (pairCount d b h : ℂ) * Nat.card G =
      (Nat.card (conjugatesOf d) : ℂ) * Nat.card (conjugatesOf b) *
      ∑ χ ∈ irreducibles G, χ d * χ b * χ h⁻¹ / χ 1 := by
    rw [hs, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := irreducibles G)]
    exact Finset.sum_congr rfl (fun χ hχ => sum_pairs (mem_irreducibles.mp hχ) d b h)
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_right_cancel₀ hG
  rw [hr, class_card, class_card]
  ring

/-- The product formula at an involution. -/
theorem product_formula_of_square_one [Finite G] (d b h : G) (hh : h ^ 2 = 1) :
    (pairCount d b h : ℂ) =
      (Nat.card G : ℂ) /
        ((Nat.card (Subgroup.centralizer {d}) : ℂ) * Nat.card (Subgroup.centralizer {b})) *
      ∑ χ ∈ irreducibles G, χ d * χ b * χ h / χ 1 := by
  have he : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hh)
  rw [product_formula, he]

end Palomar.Character
