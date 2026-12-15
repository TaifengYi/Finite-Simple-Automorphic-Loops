module

public import Palomar.DiamondAction
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The parabolic action at a Mersenne prime

Only the affine maps whose slopes are squares are required. They are transitive
on unordered pairs when the field has size congruent to three modulo four. This
avoids identifying the entire normalizer of the projective special linear group.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q F : Type*} [Field F]

/-- A nonzero element of a field of order `4k+3` is a square up to sign. -/
private theorem square_up_to_sign {k : ℕ} (hk : Nat.card F = 4*k + 3)
    (c : F) (hc : c ≠ 0) : ∃ u : F, u ≠ 0 ∧ (u^2 = c ∨ u^2 = -c) := by
  have hp : c ^ (Nat.card F - 1) = 1 := by
    have h := congrArg (fun u : Fˣ => u.val) (pow_card_eq_one' (x := Units.mk0 c hc))
    rw [Nat.card_units] at h
    exact h
  have hs : (c ^ (2*k+1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2*k+1)*2 = Nat.card F - 1 by omega, hp]
  refine ⟨c ^ (k+1), pow_ne_zero _ hc, ?_⟩
  rw [← pow_mul, show (k+1)*2 = 2*k+1+1 by omega, pow_succ]
  rcases sq_eq_one_iff.mp hs with h | h
  · exact Or.inl (by rw [h, _root_.one_mul])
  · exact Or.inr (by rw [h, neg_one_mul])

/-- Matching two unordered pairs by an affine map with square slope. -/
private theorem move_two {k : ℕ} (hk : Nat.card F = 4*k + 3)
    (x y s t : F) (hxy : x ≠ y) (hst : s ≠ t) :
    ∃ u b : F, u ≠ 0 ∧
      ((u^2*x+b = s ∧ u^2*y+b = t) ∨ (u^2*x+b = t ∧ u^2*y+b = s)) := by
  have h : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨u, hu, hsign⟩ := square_up_to_sign hk ((t-s)/(y-x))
    (div_ne_zero (sub_ne_zero.mpr hst.symm) h)
  rcases hsign with hpos | hneg
  · refine ⟨u, s-u^2*x, hu, Or.inl ⟨add_sub_cancel _ _, ?_⟩⟩
    have eq : u^2 * (y-x) = t-s := by rw [hpos, div_mul_cancel₀ _ h]
    rw [mul_sub] at eq
    rw [← add_sub_assoc, add_comm _ s,
      add_sub_assoc, eq, add_sub_cancel]
  · refine ⟨u, t-u^2*x, hu, Or.inr ⟨add_sub_cancel _ _, ?_⟩⟩
    have eq : u^2 * (y-x) = s-t := by rw [hneg, neg_mul, div_mul_cancel₀ _ h, neg_sub]
    rw [mul_sub] at eq
    rw [← add_sub_assoc, add_comm _ t, add_sub_assoc, eq, add_sub_cancel]

variable (L : Loop Q)

/-- A point stabilizer contains the affine maps with square slopes. -/
def HasSquareAffine (f : F ≃ {x : Q // x ≠ L.e}) : Prop :=
  ∀ u b : F, u ≠ 0 → ∃ g ∈ L.mlt, g L.e = L.e ∧
    ∀ x : F, g (f x).val = (f (u^2*x+b)).val

theorem pairHomogeneous_of_squareAffine (ha : L.Automorphic)
    (f : F ≃ {x : Q // x ≠ L.e}) (h : L.HasSquareAffine f)
    {k : ℕ} (hk : Nat.card F = 4*k + 3) : L.PairHomogeneous := by
  intro x y hx hy hxy s t hs ht hst
  obtain ⟨a, ha'⟩ := f.surjective ⟨x, hx⟩
  obtain ⟨b, hb'⟩ := f.surjective ⟨y, hy⟩
  obtain ⟨c, hc'⟩ := f.surjective ⟨s, hs⟩
  obtain ⟨d, hd'⟩ := f.surjective ⟨t, ht⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hxy (congrArg Subtype.val (ha'.symm.trans hb'))
  have hcd : c ≠ d := by
    rintro rfl
    exact hst (congrArg Subtype.val (hc'.symm.trans hd'))
  obtain ⟨u, v, hu, hmove⟩ := move_two hk a b c d hab hcd
  obtain ⟨g,hg,he,hg'⟩ := h u v hu
  refine ⟨g, ha _ hg he, ?_⟩
  have h1 := hg' a
  have h2 := hg' b
  rw [ha'] at h1
  rw [hb'] at h2
  rcases hmove with ⟨hac,hbd⟩ | ⟨had,hbc⟩
  · rw [hac, hc'] at h1
    rw [hbd, hd'] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [had, hd'] at h1
    rw [hbc, hc'] at h2
    exact Or.inr ⟨h1, h2⟩

/-- In exponent two the degree forces the field size to be one less than
a power of two. The parabolic action alone then implies associativity. -/
theorem associative_of_squareAffine [Finite Q] (ha : L.Automorphic)
    (ht : ∀ x, L.mul x x = L.e) (f : F ≃ {x : Q // x ≠ L.e})
    (h : L.HasSquareAffine f) : L.Associative := by
  classical
  let := Fintype.ofFinite Q
  let : Finite F := Finite.of_equiv _ f.symm
  let := Fintype.ofFinite F
  have hc : Nat.card F = Nat.card Q - 1 := by
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    simp
  have hmin : 1 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨n, hn⟩ := L.card_power_two_of_exponent_two ha ht
  match n with
  | 0 => rw [hn, pow_zero] at hc; omega
  | 1 => rw [hn, pow_one] at hc; omega
  | n+2 =>
    apply L.associative_of_pairHomogeneous ha ht
    apply L.pairHomogeneous_of_squareAffine ha f h (k := 2^n-1)
    rw [pow_add, pow_two, Nat.mul_comm] at hn
    omega

end Palomar.Loop
