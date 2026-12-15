module

public import Palomar.Fourth
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

/-!
# Splitting of length four in odd order

When the order of a finite group is odd and an automorphism τ squares to
the identity, every element is uniquely a product of an element inverted
by τ and an element fixed by τ. In the case τ = α², where α splits with
length four, the orbit of either factor generates an abelian subgroup.
-/

@[expose] public section

namespace Palomar.Diagonal

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem polar_unique (ho : Odd (Nat.card G)) (τ : MulAut G)
    {x y a b : G} (hx : τ x = x⁻¹) (hy : τ y = y⁻¹)
    (ha : τ a = a) (hb : τ b = b) (h : x * a = y * b) : x = y ∧ a = b := by
  have hh := congrArg τ h
  rw [map_mul, map_mul, hx, ha, hy, hb] at hh
  have he : x = y := by
    apply (powCoprime (Nat.coprime_two_right.mpr ho)).injective
    change x ^ 2 = y ^ 2
    calc
      _ = x * a * (x⁻¹ * a)⁻¹ := by rw [sq]; group
      _ = y ^ 2 := by rw [h, hh, sq]; group
  exact ⟨he, mul_left_cancel (he ▸ h)⟩

theorem polar_decomposition (ho : Odd (Nat.card G)) (τ : MulAut G)
    (hτ : ∀ x, τ (τ x) = x) (g : G) :
    ∃ x a : G, τ x = x⁻¹ ∧ τ a = a ∧ x * a = g := by
  let e := powCoprime (Nat.coprime_two_right.mpr ho)
  obtain ⟨x, hx⟩ := e.surjective (g * (τ g)⁻¹)
  change x ^ 2 = g * (τ g)⁻¹ at hx
  have hi : τ x = x⁻¹ := by
    apply e.injective
    change τ x ^ 2 = (x⁻¹) ^ 2
    rw [← map_pow, inv_pow, hx, map_mul, map_inv, hτ, mul_inv_rev, inv_inv]
  refine ⟨x, x⁻¹ * g, hi, ?_, mul_inv_cancel_left _ _⟩
  rw [map_mul, map_inv, hi, inv_inv]
  have hg : x ^ 2 * τ g = g := by rw [hx, inv_mul_cancel_right]
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← sq, hg]

namespace SplitsFour

variable {α : MulAut G} (h : SplitsFour α) (ho : Odd (Nat.card G))

include h

theorem fourth (x : G) : α (α (α (α x))) = x := by
  have he := h x
  have hf := h (α x)
  have hh : α x * α (α x) * α (α (α x)) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [mul_assoc] using he
  rw [hh, inv_mul_eq_one] at hf
  exact hf.symm

include ho

theorem invert_fixed {x : G} (hx : α (α x) = x) : α x = x⁻¹ := by
  have he := h x
  rw [hx] at he
  have hm : x * α x = 1 := by
    apply (powCoprime (Nat.coprime_two_right.mpr ho)).injective
    change (x * α x) ^ 2 = (1 : G) ^ 2
    simpa only [sq, mul_assoc, one_mul] using he
  exact (inv_eq_of_mul_eq_one_right hm).symm

theorem fixed_free (x : G) (hx : α x = x) : x = 1 := by
  have hi : α x = x⁻¹ := h.invert_fixed ho (by rw [hx, hx])
  apply (powCoprime (Nat.coprime_two_right.mpr ho)).injective
  change x ^ 2 = (1 : G) ^ 2
  rw [one_pow, sq, ← inv_eq_iff_mul_eq_one]
  exact hi.symm.trans hx

/-- Both types of factors lie in a stable abelian p-subgroup when their
orders are powers of p. -/
theorem orbit_pair {x : G} (hx : α (α x) = x⁻¹ ∨ α (α x) = x)
    {p n : ℕ} (hp : x ^ (p ^ n) = 1) :
    ∃ U : Subgroup G, IsPGroup p U ∧ (∀ y ∈ U, α y ∈ U) ∧ x ∈ U := by
  have hc : Commute x (α x) := by
    rcases hx with hh | hh
    · apply commutatorElement_eq_one_iff_commute.mp
      have hs := h x
      rwa [commutatorElement_def, ← map_inv, ← hh]
    · rw [h.invert_fixed ho hh]
      exact (Commute.refl _).inv_right
  let U := zpowers x ⊔ zpowers (α x)
  have hp₁ : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow
    ((Nat.card_zpowers x).symm ▸ orderOf_dvd_iff_pow_eq_one.mpr hp)
  have hp₂ : IsPGroup p (zpowers (α x)) := by
    apply IsPGroup.of_card_dvd_pow (n := n)
    rw [Nat.card_zpowers, α.orderOf_eq]
    exact orderOf_dvd_iff_pow_eq_one.mpr hp
  have hn : zpowers x ≤ normalizer (zpowers (α x) : Set G) := by
    apply zpowers_le.mpr
    apply centralizer_le_normalizer
    intro z hz
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    exact (hc.symm.zpow_left k).eq
  have hs : U ≤ U.comap α.toMonoidHom := by
    refine sup_le (zpowers_le.mpr ?_) (zpowers_le.mpr ?_)
    · exact (le_sup_right : zpowers (α x) ≤ U) (mem_zpowers _)
    · change α (α x) ∈ U
      apply (le_sup_left : zpowers x ≤ U)
      rcases hx with hh | hh
      · rw [hh]
        exact inv_mem (mem_zpowers _)
      · rw [hh]
        exact mem_zpowers _
  exact ⟨U, hp₁.to_sup_of_normal_right' hp₂ hn, fun _ hy => hs hy,
    (le_sup_left : zpowers x ≤ U) (mem_zpowers _)⟩

end SplitsFour
end Palomar.Diagonal

