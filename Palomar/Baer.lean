module

public import CFSG.GroupTheory.BaerSuzuki
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Baer–Suzuki for an involution

We use the proof of Baer–Suzuki in AxiomMath/CFSG. Two involutions
generate a 2-group whenever their product has 2-power order.
-/

@[expose] public section

namespace Palomar

open Subgroup

variable {G : Type*} [Group G]

theorem dihedral_two {x y : G} (hx : x * x = 1) (hy : y * y = 1) {n : ℕ}
    (h : (x * y) ^ (2 ^ n) = 1) : IsPGroup 2 (closure ({x, y} : Set G)) := by
  let A := zpowers (x * y)
  let P (g : G) := g ∈ A ∨ g * x ∈ A
  have hi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hj : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have step (g z : G) (hz : z ∈ ({x, y} : Set G)) (hg : P g) : P (g * z) := by
    rcases hz with rfl | hz
    · exact hg.elim (fun h => Or.inr (by rwa [mul_assoc, hx, mul_one])) Or.inl
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hm : x * y ∈ A := mem_zpowers _
    rcases hg with hg | hg
    · right
      rw [mul_assoc, ← hj, ← hi, ← mul_inv_rev]
      exact A.mul_mem hg (A.inv_mem hm)
    · left
      have he := A.mul_mem hg hm
      rwa [mul_assoc, ← mul_assoc x, hx, one_mul] at he
  rintro ⟨z, hz⟩
  have hp : P z := by
    refine closure_induction_right (p := fun t _ => P t) (Or.inl A.one_mem)
      (fun g _ => step g) ?_ hz
    intro g _ w hw
    have he : w⁻¹ = w := by
      rcases hw with rfl | hw
      · exact hi
      · rwa [Set.mem_singleton_iff.mp hw]
    rw [he]
    exact step _ _ hw
  rcases hp with hp | hp
  · refine ⟨n, Subtype.ext ?_⟩
    rw [coe_pow, coe_one, show (⟨z,hz⟩ : closure ({x,y} : Set G)).val = z from rfl]
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hp
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
  · refine ⟨1, Subtype.ext ?_⟩
    have hc : MulAut.conj x (x * y) = (x * y)⁻¹ := by
      rw [MulAut.conj_apply, ← mul_assoc, hx, one_mul, mul_inv_rev, hj]
    have hinv : x * (z * x) * x⁻¹ = (z * x)⁻¹ := by
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hp
      rw [← MulAut.conj_apply, ← hk, map_zpow, hc, inv_zpow]
    have he : z = z⁻¹ := by
      rw [mul_assoc, mul_inv_cancel_right, mul_inv_rev, hi] at hinv
      exact mul_left_cancel hinv
    change z ^ (2 ^ 1) = 1
    rw [pow_one, pow_two]
    exact mul_eq_one_iff_eq_inv.mpr he

theorem baer_two_power [Finite G] (x : G) (hx : x * x = 1)
    (h : ∀ g : G, ∃ n : ℕ, (x * (g * x * g⁻¹)) ^ (2 ^ n) = 1) :
    ∃ N : Subgroup G, N.Normal ∧ IsPGroup 2 N ∧ x ∈ N := by
  refine ⟨CFSG.pCore 2 G, CFSG.BaerSuzuki.Helpers.pCore_normal 2,
    CFSG.BaerSuzuki.Helpers.pCore_isPGroup 2,
    (CFSG.BaerSuzuki.baer_suzuki_iff x).mpr ?_⟩
  intro g
  obtain ⟨n, hn⟩ := h g
  exact dihedral_two hx (by rw [← MulAut.conj_apply, ← map_mul, hx, map_one]) hn

theorem baer_two [Finite G] (x : G) (hx : x * x = 1)
    (h : ∀ g : G, (x * (g * x * g⁻¹)) ^ 8 = 1) :
    ∃ N : Subgroup G, N.Normal ∧ IsPGroup 2 N ∧ x ∈ N :=
  baer_two_power x hx fun g => ⟨3, h g⟩

end Palomar
