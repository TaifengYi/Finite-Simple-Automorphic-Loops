module

public import Palomar.DiagonalPower
import Mathlib.Tactic.Group

/-!
# Commuting differences along a cyclic subgroup

For `M_i = L_z⁻¹ R_(x^i) L_z` and `X = P_x`, the maps `M_i` commute
and their conjugates by inversion are `X^(-i) M_i`. These two facts imply
that the orbit of `(M_1 X M_1⁻¹)⁻¹ X` under conjugation by `X` is abelian.
Only the two displayed properties of the family enter the group calculation.
-/

@[expose] public section

namespace Palomar

namespace Displacement

variable {G : Type*} [Group G] {J X : G} {M : ℤ → G}

/-- The two commuting families impose a common relation on the conjugates. -/
theorem conjugate_relation (hm : ∀ i j, Commute (M i) (M j))
    (hj : ∀ i, J * M i * J⁻¹ = (X ^ i)⁻¹ * M i) (i j : ℤ) :
    (M i * X * (M i)⁻¹) ^ j * X ^ i = (M j * X * (M j)⁻¹) ^ i * X ^ j := by
  have h := (hm i j).conj J
  rw [hj, hj] at h
  have he := h.eq
  apply inv_injective
  apply mul_right_cancel (b := M i * M j)
  rw [show M i * X * (M i)⁻¹ = MulAut.conj (M i) X from rfl,
      show M j * X * (M j)⁻¹ = MulAut.conj (M j) X from rfl,
      ← map_zpow, ← map_zpow, MulAut.conj_apply, MulAut.conj_apply]
  calc
    _ = (X ^ i)⁻¹ * M i * ((X ^ j)⁻¹ * M j) := by group
    _ = (X ^ j)⁻¹ * M j * ((X ^ i)⁻¹ * M i) := he
    _ = _ := by rw [(hm i j).eq]; group

/-- Each conjugate of `X` by the family is determined by a single one. -/
theorem conjugate_formula (hm : ∀ i j, Commute (M i) (M j))
    (hj : ∀ i, J * M i * J⁻¹ = (X ^ i)⁻¹ * M i) (k : ℤ) :
    M k * X * (M k)⁻¹ = (M 1 * X * (M 1)⁻¹) ^ k * X ^ (1 - k) := by
  have h := conjugate_relation hm hj k 1
  rw [zpow_one, zpow_one] at h
  rw [zpow_sub, zpow_one, ← mul_assoc, ← h, mul_inv_cancel_right]

/-- Reversal of every interval implies commutation of its endpoints.
Here `B n` represents the ordered product of the first `n` translates
of `Y⁻¹ X`, written in both possible orders. -/
theorem interval_commute {Y : G}
    (hr : ∀ n : ℤ, (Y⁻¹ * X ^ 2) ^ n * (X ^ n)⁻¹ =
      X ^ n * X⁻¹ * (Y ^ n)⁻¹ * X) (i j : ℤ) :
    Commute (X ^ i * (Y⁻¹ * X) * (X ^ i)⁻¹) (X ^ j * (Y⁻¹ * X) * (X ^ j)⁻¹) := by
  let A (n : ℤ) := X ^ n * (Y⁻¹ * X) * (X ^ n)⁻¹
  let B (n : ℤ) := (Y⁻¹ * X ^ 2) ^ n * (X ^ n)⁻¹
  have hb (n : ℤ) : B (n+1) = B n * A n := by
    unfold A B
    rw [zpow_add_one, zpow_add_one, sq]
    group
  have hb' (n : ℤ) : B (n+1) = A n * B n := by
    unfold B A
    rw [hr, hr, zpow_add_one, zpow_add_one]
    group
  have h (n : ℤ) : Commute (B n) (A n) := (hb n).symm.trans (hb' n)
  have ha (n : ℤ) : X * A n * X⁻¹ = A (n+1) := by
    unfold A
    rw [add_comm, zpow_one_add]
    group
  have hs (n : ℤ) : B (n+1) = Y⁻¹ * X * (X * B n * X⁻¹) := by
    unfold B
    rw [add_comm, zpow_one_add, zpow_one_add, sq]
    group
  have h₀ (n : ℤ) : Commute (Y⁻¹ * X) (A (n+1)) := by
    have he := (h n).conj X
    rw [ha] at he
    have hc := (h (n+1)).mul_left he.inv_left
    rwa [hs, mul_inv_cancel_right] at hc
  have hc := (h₀ (j - i - 1)).conj (X ^ i)
  rw [sub_add_cancel] at hc
  have he : X ^ i * A (j - i) * (X ^ i)⁻¹ = A j := by
    unfold A
    rw [zpow_sub]
    group
  rwa [he] at hc

/-- Consequence of the two commuting families, valid in an arbitrary group. -/
theorem orbit_difference_commute (hm : ∀ i j, Commute (M i) (M j))
    (hj : ∀ i, J * M i * J⁻¹ = (X ^ i)⁻¹ * M i) (i j : ℤ) :
    let A := (M 1 * X * (M 1)⁻¹)⁻¹ * X
    Commute (X ^ i * A * (X ^ i)⁻¹) (X ^ j * A * (X ^ j)⁻¹) := by
  apply interval_commute
  intro n
  have h := conjugate_relation hm hj n (-1)
  rw [conjugate_formula hm hj n, conjugate_formula hm hj (-1), zpow_neg_one,
    zpow_neg_one, zpow_neg_one, show (1 - -1 : ℤ) = 2 by decide, zpow_ofNat] at h
  rw [zpow_sub, zpow_one] at h
  apply mul_right_cancel (b := X ^ n * X⁻¹)
  calc
    _ = _ := by
      rw [← mul_assoc, inv_mul_cancel_right, ← h]
      group

end Displacement

namespace Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- Conjugation by inversion is controlled by the image of the identity. -/
theorem inversion_conj_coreStep {g : Perm Q} (hg : g ∈ L.mlt) :
    L.inversion ha * g * (L.inversion ha)⁻¹ = (L.coreStep ha (g L.e))⁻¹ * g := by
  rw [L.inversion_conj ha _ hg, L.coreStep_translations ha, mul_inv_rev, _root_.inv_inv]

theorem orbit_difference_commute (x z : Q) (i j : ℤ) :
    let X := L.coreStep ha x
    let M := (L.left z)⁻¹ * L.right x * L.left z
    let A := (M * X * M⁻¹)⁻¹ * X
    Commute (X ^ i * A * (X ^ i)⁻¹) (X ^ j * A * (X ^ j)⁻¹) := by
  let M (k : ℤ) := (L.left z)⁻¹ * L.right (L.power x k) * L.left z
  have hm (k l : ℤ) : Commute (M k) (M l) := by
    simpa only [M, _root_.inv_inv] using (L.commute_right_power ha x k l).conj (L.left z)⁻¹
  have hj (k : ℤ) : L.inversion ha * M k * (L.inversion ha)⁻¹ =
      (L.coreStep ha x ^ k)⁻¹ * M k := by
    have hk : M k ∈ L.mlt :=
      L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) (L.right_mem _)) (L.left_mem _)
    have he : M k L.e = L.power x k := by
      rw [show M k = (L.left z)⁻¹ * L.right (L.power x k) * L.left z from rfl,
        Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one, Perm.inv_eq_iff_eq]
      rfl
    rw [L.inversion_conj_coreStep ha hk, he, L.coreStep_power ha]
  simpa only [M, L.power_one] using Displacement.orbit_difference_commute hm hj i j

end Loop
end Palomar
