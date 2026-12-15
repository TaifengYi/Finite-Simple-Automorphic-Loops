module

public import Palomar.DiamondAction
public import Palomar.InnerAction
public import Palomar.Line
public import Palomar.SimpleAction
public import Mathlib.GroupTheory.Sylow

/-!
# The action on binary lines

The line construction is equivariant under the inner mapping group.
The formula for conjugating an involutory translation by an inverse
translation introduces the involution of a binary line.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:68 " ◇ " => L.diamond
local notation "P" => L.line
local notation "T" => L.left

theorem commute_left_of_fixed {g : Perm Q} (hg : L.IsAut g) {r : Q} (h : g r = r) :
    Commute g (T r) := by
  change g * T r = T r * g
  rw [← mul_inv_eq_iff_eq_mul, hg.conj_left, h]

theorem left_sq_conj {g : Perm Q} (hg : L.IsAut g) {r : Q} (hr : T r * T r = 1) :
    T (g r) * T (g r) = 1 := by
  rw [← hg.conj_left, ← MulAut.conj_apply, ← map_mul, hr, map_one]

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)
include ha ht

theorem line_fixed_left_iff (x y : Q) : P x y x = x ↔ T x (T x y) = y := by
  rw [L.line_apply_left ha ht, L.diamond_comm ha ht, diamond, L.mul_ldiv,
    L.ldiv_eq_iff, L.commutative_of_exponent_two ha ht y x,
    L.commutative_of_exponent_two ha ht (x ⋆ y) x, eq_comm]
  rfl

theorem line_fixed_left {x : Q} (hx : T x * T x = 1) (y : Q) : P x y x = x :=
  (L.line_fixed_left_iff ha ht x y).mpr (Equiv.congr_fun hx y)

theorem line_conj {g : Perm Q} (hg : g ∈ L.inn) (x y : Q) :
    g * P x y * g⁻¹ = P (g x) (g y) := by
  have hm := L.inn_le_mlt hg
  have hg' := ha g hm (L.inn_fix hg)
  have h := L.edge_conj ha hm x y
  rw [L.edge_eq_left_line ha ht, L.edge_eq_left_line ha ht (g x) (g y),
    ← MulAut.conj_apply, map_mul, MulAut.conj_apply, hg'.conj_left, hg'] at h
  exact mul_left_cancel h

theorem line_of_left_sq {s : Q} (hs : T s * T s = 1) (y : Q) :
    (T y)⁻¹ * T s * T y = T s * P s (s ⋆ y) := by
  have hi : (T s)⁻¹ = T s := inv_eq_of_mul_eq_one_right hs
  have hsy : s ⋆ (s ⋆ y) = y := Equiv.congr_fun hs y
  have h := L.edge_eq_left_line ha ht s (s ⋆ y)
  rw [edge, L.ldiv_mul, hi, hsy] at h
  have hc := L.commute_left_of_fixed (L.line_aut ha _ _) (L.line_fixed_left ha ht hs (s ⋆ y))
  rw [← hc.eq, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h,
    mul_assoc _ (T s) (T s), hs, _root_.mul_one]

/-- A Sylow subgroup of the point stabilizer fixes a second point. -/
theorem exists_sylow_fixed [Finite Q] [Nontrivial Q] (R : Sylow 2 L.inn) :
    ∃ x : Q, x ≠ L.e ∧ ∀ g ∈ R, g.val x = x := by
  have h0 : 1 < Nat.card Q := Finite.one_lt_card
  have hd : 2 ∣ Nat.card Q := by
    obtain ⟨n, hn⟩ := L.card_power_two_of_exponent_two ha ht
    cases n with
    | zero => simp [hn] at h0
    | succ n => rw [hn, pow_succ]; exact dvd_mul_left _ _
  have he : L.e ∈ MulAction.fixedPoints R Q := fun r => L.inn_fix r.val.property
  obtain ⟨x, hx, hne⟩ := R.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q hd he
  exact ⟨x, Ne.symm hne, fun g hg => hx ⟨g, hg⟩⟩

end Palomar.Loop
