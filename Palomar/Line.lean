module

public import Palomar.Minority
import Mathlib.Tactic.Group

/-!
# The involution of a binary line

For the elementary abelian law `◇`, an unordered triple `a,b,a ◇ b` gives an
inner mapping. The same mapping sends each of the three points to the product
of the other two. Degenerate triples are allowed.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:70 " ╲ " => L.ldiv
local infixl:68 " ◇ " => L.diamond
local notation "S" => L.edge

/-- The inner mapping of the binary line through `a,b`. -/
noncomputable def line (a b : Q) : Perm Q := L.leftInner a b * (L.leftInner b a)⁻¹

local notation "P" => L.line

theorem line_mem (a b : Q) : P a b ∈ L.mlt :=
  L.mlt.mul_mem (L.leftInner_mem _ _) (L.mlt.inv_mem (L.leftInner_mem _ _))

@[simp] theorem line_base (a b : Q) : P a b L.e = L.e := by
  have he : (L.leftInner b a)⁻¹ L.e = L.e :=
    Perm.inv_eq_iff_eq.mpr (L.leftInner_base b a).symm
  rw [line, Perm.mul_apply, he, L.leftInner_base]

theorem line_aut (ha : L.Automorphic) (a b : Q) : L.IsAut (P a b) :=
  ha _ (L.line_mem a b) (L.line_base a b)

section ExponentTwo

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

include ha ht

theorem line_sq (a b : Q) : P a b ^ 2 = 1 := L.leftInner_commutator_sq ha ht a b

theorem line_involutive (a b c : Q) : P a b (P a b c) = c :=
  Equiv.congr_fun (show P a b * P a b = 1 by rw [← sq, L.line_sq ha ht]) c

theorem line_comm (a b : Q) : P a b = P b a := by
  have h := L.line_sq ha ht a b
  rw [sq, ← eq_inv_iff_mul_eq_one] at h
  exact h.trans (by rw [line, line, mul_inv_rev, _root_.inv_inv])

theorem edge_eq_left_line (a b : Q) : S a b = L.left (a ⋆ b) * P a b := by
  have hc : ⁅L.left a, S a b⁆ = ⁅L.left a, L.left b⁆ := by
    rw [L.edge_comm ha ht a b]
    simpa only [edge_e] using (L.edge_commutator_move_right ha ht L.e b a).symm
  have hd : L.left a * S a b * (L.left a)⁻¹ = L.left (a ⋆ b) := by
    rw [L.edge_conj ha (L.left_mem _), left_apply, ht, left_apply, L.edge_e]
  rw [commutatorElement_def, hd] at hc
  have hi := L.left_commutator_sq ha ht a b
  rw [sq, ← eq_inv_iff_mul_eq_one] at hi
  calc
    S a b = ⁅L.left a, L.left b⁆ * L.left (a ⋆ b) := by
      rw [hi, ← hc, mul_inv_rev, _root_.inv_inv, mul_assoc, inv_mul_cancel, _root_.mul_one]
    _ = _ := by
      rw [line, leftInner, leftInner, L.commutative_of_exponent_two ha ht b a,
        commutatorElement_def]
      group

/-- The preimage of the loop identity under an edge is its diamond difference. -/
theorem edge_diamond (a b : Q) : S a b (a ◇ b) = L.e := by
  rw [L.edge_eq_left_line ha ht, Perm.mul_apply, line, Perm.mul_apply, L.diamond_comm ha ht,
    L.diamond_eq_inner ha ht, Perm.inv_def, Equiv.symm_apply_apply, leftInner_apply, L.mul_ldiv,
    left_apply, L.mul_ldiv, ht]

theorem line_diamond (a b : Q) : P a b (a ◇ b) = a ⋆ b := by
  apply L.left_cancel (x := a ⋆ b)
  rw [ht]
  simpa only [L.edge_eq_left_line ha ht, Perm.mul_apply, left_apply] using L.edge_diamond ha ht a b

theorem edge_eq_line_left (a b : Q) : S a b = P a b * L.left (a ◇ b) := by
  ext t
  rw [L.edge_eq_left_line ha ht, Perm.mul_apply, Perm.mul_apply, left_apply, left_apply,
    L.line_aut ha, L.line_diamond ha ht]

theorem line_eq_edge_commutator (a b : Q) : P a b = ⁅S a (a ◇ b), S a b⁆ := by
  have h : S a (a ◇ b) b = L.e := by
    rw [L.edge_flip ha ht, L.edge_diamond ha ht]
  rw [commutatorElement_def, L.edge_conj ha (L.edge_mem _ _), L.edge_apply_left, h,
    L.edge_e_right ht, L.edge_eq_line_left ha ht, mul_inv_rev, mul_inv_cancel_left,
    eq_inv_iff_mul_eq_one, ← sq, L.line_sq ha ht]

theorem line_move (a b : Q) : P a b = P a (a ◇ b) := by
  rw [L.line_eq_edge_commutator ha ht, L.line_eq_edge_commutator ha ht,
    L.diamond_involutive ha ht, L.edge_commutator_symm ha ht]

theorem line_apply_left (a b : Q) : P a b a = b ⋆ (a ◇ b) := by
  rw [L.line_comm ha ht, L.line_move ha ht b a, L.diamond_comm ha ht a b]
  simpa only [L.diamond_involutive ha ht b a] using L.line_diamond ha ht b (b ◇ a)

theorem line_apply_right (a b : Q) : P a b b = a ⋆ (a ◇ b) := by
  rw [L.line_comm ha ht, L.line_apply_left ha ht, L.diamond_comm ha ht b a]

end ExponentTwo
end Palomar.Loop
