module

public import Palomar.Diamond
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# The symmetric ternary operation of an automorphic loop of exponent two

Moving the identity to `a` by a multiplication-group element transports the loop
multiplication to a law with identity `a`. This law depends only on `a`, since the
original loop is automorphic. In exponent two its value on `b,c` is symmetric
in all three arguments. The commutators of any two of the permutations attached
to the edges of a triangle therefore agree, regardless of the order, and have
square one.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:70 " ╲ " => L.ldiv

/-- Left translation by `b` in the multiplication transported to identity `a`. -/
noncomputable def edge (a b : Q) : Perm Q :=
  L.left a * L.left (a ╲ b) * (L.left a)⁻¹

local notation "S" => L.edge

theorem edge_apply (a b c : Q) : S a b c = a ⋆ ((a ╲ b) ⋆ (a ╲ c)) := rfl

theorem edge_mem (a b : Q) : S a b ∈ L.mlt :=
  L.mlt.mul_mem (L.mlt.mul_mem (L.left_mem _) (L.left_mem _)) (L.mlt.inv_mem (L.left_mem _))

@[simp] theorem edge_e (b : Q) : S L.e b = L.left b := by
  have h : L.e ╲ b = b := L.ldiv_eq_iff.mpr (L.one_mul b).symm
  simp [edge, h]

@[simp] theorem edge_self (a : Q) : S a a = 1 := by
  have h : a ╲ a = L.e := L.ldiv_eq_iff.mpr (L.mul_one a).symm
  simp [edge, h]

@[simp] theorem edge_apply_left (a b : Q) : S a b a = b := by
  rw [edge_apply, show a ╲ a = L.e from L.ldiv_eq_iff.mpr (L.mul_one a).symm,
    L.mul_one, L.mul_ldiv]

theorem map_edge (ha : L.Automorphic) {g : Perm Q} (hg : g ∈ L.mlt) (a b c : Q) :
    g (S a b c) = S (g a) (g b) (g c) := by
  exact L.transport_mul ha (L.mlt.mul_mem hg (L.left_mem a)) (L.left_mem (g a))
    (by simp) (x := a ╲ b) (z := g a ╲ g b) (y := a ╲ c) (w := g a ╲ g c)
    (by simp) (by simp)

theorem edge_conj (ha : L.Automorphic) {g : Perm Q} (hg : g ∈ L.mlt) (a b : Q) :
    g * S a b * g⁻¹ = S (g a) (g b) := by
  ext c
  rw [Perm.mul_apply, Perm.mul_apply, L.map_edge ha hg, Perm.inv_def, Equiv.apply_symm_apply]

section ExponentTwo
variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

include ha ht

omit ha in
@[simp] theorem edge_e_right (a : Q) : S a L.e = L.left a := by
  rw [edge, show a ╲ L.e = a from L.ldiv_eq_iff.mpr (ht a).symm, mul_inv_cancel_right]

/-- Independence of the order of the endpoints in exponent two. -/
theorem edge_comm (a b : Q) : S a b = S b a := by
  have h := L.edge_conj ha (L.left_mem a) (a ╲ b) L.e
  rw [L.edge_e_right ht, left_apply, L.mul_ldiv, left_apply, L.mul_one] at h
  exact h

theorem edge_flip (a b c : Q) : S a b c = S a c b := by
  rw [edge_apply, edge_apply, L.commutative_of_exponent_two ha ht (a ╲ b) (a ╲ c)]

theorem edge_rotate (a b c : Q) : S a b c = S b c a := by
  rw [L.edge_comm ha ht a b, L.edge_flip ha ht]

theorem edge_apply_e (a b : Q) : S a b L.e = a ⋆ b := by
  rw [L.edge_flip ha ht, L.edge_e_right ht, left_apply]

theorem edge_apply_right (a b : Q) : S a b b = a := by
  rw [L.edge_comm ha ht, edge_apply_left]

/-- Either of the other two edges conjugates a given edge in the same way. -/
theorem edge_commutator_move (a b c : Q) : ⁅S a b, S a c⁆ = ⁅S b c, S a c⁆ := by
  rw [commutatorElement_def, commutatorElement_def,
    L.edge_conj ha (L.edge_mem _ _), L.edge_conj ha (L.edge_mem b c), L.edge_apply_left,
    L.edge_apply_right ha ht b c, L.edge_rotate ha ht a b c, L.edge_comm ha ht b (S b c a)]

theorem edge_commutator_move_right (a b c : Q) : ⁅S a c, S a b⁆ = ⁅S a c, S b c⁆ := by
  rw [← commutatorElement_inv, ← commutatorElement_inv (S b c), L.edge_commutator_move ha ht]

theorem edge_commutator_symm (a b c : Q) : ⁅S a b, S a c⁆ = ⁅S a c, S a b⁆ := by
  calc
    _ = ⁅S b c, S a c⁆ := L.edge_commutator_move ha ht a b c
    _ = ⁅S b c, S a b⁆ := by
      rw [L.edge_comm ha ht b c, L.edge_comm ha ht a c,
        L.edge_commutator_move_right ha ht c a b]
    _ = ⁅S a c, S a b⁆ := by
      rw [L.edge_comm ha ht b c, L.edge_commutator_move ha ht a c b]

theorem edge_commutator_sq (a b c : Q) : ⁅S a b, S a c⁆ ^ 2 = 1 := by
  rw [sq, ← eq_inv_iff_mul_eq_one, commutatorElement_inv, L.edge_commutator_symm ha ht]

theorem left_commutator_sq (a b : Q) : ⁅L.left a, L.left b⁆ ^ 2 = 1 := by
  simpa only [edge_e] using L.edge_commutator_sq ha ht L.e a b

theorem leftInner_commutator_sq (a b : Q) :
    (L.leftInner a b * (L.leftInner b a)⁻¹) ^ 2 = 1 := by
  have h : L.leftInner a b * (L.leftInner b a)⁻¹ =
      MulAut.conj (L.left (a ⋆ b))⁻¹ ⁅L.left a, L.left b⁆ := by
    rw [leftInner, leftInner, L.commutative_of_exponent_two ha ht b a, MulAut.conj_apply,
      commutatorElement_def]
    group
  rw [h, ← map_pow, L.left_commutator_sq ha ht, map_one]

end ExponentTwo
end Palomar.Loop
