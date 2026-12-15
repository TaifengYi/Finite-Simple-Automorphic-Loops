module

public import Palomar.Inversion
public import Mathlib.Algebra.Group.Commute.Basic

/-!
# Powers in automorphic loops

These identities are [19, Propositions 2.2 and 2.3]. We derive them from the
stabilizer definition, using the transport method of [32, Proposition 1.3].
No restrictions on cardinality or simplicity are needed.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q)

/-- Integer powers, provisionally defined by iterating a left translation. -/
noncomputable def power (x : Q) (n : ℤ) : Q := (L.left x ^ n) L.e

@[simp] theorem power_zero (x : Q) : L.power x 0 = L.e := by simp [power]

@[simp] theorem power_one (x : Q) : L.power x 1 = x := by simp [power]

@[simp] theorem power_neg_one (x : Q) : L.power x (-1) = L.inv x := by
  rw [power, zpow_neg_one]
  rfl

theorem power_one_add (x : Q) (n : ℤ) :
    L.power x (1 + n) = L.mul x (L.power x n) := by
  rw [power, zpow_one_add]
  rfl

variable (ha : L.Automorphic)

include ha

/-- Agreement at the identity and at one point gives agreement along all powers. -/
theorem transport_power {p q : Perm Q} (hp : p ∈ L.mlt) (hq : q ∈ L.mlt)
    (he : p L.e = q L.e) {x : Q} (hx : p x = q x) (n : ℤ) :
    p (L.power x n) = q (L.power x n) := by
  have hc := (L.commute_translations (L.relative_isAut ha hp hq he)
    (x := x) (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact hx)).1
  have hfix : (q⁻¹ * p) L.e = L.e := Perm.inv_eq_iff_eq.mpr he
  have h := Equiv.congr_fun (hc.zpow_right n).eq L.e
  rw [Perm.mul_apply, Perm.mul_apply ((L.left x) ^ n), hfix, Perm.mul_apply,
    Perm.inv_eq_iff_eq] at h
  exact h

theorem commute_left_right (x : Q) : Commute (L.left x) (L.right x) :=
  Perm.commute_iff_functionCommute.mpr fun y => (L.flexible ha x y).symm

/-- Power-associativity. The integer powers of any element multiply as in a group. -/
theorem power_add (x : Q) (m n : ℤ) :
    L.power x (m + n) = L.mul (L.power x m) (L.power x n) := by
  have hx : (L.left x ^ m) x = L.left (L.power x m) x := by
    have h := Equiv.congr_fun ((L.commute_left_right ha x).zpow_left m).eq L.e
    rw [Perm.mul_apply, Perm.mul_apply, right_apply, L.one_mul] at h
    exact h
  rw [power, zpow_add, Perm.mul_apply]
  exact L.transport_power ha (L.mlt.zpow_mem (L.left_mem x) m) (L.left_mem _)
    (L.mul_one (L.power x m)).symm hx n

theorem power_mul (x : Q) (m n : ℤ) :
    L.power x (m * n) = L.power (L.power x m) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.mul_add, Int.mul_one, L.power_add ha, ih, L.power_add ha (L.power x m),
      L.power_one]
  | pred i ih =>
    apply L.right_cancel (z := L.power x m)
    rw [Int.mul_sub, Int.mul_one, ← L.power_add ha, sub_add_cancel, ih]
    simpa only [sub_add_cancel, L.power_one] using
      L.power_add ha (L.power x m) (-↑i - 1) 1

theorem power_neg (x : Q) (n : ℤ) : L.power x (-n) = L.inv (L.power x n) := by
  symm
  apply L.inv_eq_of_mul_eq
  rw [← L.power_add ha, add_neg_cancel, L.power_zero]

theorem powers_associate (x : Q) (i j k : ℤ) :
    L.mul (L.mul (L.power x i) (L.power x j)) (L.power x k) =
      L.mul (L.power x i) (L.mul (L.power x j) (L.power x k)) := by
  simp only [← L.power_add ha, add_assoc]

/-- Generalized flexibility, with independent powers on the two sides. -/
theorem flexible_power (x y : Q) (i j : ℤ) :
    L.mul (L.power x i) (L.mul y (L.power x j)) =
      L.mul (L.mul (L.power x i) y) (L.power x j) := by
  have h : L.mul x (L.mul y (L.power x j)) = L.mul (L.mul x y) (L.power x j) :=
    L.transport_power ha (L.mlt.mul_mem (L.left_mem x) (L.left_mem y))
      (L.left_mem (L.mul x y)) (by simp) (x := x) (L.flexible ha x y).symm j
  exact L.transport_power ha (L.right_mem (L.mul y (L.power x j)))
    (L.mlt.mul_mem (L.right_mem (L.power x j)) (L.right_mem y)) (by simp) (x := x) h i

theorem commute_left_right_power (x : Q) (i j : ℤ) :
    Commute (L.left (L.power x i)) (L.right (L.power x j)) :=
  Perm.commute_iff_functionCommute.mpr fun y => L.flexible_power ha x y i j

theorem commute_left_power (x : Q) (i j : ℤ) :
    Commute (L.left (L.power x i)) (L.left (L.power x j)) := by
  apply Perm.commute_iff_functionCommute.mpr
  intro y
  have h : L.mul x (L.mul (L.power x i) y) = L.mul (L.power x i) (L.mul x y) :=
    L.transport_power ha (L.mlt.mul_mem (L.left_mem x) (L.right_mem y))
      (L.right_mem (L.mul x y)) (by simp) (x := x) rfl i
  exact L.transport_power ha (L.mlt.mul_mem (L.left_mem (L.power x i)) (L.right_mem y))
    (L.right_mem (L.mul (L.power x i) y)) (by simp) (x := x) h.symm j

theorem commute_right_power (x : Q) (i j : ℤ) :
    Commute (L.right (L.power x i)) (L.right (L.power x j)) := by
  apply Perm.commute_iff_functionCommute.mpr
  intro y
  have h : L.mul (L.mul y (L.power x i)) x = L.mul (L.mul y x) (L.power x i) :=
    L.transport_power ha (L.mlt.mul_mem (L.right_mem x) (L.left_mem y))
      (L.left_mem (L.mul y x)) (by simp) (x := x) rfl i
  exact L.transport_power ha (L.mlt.mul_mem (L.right_mem (L.power x i)) (L.left_mem y))
    (L.left_mem (L.mul y (L.power x i))) (by simp) (x := x) h.symm j

end Palomar.Loop
