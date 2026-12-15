module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Loops and their multiplication groups -/

@[expose] public section

namespace Palomar

open Equiv

universe u

/-- A loop specified by its identity, operation and the two unique solvability laws. -/
structure Loop (Q : Type u) where
  e : Q
  mul : Q → Q → Q
  one_mul : ∀ x, mul e x = x
  mul_one : ∀ x, mul x e = x
  left_bijective : ∀ x, Function.Bijective (mul x)
  right_bijective : ∀ x, Function.Bijective (fun y => mul y x)

namespace Loop

variable {Q : Type u} (L : Loop Q)

attribute [simp] one_mul mul_one

noncomputable def left (x : Q) : Perm Q := Equiv.ofBijective _ (L.left_bijective x)
noncomputable def right (x : Q) : Perm Q := Equiv.ofBijective _ (L.right_bijective x)

@[simp] theorem left_apply (x y : Q) : L.left x y = L.mul x y := rfl
@[simp] theorem right_apply (x y : Q) : L.right x y = L.mul y x := rfl

noncomputable def mlt : Subgroup (Perm Q) :=
  Subgroup.closure (Set.range L.left ∪ Set.range L.right)

def IsAut (g : Perm Q) : Prop := ∀ x y, g (L.mul x y) = L.mul (g x) (g y)

def Automorphic : Prop := ∀ g ∈ L.mlt, g L.e = L.e → L.IsAut g

def Associative : Prop := ∀ x y z, L.mul (L.mul x y) z = L.mul x (L.mul y z)

def Commutative : Prop := ∀ x y, L.mul x y = L.mul y x

def Invariant (r : Q → Q → Prop) : Prop :=
  ∀ g ∈ L.mlt, ∀ ⦃x y⦄, r x y → r (g x) (g y)

def Simple : Prop := ∀ r : Q → Q → Prop, Equivalence r → L.Invariant r →
  (∀ ⦃x y⦄, r x y → x = y) ∨ ∀ x y, r x y

theorem left_mem (x : Q) : L.left x ∈ L.mlt :=
  Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
theorem right_mem (x : Q) : L.right x ∈ L.mlt :=
  Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)

@[simp] theorem left_e : L.left L.e = 1 := by ext; simp
@[simp] theorem right_e : L.right L.e = 1 := by ext; simp

theorem left_cancel {x y z : Q} (h : L.mul x y = L.mul x z) : y = z :=
  (L.left_bijective x).1 h

theorem right_cancel {x y z : Q} (h : L.mul x z = L.mul y z) : x = y :=
  (L.right_bijective z).1 h

theorem transitive (x y : Q) : ∃ g ∈ L.mlt, g x = y := by
  obtain ⟨a, ha⟩ := (L.right_bijective x).2 y
  exact ⟨L.left a, L.left_mem _, ha⟩

/-- Induction on the words in the translations, with a nondependent motive. -/
theorem mlt_induction {P : Perm Q → Prop}
    (hl : ∀ x, P (L.left x)) (hr : ∀ x, P (L.right x)) (ho : P 1)
    (hm : ∀ a b, P a → P b → P (a * b)) (hi : ∀ a, P a → P a⁻¹)
    {g : Perm Q} (hg : g ∈ L.mlt) : P g := by
  refine Subgroup.closure_induction (p := fun a _ => P a) ?_ ho
    (fun a b _ _ => hm a b) (fun a _ => hi a) hg
  rintro a (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact hl _
  · exact hr _

theorem isAut_fixes {g : Perm Q} (ha : L.IsAut g) : g L.e = L.e :=
  L.right_cancel (z := g L.e) (by rw [← ha, L.one_mul, L.one_mul])

/-- Lemma 2, for both translations. -/
theorem commute_translations {g : Perm Q} (ha : L.IsAut g) {x : Q} (hx : g x = x) :
    Commute g (L.left x) ∧ Commute g (L.right x) := by
  constructor
  · show g * L.left x = L.left x * g
    ext y
    simp [ha x y, hx]
  · show g * L.right x = L.right x * g
    ext y
    simp [ha y x, hx]

/-- Equation (1). The witnessing permutation is fixed independently of the test point. -/
theorem displacement_left (r : Q → Q → Prop) (hr : L.Invariant r)
    {a b : Q} (hab : r a b) (z : Q) : r z ((L.left b * (L.left a)⁻¹) z) := by
  obtain ⟨y, rfl⟩ := (L.left a).surjective z
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
  exact hr _ (L.right_mem y) hab

theorem displacement_right (r : Q → Q → Prop) (hr : L.Invariant r)
    {a b : Q} (hab : r a b) (z : Q) : r z ((L.right b * (L.right a)⁻¹) z) := by
  obtain ⟨y, rfl⟩ := (L.right a).surjective z
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
  exact hr _ (L.left_mem y) hab

theorem displacement (r : Q → Q → Prop) (hr : L.Invariant r)
    {a b : Q} (hab : r a b) : ∃ g ∈ L.mlt, ∀ z, r z (g z) :=
  ⟨_, L.mlt.mul_mem (L.left_mem b) (L.mlt.inv_mem (L.left_mem a)),
    L.displacement_left r hr hab⟩

end Loop
end Palomar
