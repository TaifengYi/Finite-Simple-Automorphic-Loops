# Example 2.6, an additional example and the fixed subloop argument

The revised [Example 2.7 and the counterexample following Lemma 6.3](DIHEDRAL.md) have
their own Lean proofs. The eight-element example from the earlier draft is retained
below for comparison.

From the repository root, after `lake build Solution`, run
`python3 scripts/check_index.py --lean` to check all three Lean blocks and
the declarations in the [index](DECLARATIONS.md). Alternatively, save any block as
a separate file and run `lake env lean /path/to/file.lean`. The proof
of Theorem 1.1 is independent of these checks.

## Example 2.6 in the alternating group

The first check of the permutations in the paper uses indices from 0 to 4.
The general calculation only needs two involutions whose product has order
three. It gives the rotation, its conjugate by left translation and the
right translation obtained by composing them. In particular the quotient
$y^{-1}s(y)$ is independent of $y$. Associativity gives the remaining
identities $h_b=1$, $Y=1$, $\alpha_z=1$ and $k_z=1$.

```lean
/-
Copyright 2026 Yi Taifeng. Distributed under the Apache License, Version 2.0.

Example 2.6 and the calculation from Sections 5 to 7.
Run lake env lean /path/to/WorkedExample.lean after lake build Solution.
These lemmas are separate from the proof imported by Solution.
-/
import Palomar.InnerSquare
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

open Equiv Palomar Subgroup
namespace EditorialChecks

section WorkedExample

/-- The calculation in Section 5 works in any group with these relations.
The function u is conjugation by r and X is its conjugate by L_c. -/
theorem group_calculation {G : Type*} [Group G] {b c r : G}
    (hb : b * b = 1) (hc : c * c = 1) (hr : r = b * c)
    (ho : orderOf r = 3) :
    let u := MulAut.conj r
    let X (y : G) := c * u (c * y)
    let s (y : G) := u (X y)
    c * r * c = r⁻¹ ∧ orderOf u = 3 ∧ c * u c = r ∧
    ∀ y : G, b * (c * y * c) * b = u y ∧
      X y = r⁻¹ * y * r⁻¹ ∧ s y = y * r ∧ y⁻¹ * s y = r := by
  have hci := inv_eq_of_mul_eq_one_right hc
  have hbi := inv_eq_of_mul_eq_one_right hb
  have hcr : c * r * c = r⁻¹ := by
    rw [hr, mul_inv_rev, hci, hbi, mul_assoc c, mul_assoc, hc, mul_one]
  have h3 : r ^ 3 = 1 := ho ▸ pow_orderOf_eq_one r
  have he : r⁻¹ * r⁻¹ = r := by
    apply mul_left_cancel (a := r ^ 2)
    rw [show r ^ 2 * (r⁻¹ * r⁻¹) = 1 by rw [sq]; group, ← pow_succ, h3]
  have hne : MulAut.conj r ≠ 1 := by
    intro hh
    have hrc : r * c * r⁻¹ = c := by rw [← MulAut.conj_apply, hh]; rfl
    have hc' : Commute r c := mul_inv_eq_iff_eq_mul.mp hrc
    have hx := hc'.symm.mul_inv_cancel
    rw [hci, hcr] at hx
    have hr1 : r = 1 := he.symm.trans
      ((congrArg (fun a => a * r⁻¹) hx).trans (mul_inv_cancel r))
    rw [hr1, orderOf_one] at ho
    contradiction
  have hoc : orderOf (MulAut.conj r) = 3 := by
    apply orderOf_eq_prime _ hne
    rw [← map_pow, h3, map_one]
  refine ⟨hcr, hoc, ?_, ?_⟩
  · rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc, hcr, he]
  · intro y
    have hx : c * (MulAut.conj r (c * y)) = r⁻¹ * y * r⁻¹ := by
      rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc, ← mul_assoc, hcr]
    have hs : MulAut.conj r (c * (MulAut.conj r (c * y))) = y * r := by
      rw [hx, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, he]
    refine ⟨?_, hx, hs, ?_⟩
    · simp only [MulAut.conj_apply, hr, mul_inv_rev, hci, hbi, mul_assoc]
    · dsimp only
      rw [hs, inv_mul_cancel_left]

/-- The two even permutations displayed in the article.
Lean labels 1,...,5 as 0,...,4. -/
theorem example_permutations :
    let c : Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    let b : Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 4
    let r : Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 3 4
    b * b = 1 ∧ c * c = 1 ∧ r = b * c ∧ orderOf r = 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, orderOf_eq_prime ?_ ?_⟩
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · intro h
    have he := Equiv.congr_fun h (2 : Fin 5)
    revert he
    decide

end WorkedExample

#print axioms example_permutations
#print axioms group_calculation
end EditorialChecks
```

## Additional example on eight elements

Here `Bool` represents the two-element field. The proof checks the finite
identities by kernel reduction. Induction in the multiplication group then
shows that its point stabilizer acts by automorphisms. The fibers of the
projection form an invariant partition. Its identity fiber is a proper
normal subloop of order two. The final theorem collects the conclusions,
including the failure of the translation identity and of injectivity.

```lean
module

public import Palomar.InnerRotation
public import Palomar.Simplicity
public import Palomar.Diamond
public import Mathlib.Data.Fintype.Prod

/-!
# An automorphic loop of order eight

Here Bool models the field with two elements, with XOR for addition and
AND for multiplication. The finite computations below use kernel reduction.
The multiplication group is treated by induction on words in translations.
-/

@[expose] public section

namespace Palomar.OrderEight

open Equiv

abbrev V := Bool × Bool
abbrev Q := V × Bool

def zeroV : V := (false, false)
def e : Q := (zeroV, false)
def c : Q := ((true, false), false)
def w : Q := ((false, true), false)
def d : Q := (zeroV, true)

def plus (a b : V) : V := (a.1 ^^ b.1, a.2 ^^ b.2)
def f (a b : V) : Bool := (a.1 && b.1 && (a.2 ^^ b.2)) ^^ (a.2 && b.2)
def op (x y : Q) : Q := (plus x.1 y.1, (x.2 ^^ y.2) ^^ f x.1 y.1)

/-- Solve for the vector coordinate first and the scalar coordinate second. -/
def solve (x y : Q) : Q :=
  let b := plus x.1 y.1
  (b, (x.2 ^^ y.2) ^^ f x.1 b)

theorem order : Fintype.card Q = 8 := by decide +kernel
theorem unit_left : ∀ x, op e x = x := by decide +kernel
theorem comm : ∀ x y, op x y = op y x := by decide +kernel
theorem solve_op : ∀ x y, solve x (op x y) = y := by decide +kernel
theorem op_solve : ∀ x y, op x (solve x y) = y := by decide +kernel

theorem bij (x : Q) : Function.Bijective (op x) :=
  ⟨(show Function.LeftInverse (solve x) (op x) from solve_op x).injective,
    fun y => ⟨solve x y, op_solve x y⟩⟩

def L : Loop Q where
  e := e
  mul := op
  one_mul := unit_left
  mul_one x := (comm x e).trans (unit_left x)
  left_bijective := bij
  right_bijective x := by
    rw [show (fun y => op y x) = op x from funext (fun y => comm y x)]
    exact bij x

theorem commutative : L.Commutative := comm

theorem right_eq_left (x : Q) : L.right x = L.left x :=
  Perm.ext fun y => comm y x

/-- A shear adds a linear functional of the vector to the scalar. -/
def shear (k : V) (z : Q) : Q := (z.1, z.2 ^^ ((k.1 && z.1.1) ^^ (k.2 && z.1.2)))

def coeff (x y : Q) : V := (y.1.1 && x.1.2, y.1.1 && x.1.1)

theorem associator : ∀ x y z, op x (op y z) = op (op x y) (shear (coeff x y) z) := by
  decide +kernel

theorem leftInner_apply (x y z : Q) : L.leftInner x y z = shear (coeff x y) z := by
  rw [L.leftInner_apply, L.ldiv_eq_iff]
  exact associator x y z

theorem shear_mul : ∀ k x y, shear k (op x y) = op (shear k x) (shear k y) := by
  decide +kernel

theorem shear_comp : ∀ k l x, shear k (shear l x) = shear (plus k l) x := by
  decide +kernel

theorem shear_inv : ∀ k x, shear k (shear k x) = x := by decide +kernel
theorem shear_zero : ∀ x, shear zeroV x = x := by decide +kernel

/-- At any base point y, the action in the coordinates given by L_y and
L_(g y) is a shear. This form is preserved under composition and inversion. -/
def AtPoint (g : Perm Q) : Prop :=
  ∀ y, ∃ k : V, ∀ z, g (op y z) = op (g y) (shear k z)

theorem relative (g : Perm Q) (hg : g ∈ L.mlt) : AtPoint g := by
  refine L.mlt_induction (P := AtPoint) ?_ ?_ ?_ ?_ ?_ hg
  · exact fun x y => ⟨coeff x y, associator x y⟩
  · intro x
    rw [right_eq_left]
    exact fun y => ⟨coeff x y, associator x y⟩
  · intro y
    refine ⟨zeroV, fun z => ?_⟩
    rw [shear_zero]
    rfl
  · intro a b ha hb y
    obtain ⟨k, hk⟩ := ha (b y)
    obtain ⟨l, hl⟩ := hb y
    refine ⟨plus k l, fun z => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, hl, hk, shear_comp]
  · intro a ha y
    obtain ⟨k, hk⟩ := ha (a⁻¹ y)
    refine ⟨k, fun z => ?_⟩
    rw [Perm.inv_eq_iff_eq, hk, shear_inv, Perm.inv_def, Equiv.apply_symm_apply]

theorem form (g : Perm Q) (hg : g ∈ L.mlt) :
    ∃ k : V, ∀ z, g z = op (g e) (shear k z) := by
  obtain ⟨k, hk⟩ := relative g hg e
  exact ⟨k, fun z => by simpa only [unit_left] using hk z⟩

/-- Each shear is already an inner mapping A(x,c), so a single such factor
suffices in the decomposition L_u γ. -/
theorem factorization (g : Perm Q) (hg : g ∈ L.mlt) :
    ∃ x, g = L.left (g e) * L.leftInner x c := by
  obtain ⟨k, hk⟩ := form g hg
  let x : Q := ((k.2, k.1), false)
  have hc : coeff x c = k := by simp [x, coeff, c]
  refine ⟨x, Perm.ext fun z => ?_⟩
  rw [Perm.mul_apply, leftInner_apply, hc]
  exact hk z

theorem automorphic : L.Automorphic := by
  intro g hg he
  change g e = e at he
  obtain ⟨k, hk⟩ := form g hg
  have h (z : Q) : g z = shear k z := by rw [hk z, he, unit_left]
  intro x y
  change g (op x y) = op (g x) (g y)
  rw [h, h, h, shear_mul]

/-- The fibers of projection to the vector coordinate form a block system. -/
def fiber (x y : Q) : Prop := x.1 = y.1

theorem fiber_equivalence : Equivalence fiber :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h j => Eq.trans h j⟩

theorem fiber_invariant : L.Invariant fiber := by
  intro g hg x y h
  obtain ⟨k, hk⟩ := form g hg
  unfold fiber
  rw [hk x, hk y]
  exact congrArg (plus (g e).1) h

theorem not_simple : ¬ L.Simple := by
  intro hs
  rcases hs fiber fiber_equivalence fiber_invariant with hi | hall
  · exact (show e ≠ d by decide) (hi (x := e) (y := d) rfl)
  · exact (show zeroV ≠ (true, false) by decide) (hall e c)

def K : Set Q := {x | fiber e x}

theorem kernel_normal : L.NormalSubloop K :=
  L.normal_class ((L.congruence_iff fiber).mpr ⟨fiber_equivalence, fiber_invariant⟩)

theorem kernel_order : Nat.card K = 2 := by
  let p : K ≃ Bool :=
    { toFun := fun x => x.val.2
      invFun := fun s => ⟨(zeroV, s), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext x.property rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr p, Nat.card_eq_fintype_card]
  decide

/-- Elements of K commute with every element and associate in all three positions. -/
theorem kernel_central (x : Q) (hx : x ∈ K) (y z : Q) :
    L.mul x y = L.mul y x ∧
    L.mul (L.mul x y) z = L.mul x (L.mul y z) ∧
    L.mul (L.mul y x) z = L.mul y (L.mul x z) ∧
    L.mul (L.mul y z) x = L.mul y (L.mul z x) := by
  have h : ∀ s y z, let a := (zeroV, s)
      op (op a y) z = op a (op y z) ∧
      op (op y a) z = op y (op a z) ∧
      op (op y z) a = op y (op z a) := by decide +kernel
  have he : x = (zeroV, x.2) := Prod.ext (Eq.symm hx) rfl
  exact ⟨comm x y, by rw [he]; exact h x.2 y z⟩

theorem f_self : ∀ a, f a a = a.2 := by decide +kernel

theorem inversion_apply (x : Q) :
    L.inversion automorphic x = (x.1, x.2 ^^ x.1.2) := by
  have h : ∀ y : Q, op y (y.1, y.2 ^^ y.1.2) = e := by decide +kernel
  exact L.inv_eq_of_mul_eq (h x)

theorem inversion_ne_one : L.inversion automorphic ≠ 1 := by
  intro h
  have hw := Equiv.congr_fun h w
  rw [inversion_apply, Perm.one_apply] at hw
  exact (show (w.1, w.2 ^^ w.1.2) ≠ w by decide) hw

theorem c_ne_e : c ≠ L.e := by decide
theorem c_mul_c : L.mul c c = L.e := rfl

/-- An involution of the loop need not act by translations of order two. -/
theorem left_sq : L.left c ^ 2 = L.inversion automorphic := by
  apply Perm.ext
  intro x
  rw [sq, Perm.mul_apply, inversion_apply]
  exact (show ∀ z : Q, op c (op c z) = (z.1, z.2 ^^ z.1.2) by decide +kernel) x

theorem right_sq : L.right c ^ 2 = L.inversion automorphic := by
  rw [right_eq_left, left_sq]

theorem failure : L.mul (L.mul c c) w ≠ L.mul c (L.mul c w) := by decide

theorem not_associative : ¬ L.Associative := fun h => failure (h c c w)
theorem not_group : ¬ L.IsGroup := fun h => not_associative (L.isGroup_iff.mp h)

/-- In fact, a displacement adds the second component of x's vector coordinate
to the scalar coordinate of y. -/
theorem displacement_apply (x y : Q) :
    L.coreStep automorphic x y = (y.1, y.2 ^^ x.1.2) := by
  rw [L.coreStep_translations, Perm.mul_apply, ← L.inversion_apply automorphic,
    inversion_apply, right_eq_left]
  have h (u v : Q) : (L.left u)⁻¹ v = solve u v :=
    Perm.inv_eq_iff_eq.mpr (op_solve u v).symm
  rw [h]
  exact (show ∀ u v : Q, op u (solve (u.1, u.2 ^^ u.1.2) v) = (v.1, v.2 ^^ u.1.2)
    by decide +kernel) x y

theorem displacement_c : L.coreStep automorphic c = 1 := by
  rw [L.coreStep_translations, L.inv_eq_of_mul_eq c_mul_c, right_eq_left, mul_inv_cancel]

theorem displacement_not_injective : ¬ Function.Injective (L.coreStep automorphic) :=
  fun h => c_ne_e (h (displacement_c.trans (L.coreStep_e automorphic).symm))

/-- All the conclusions about the example, stated using the project definitions. -/
theorem order_eight :
    Fintype.card Q = 8 ∧ L.Commutative ∧ L.Automorphic ∧ ¬ L.Simple ∧
    L.NormalSubloop K ∧ Nat.card K = 2 ∧ ¬ L.Associative ∧ ¬ L.IsGroup ∧
    c ≠ L.e ∧ L.mul c c = L.e ∧
    L.left c ^ 2 = L.inversion automorphic ∧ L.right c ^ 2 = L.inversion automorphic ∧
    L.inversion automorphic ≠ 1 ∧ L.coreStep automorphic c = 1 ∧
    L.coreStep automorphic L.e = 1 ∧ ¬ Function.Injective (L.coreStep automorphic) :=
  ⟨order, commutative, automorphic, not_simple, kernel_normal, kernel_order, not_associative,
    not_group, c_ne_e, c_mul_c, left_sq, right_sq, inversion_ne_one, displacement_c,
    L.coreStep_e automorphic, displacement_not_injective⟩

#print axioms factorization
#print axioms displacement_apply
#print axioms kernel_central
#print axioms order_eight

end Palomar.OrderEight
```


## Lemma 5.1 via the fixed subloop

The main project proves the normalizer equality by maximality and then identifies
the fixed points. This independent proof follows the new order of the paper.
Every element of the normalizer preserves the common fixed set. This makes that
set a normal subloop, so simplicity and nontriviality of the subgroup force the
set to be the singleton identity. The normalizer must therefore fix the identity.

```lean
/-
Copyright 2026 Yi Taifeng. Distributed under the Apache License, Version 2.0.

Alternative argument for the first two conclusions of Lemma 5.1.
Run lake env lean /path/to/FixedSubloop.lean from the project root.
This independent check is outside the import tree of Solution.
-/
import Palomar.Simplicity
import Palomar.InnerAction

open Equiv Subgroup
namespace EditorialChecks

variable {Q : Type*} (L : Palomar.Loop Q) {N : Subgroup (Perm Q)}

def commonFixed (N : Subgroup (Perm Q)) : Set Q := {x | ∀ n ∈ N, n x = x}

theorem preserves_commonFixed {g : Perm Q}
    (hg : g ∈ normalizer (N : Set (Perm Q))) {x : Q} (hx : x ∈ commonFixed N) :
    g x ∈ commonFixed N := by
  intro n hn
  have h := ((normalizer (N : Set (Perm Q))).inv_mem hg n).mp hn
  rw [inv_inv] at h
  have he := hx _ h
  rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq] at he
  exact he

theorem commonFixed_normal (ha : L.Automorphic) (hn : N ≤ L.inn)
    (hN : L.inn ≤ normalizer (N : Set (Perm Q))) :
    L.NormalSubloop (commonFixed N) := by
  have aut (n : Perm Q) (h : n ∈ N) : L.IsAut n :=
    ha n (L.inn_le_mlt (hn h)) (L.inn_fix (hn h))
  refine ⟨fun _ h => L.inn_fix (hn h), ?_, ?_, ?_, ?_⟩
  · intro x y hx hy n h
    rw [aut _ h x y, hx n h, hy n h]
  · intro x y hx hy n h
    have hc := (L.commute_translations (aut n h) (hx n h)).1
    change (n * (L.left x)⁻¹) y = _
    rw [hc.inv_right.eq, Perm.mul_apply, hy n h]
  · intro x y hx hy n h
    have hc := (L.commute_translations (aut n h) (hy n h)).2
    change (n * (L.right y)⁻¹) x = _
    rw [hc.inv_right.eq, Perm.mul_apply, hx n h]
  · intro g hg he x hx
    exact preserves_commonFixed (hN (L.mem_inn.mpr ⟨hg,he⟩)) hx

theorem fixed_and_normalizer (ha : L.Automorphic) (hs : L.Simple)
    (hn : N ≤ L.inn) (hne : N ≠ ⊥) (hN : L.inn ≤ normalizer (N : Set (Perm Q))) :
    commonFixed N = {L.e} ∧ L.mlt ⊓ normalizer (N : Set (Perm Q)) = L.inn := by
  have hF := commonFixed_normal L ha hn hN
  have he : commonFixed N = {L.e} := by
    rcases L.simple_iff_normal.mp hs _ hF with h | h
    · exact h
    · exfalso
      apply hne
      refine bot_unique fun n hn' => mem_bot.mpr (Perm.ext fun x => ?_)
      have hx : x ∈ commonFixed N := h.symm ▸ Set.mem_univ x
      exact hx n hn'
  refine ⟨he, le_antisymm ?_ (le_inf L.inn_le_mlt hN)⟩
  intro g hg
  have hf := preserves_commonFixed hg.2 hF.one
  rw [he] at hf
  exact L.mem_inn.mpr ⟨hg.1, hf⟩

#print axioms fixed_and_normalizer
end EditorialChecks
```
