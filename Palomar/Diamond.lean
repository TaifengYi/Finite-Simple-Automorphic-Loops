module

public import Palomar.Inversion
public import Mathlib.GroupTheory.PGroup

/-!
# An elementary abelian law on an automorphic loop of exponent two

We follow Jedlička, Kinyon and Vojtěchovský, *The structure of commutative
automorphic loops*, §6 (arXiv:0810.1065). Composition here is right to left.
We keep the original loop and its auxiliary law distinct throughout. No
associativity of the original multiplication follows from this construction alone.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q)

/-- Left division in a loop. -/
noncomputable def ldiv (x y : Q) : Q := (L.left x).symm y

local infixl:70 " ⋆ " => L.mul
local infixl:70 " ╲ " => L.ldiv

@[simp] theorem mul_ldiv (x y : Q) : x ⋆ (x ╲ y) = y := (L.left x).apply_symm_apply y
@[simp] theorem ldiv_mul (x y : Q) : x ╲ (x ⋆ y) = y := (L.left x).symm_apply_apply y

theorem ldiv_eq_iff {x y z : Q} : x ╲ y = z ↔ y = x ⋆ z :=
  (L.left x).symm_apply_eq

theorem map_ldiv {g : Perm Q} (hg : L.IsAut g) (x y : Q) :
    g (x ╲ y) = g x ╲ g y := by
  apply L.left_cancel (x := g x)
  rw [← hg, L.mul_ldiv, L.mul_ldiv]

/-- The law denoted by a diamond in the exponent-two construction. -/
noncomputable def diamond (x y : Q) : Q := x ╲ ((x ⋆ y) ╲ x)

local infixl:68 " ◇ " => L.diamond

theorem map_diamond {g : Perm Q} (hg : L.IsAut g) (x y : Q) :
    g (x ◇ y) = g x ◇ g y := by
  rw [diamond, L.map_ldiv hg, L.map_ldiv hg, hg, diamond]

/-- Inner mapping with the left translation by `x` applied second. -/
noncomputable def leftInner (x y : Q) : Perm Q :=
  (L.left (x ⋆ y))⁻¹ * (L.left x * L.left y)

local notation "A" => L.leftInner

theorem leftInner_apply (x y z : Q) : A x y z = (x ⋆ y) ╲ (x ⋆ (y ⋆ z)) := rfl

theorem leftInner_mem (x y : Q) : A x y ∈ L.mlt :=
  L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _))
    (L.mlt.mul_mem (L.left_mem _) (L.left_mem _))

@[simp] theorem leftInner_base (x y : Q) : A x y L.e = L.e := by
  rw [leftInner_apply, L.mul_one, L.ldiv_eq_iff, L.mul_one]

theorem leftInner_aut (ha : L.Automorphic) (x y : Q) : L.IsAut (A x y) :=
  ha _ (L.leftInner_mem x y) (L.leftInner_base x y)

theorem leftInner_fixes (ha : L.Automorphic) (x y : Q) : A x y x = x := by
  rw [leftInner_apply, L.ldiv_eq_iff, L.flexible ha]

section ExponentTwo
variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

include ha ht

theorem commutative_of_exponent_two : L.Commutative :=
  L.commutative_of_inversion_mem ha (by
    rw [(L.inversion_eq_one_iff ha).mpr ht]; exact L.mlt.one_mem)

private theorem exchangeDiv (x y : Q) : (x ╲ y) ╲ y = x := by
  rw [L.ldiv_eq_iff, L.commutative_of_exponent_two ha ht, L.mul_ldiv]

omit ha in
private theorem inner_image (x y : Q) : A x y y = (x ⋆ y) ╲ x := by
  rw [leftInner_apply, ht, L.mul_one]

omit ha in
private theorem inner_exchange (x y : Q) : A x y (y ╲ x) = x ⋆ y := by
  rw [leftInner_apply, L.mul_ldiv, ht, L.ldiv_eq_iff, ht]

/-- Alternative formulas for the same inner mapping, [JKV, (2.9), (2.10)]. -/
private theorem inner_expand (x y z : Q) :
    A x y z = x ⋆ (y ⋆ ((y ╲ x) ╲ z)) := by
  have h := L.leftInner_aut ha x y (y ╲ x) ((y ╲ x) ╲ z)
  rw [L.mul_ldiv, L.inner_exchange ht, L.leftInner_apply x y ((y ╲ x) ╲ z),
    L.mul_ldiv] at h
  exact h

private theorem inner_expand' (x y z : Q) :
    A x y z = y ⋆ ((y ╲ x) ╲ (x ⋆ z)) := by
  have h := L.inner_expand ha ht x y (x ⋆ z)
  rw [L.leftInner_aut ha x y, L.leftInner_fixes ha] at h
  exact L.left_cancel h

private theorem inner_move (x y z : Q) : A x y z = A x ((x ⋆ y) ╲ x) z := by
  obtain ⟨v, rfl⟩ := (A x y).surjective z
  conv_lhs =>
    enter [2]
    rw [leftInner_apply]
  rw [L.map_ldiv (L.leftInner_aut ha x y)]
  rw [L.leftInner_aut ha x y, L.leftInner_aut ha x y, L.leftInner_aut ha x y,
    L.leftInner_fixes ha, L.inner_image ht]
  rfl

private theorem inner_slide (x y z : Q) : A x (x ╲ y) z = A x (y ╲ x) z := by
  simpa only [L.mul_ldiv] using L.inner_move ha ht x (x ╲ y) z

private theorem quotient_slide (x y z : Q) :
    y ⋆ ((y ╲ x) ╲ z) = ((x ⋆ y) ╲ x) ⋆ ((x ⋆ y) ╲ z) := by
  have h := L.inner_move ha ht x y z
  rw [L.inner_expand ha ht, L.inner_expand ha ht x ((x ⋆ y) ╲ x),
    L.exchangeDiv ha ht] at h
  exact L.left_cancel h

/-- The symmetric form of the diamond operation. -/
theorem diamond_eq (x y : Q) :
    x ◇ y = ((x ⋆ y) ╲ x) ⋆ ((x ⋆ y) ╲ y) := by
  have h := L.leftInner_aut ha x y y (y ╲ (x ╲ y))
  rw [L.mul_ldiv, L.map_ldiv (L.leftInner_aut ha x y), L.leftInner_fixes ha,
    L.inner_image ht, L.leftInner_apply x y (y ╲ (x ╲ y)), L.mul_ldiv, L.mul_ldiv] at h
  exact h

theorem diamond_comm (x y : Q) : x ◇ y = y ◇ x := by
  rw [L.diamond_eq ha ht, L.diamond_eq ha ht y x,
    L.commutative_of_exponent_two ha ht y x, L.commutative_of_exponent_two ha ht]

theorem diamond_involutive (x y : Q) : x ◇ (x ◇ y) = y := by
  rw [diamond, diamond, L.mul_ldiv, L.exchangeDiv ha ht, L.ldiv_mul]

theorem diamond_mul (x y : Q) : x ◇ (x ⋆ y) = x ⋆ (y ╲ x) := by
  have h := L.map_ldiv (L.leftInner_aut ha x x) y x
  have hx (z : Q) : A x x z = x ⋆ (x ⋆ z) := by
    rw [leftInner_apply, ht, L.ldiv_eq_iff, L.one_mul]
  rw [L.leftInner_fixes ha, hx, hx] at h
  exact L.ldiv_eq_iff.mpr h.symm

/-- First calculation in [JKV, Lemma 6.6]. The composite of three translations
fixes the identity, so division by its value on a point is transported as well. -/
private theorem inner_pair (a b w : Q) :
    A (a ⋆ b) (a ⋆ w) (A a w b) = (a ⋆ b) ⋆ a := by
  let c := a ⋆ b
  let h := L.left c * (L.left a * L.left b)
  have hh : L.IsAut h := by
    apply ha _ (L.mlt.mul_mem (L.left_mem c) (L.mlt.mul_mem (L.left_mem a) (L.left_mem b)))
    change c ⋆ (a ⋆ (b ⋆ L.e)) = L.e
    rw [L.mul_one]
    exact ht c
  have hw : h (b ╲ w) = c ⋆ (a ⋆ w) := by
    change c ⋆ (a ⋆ (b ⋆ (b ╲ w))) = _
    rw [L.mul_ldiv]
  have hb : h b = c ⋆ a := by
    change c ⋆ (a ⋆ (b ⋆ b)) = _
    rw [ht, L.mul_one]
  rw [leftInner_apply, leftInner_apply, L.mul_ldiv,
    L.commutative_of_exponent_two ha ht w b, L.ldiv_eq_iff]
  change h w = (c ⋆ (a ⋆ w)) ⋆ (c ⋆ a)
  rw [← hw, ← hb, ← hh, L.commutative_of_exponent_two ha ht (b ╲ w), L.mul_ldiv]

private theorem diamond_inner_raw (a b w : Q) :
    (a ⋆ b) ◇ (A a w b) = ((a ⋆ w) ╲ (a ⋆ b)) ⋆ ((a ⋆ w) ╲ b) := by
  apply (A (a ⋆ b) (a ⋆ w)).injective
  rw [L.map_diamond (L.leftInner_aut ha _ _), L.leftInner_fixes ha,
    L.inner_pair ha ht, L.diamond_mul ha ht, L.ldiv_mul, L.inner_expand ha ht,
    L.ldiv_mul, L.mul_ldiv]

/-- [JKV, (6.2)] with the additional variable determined by the product equality. -/
private theorem diamond_inner (a b d : Q) :
    (a ⋆ b) ◇ (A a (a ╲ (d ⋆ (a ⋆ b))) b) = d ⋆ ((d ╲ (a ⋆ b)) ╲ b) := by
  rw [L.diamond_inner_raw ha ht, L.mul_ldiv, L.quotient_slide ha ht (a ⋆ b) d,
    L.commutative_of_exponent_two ha ht d (a ⋆ b)]

/-- [JKV, (6.3)]. -/
private theorem inner_subst (a b d : Q) :
    A a (a ╲ (d ⋆ (a ⋆ b))) b = d ⋆ ((d ╲ (a ⋆ b)) ╲ a) := by
  let c := a ⋆ b
  have h : b ⋆ (a ╲ (c ⋆ d)) = A c (c ╲ a) d := by
    rw [L.inner_slide ha ht c a, show a ╲ c = b from L.ldiv_mul a b,
      L.inner_expand' ha ht, show b ╲ c = a from
        L.ldiv_eq_iff.mpr (L.commutative_of_exponent_two ha ht a b)]
  have h' : a ⋆ (b ⋆ (a ╲ (c ⋆ d))) = c ⋆ ((c ╲ a) ⋆ d) := by
    rw [h, leftInner_apply, L.mul_ldiv, L.mul_ldiv]
  rw [leftInner_apply, L.mul_ldiv, L.commutative_of_exponent_two ha ht d (a ⋆ b),
    L.commutative_of_exponent_two ha ht (a ╲ _), h',
    L.commutative_of_exponent_two ha ht (c ╲ a)]
  exact L.inner_expand' ha ht c d (c ╲ a) |>.trans (by rw [L.mul_ldiv])

private theorem inner_pair_cancel (a r b : Q) :
    A a (r ⋆ b) (r ⋆ ((r ╲ b) ╲ a)) = a ⋆ b := by
  have h : A b r (b ╲ a) = r ⋆ ((r ╲ b) ╲ a) := by
    rw [L.inner_expand' ha ht, L.mul_ldiv]
  have h' := L.leftInner_aut ha a b r (b ╲ a)
  rw [L.inner_exchange ht, L.commutative_of_exponent_two ha ht (A a b r),
    L.leftInner_apply a b r, L.mul_ldiv, leftInner_apply, L.ldiv_eq_iff] at h'
  rw [← h, L.commutative_of_exponent_two ha ht r b, leftInner_apply, leftInner_apply,
    L.mul_ldiv, L.ldiv_eq_iff, h', L.commutative_of_exponent_two ha ht (a ⋆ b)]

/-- [JKV, (6.5)]. -/
theorem diamond_inner_alt (a b w : Q) :
    (a ⋆ b) ◇ (A a w b) = b ⋆ (a ╲ A a w b) := by
  let d := (a ⋆ b) ╲ (a ⋆ w)
  have hd : d ⋆ (a ⋆ b) = a ⋆ w := by
    rw [L.commutative_of_exponent_two ha ht, L.mul_ldiv]
  have h := L.diamond_inner ha ht a b d
  have h' := L.inner_subst ha ht b a d
  rw [L.commutative_of_exponent_two ha ht b a] at h'
  rw [← h', hd, L.ldiv_mul, L.inner_slide ha ht, L.inner_expand ha ht b,
    L.exchangeDiv ha ht, L.commutative_of_exponent_two ha ht ((a ⋆ w) ╲ b),
    ← L.quotient_slide ha ht] at h
  rw [L.inner_expand ha ht a w, L.ldiv_mul]
  rw [L.inner_expand ha ht a w] at h
  exact h

/-- [JKV, (6.6)] evaluated on a general point `b ⋆ a`. -/
private theorem diamond_switch (d b a : Q) :
    d ⋆ ((d ╲ (b ⋆ a)) ╲ b) = (b ⋆ (a ╲ d)) ╲ (d ⋆ b) := by
  let r := a ╲ d
  let u := r ⋆ ((r ╲ b) ╲ a)
  have hr : a ⋆ r = d := L.mul_ldiv a d
  have hv : A a r (r ╲ b) = d ╲ (a ⋆ b) := by
    rw [leftInner_apply, hr, L.mul_ldiv]
  have hu : a ⋆ u = d ⋆ ((d ╲ (a ⋆ b)) ╲ a) := by
    have h := L.map_ldiv (L.leftInner_aut ha a r) (r ╲ b) a
    rw [hv, L.leftInner_fixes ha, leftInner_apply, hr, L.ldiv_eq_iff] at h
    exact h
  have hcancel : A a (r ⋆ b) u = a ⋆ b := L.inner_pair_cancel ha ht a r b
  have h : (a ⋆ u) ◇ (a ⋆ b) = u ⋆ b := by
    have h' := L.diamond_inner_alt ha ht a u (r ⋆ b)
    rw [hcancel, L.ldiv_mul] at h'
    exact h'
  rw [L.commutative_of_exponent_two ha ht b a, ← L.diamond_inner ha ht,
    L.inner_subst ha ht, ← hu, L.diamond_comm ha ht, h, L.commutative_of_exponent_two ha ht u b]
  change b ⋆ (r ⋆ ((r ╲ b) ╲ a)) = (b ⋆ r) ╲ (d ⋆ b)
  rw [← L.inner_expand ha ht b r a, leftInner_apply,
    L.commutative_of_exponent_two ha ht r a, hr, L.commutative_of_exponent_two ha ht b d]

/-- [JKV, (6.8)] with the conjugating permutation made explicit. -/
private theorem diamond_conj (x y t : Q) :
    x ⋆ ((x ╲ t) ╲ y) = (x ⋆ y) ⋆ (((x ⋆ y) ╲ x) ◇ ((x ⋆ y) ╲ t)) := by
  let z := y ╲ (x ╲ t)
  have hz : x ⋆ (y ⋆ z) = t := by unfold z; rw [L.mul_ldiv, L.mul_ldiv]
  have h := L.map_diamond (L.leftInner_aut ha x y) y z
  rw [L.inner_image ht, L.leftInner_apply x y z, hz, leftInner_apply, L.ldiv_eq_iff] at h
  rw [← h, diamond, L.mul_ldiv]
  unfold z
  rw [L.mul_ldiv]

private theorem diamond_composition (x y z : Q) :
    ((x ⋆ y) ╲ x) ◇ z = (x ⋆ y) ◇ (((x ⋆ y) ╲ y) ◇ z) := by
  let t := (x ⋆ y) ⋆ z
  let a := y ╲ t
  have h := L.diamond_switch ha ht x y a
  rw [show y ⋆ a = t from L.mul_ldiv _ _, L.diamond_conj ha ht x y t,
    show (x ⋆ y) ╲ t = z from L.ldiv_mul _ _] at h
  have h' := L.diamond_conj ha ht y x t
  rw [L.commutative_of_exponent_two ha ht y x,
    show (x ⋆ y) ╲ t = z from L.ldiv_mul _ _] at h'
  rw [show y ⋆ (a ╲ x) = _ from h'] at h
  exact (L.ldiv_eq_iff.mpr h.symm).symm

/-- Theorem 6.2 of Jedlička–Kinyon–Vojtěchovský, the associativity step. -/
theorem diamond_assoc (x y z : Q) :
    (x ◇ y) ◇ z = x ◇ (y ◇ z) := by
  let b := x ⋆ y
  let a := b ╲ x
  have hab : a ⋆ b = x := by
    rw [L.commutative_of_exponent_two ha ht a b]
    exact L.mul_ldiv _ _
  have h := L.diamond_composition ha ht a b z
  rw [hab, show x ╲ b = y from L.ldiv_mul _ _] at h
  exact h

omit ha in
theorem diamond_e (x : Q) : x ◇ L.e = x := by
  rw [diamond, L.mul_one, show x ╲ x = L.e from L.ldiv_eq_iff.mpr (L.mul_one x).symm,
    L.ldiv_eq_iff, ht]

theorem diamond_square (x : Q) : x ◇ x = L.e := by
  simpa only [L.diamond_e ht] using L.diamond_involutive ha ht x L.e

/-- The auxiliary group law has exponent dividing two. -/
@[instance_reducible] noncomputable def diamondGroup (hAut : L.Automorphic) (hSq : ∀ x, x ⋆ x = L.e) :
    CommGroup Q where
  mul := L.diamond
  one := L.e
  inv := id
  mul_assoc := L.diamond_assoc hAut hSq
  mul_comm := L.diamond_comm hAut hSq
  mul_one := L.diamond_e hSq
  one_mul x := (L.diamond_comm hAut hSq L.e x).trans (L.diamond_e hSq x)
  inv_mul_cancel := L.diamond_square hAut hSq

/-- Corollary 6.3. -/
theorem card_power_two_of_exponent_two [Finite Q] : ∃ n : ℕ, Nat.card Q = 2 ^ n := by
  let : CommGroup Q := L.diamondGroup ha ht
  apply (IsPGroup.iff_card (p := 2) (G := Q)).mp
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one, pow_two]
  exact L.diamond_square ha ht x

/-- Diamond differences are inner images of loop quotients. -/
theorem diamond_eq_inner (x y : Q) :
    x ◇ y = A x y (x ╲ y) := by
  rw [L.map_ldiv (L.leftInner_aut ha x y), L.leftInner_fixes ha, L.inner_image ht]
  rfl

/-- A simultaneous move of two points changes their diamond difference by an
inner mapping. -/
theorem diamond_orbit {g : Perm Q} (hg : g ∈ L.mlt) (x y : Q) :
    ∃ h ∈ L.mlt, h L.e = L.e ∧ h (x ◇ y) = (g x) ◇ (g y) := by
  let u := (L.left (g x))⁻¹ * g * L.left x
  have hu : u ∈ L.mlt := L.mlt.mul_mem
    (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) hg) (L.left_mem _)
  have he : u L.e = L.e := by
    rw [show u = _ from rfl, Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one,
      Perm.inv_eq_iff_eq, left_apply, L.mul_one]
  refine ⟨A (g x) (g y) * u * (A x y)⁻¹, L.mlt.mul_mem
    (L.mlt.mul_mem (L.leftInner_mem _ _) hu) (L.mlt.inv_mem (L.leftInner_mem _ _)), ?_, ?_⟩
  · have hi : (A x y)⁻¹ L.e = L.e := Perm.inv_eq_iff_eq.mpr (L.leftInner_base x y).symm
    rw [Perm.mul_apply, hi, Perm.mul_apply, he, L.leftInner_base]
  · rw [L.diamond_eq_inner ha ht, L.diamond_eq_inner ha ht, Perm.mul_apply,
      Perm.inv_def, Equiv.symm_apply_apply, Perm.mul_apply]
    apply congrArg (A (g x) (g y))
    change (g x) ╲ g (x ⋆ (x ╲ y)) = (g x) ╲ (g y)
    rw [L.mul_ldiv]

/-- A nonzero proper subspace invariant under the identity stabilizer gives a
proper invariant equivalence relation via its additive cosets. -/
theorem diamond_irreducible (hs : L.Simple) (W : Set Q)
    (he : L.e ∈ W) (hm : ∀ x ∈ W, ∀ y ∈ W, x ◇ y ∈ W)
    (hi : ∀ h ∈ L.mlt, h L.e = L.e → ∀ x ∈ W, h x ∈ W) :
    (∀ x ∈ W, x = L.e) ∨ ∀ x, x ∈ W := by
  let r := fun x y => x ◇ y ∈ W
  have hr : Equivalence r := by
    constructor
    · intro x
      change x ◇ x ∈ W
      rwa [L.diamond_square ha ht]
    · intro x y h
      change y ◇ x ∈ W
      rw [L.diamond_comm ha ht]
      exact h
    · intro x y z h k
      have h' := hm (x ◇ y) h (y ◇ z) k
      rw [L.diamond_assoc ha ht, L.diamond_involutive ha ht] at h'
      exact h'
  have hri : L.Invariant r := by
    intro g hg x y hxy
    obtain ⟨h, hh, hhe, hmove⟩ := L.diamond_orbit ha ht hg x y
    change (g x) ◇ (g y) ∈ W
    rw [← hmove]
    exact hi h hh hhe _ hxy
  rcases hs r hr hri with h | h
  · left
    intro x hx
    apply h
    change x ◇ L.e ∈ W
    rwa [L.diamond_e ht]
  · right
    intro x
    simpa only [r, L.diamond_e ht] using h x L.e

end ExponentTwo
end Palomar.Loop
