module

public import Mathlib.Algebra.Lie.Engel
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Abel

/-!
# The Lie ring attached to a simple affine automorphic loop

An affine loop law has the form `x * y = x + y + b x y`, where `b` is biadditive.
The two linear parts of its translations preserve `b`. We show that simplicity
forces `b = 0`, uniformly in the characteristic. The proof of the Lie-theoretic
step uses the eventual image of each adjoint operator and Engel's theorem.
-/

@[expose] public section

namespace Palomar.Affine

open LieAlgebra Function

universe u

/-- Every additive subgroup closed under products on both sides is trivial or total. -/
def Irreducible {V : Type u} [AddCommGroup V] (b : V → V → V) : Prop :=
  ∀ I : AddSubgroup V, (∀ x y, y ∈ I → b x y ∈ I) → (∀ x y, x ∈ I → b x y ∈ I) →
    (∀ x ∈ I, x = 0) ∨ ∀ x, x ∈ I

section Lie

variable {V : Type u} [LieRing V]

/-- If every adjoint has abelian image, `[D^(n+1) a, y] = D^n [D a, y]`. -/
private theorem bracket_iterate
    (h : ∀ x y z : V, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) (x a y : V) (n : ℕ) :
    ⁅(ad ℤ V x ^ (n + 1)) a, y⁆ = (ad ℤ V x ^ n) ⁅⁅x, a⁆, y⁆ := by
  have step (k : ℕ) (b : V) : (ad ℤ V x ^ (k + 1)) b = ⁅x, (ad ℤ V x ^ k) b⁆ := by
    rw [pow_succ', mul_apply_eq_comp, ad_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step (n + 1), step n ⁅⁅x, a⁆, y⁆, ← ih, leibniz_lie, step n, h, add_zero]

/-- A finite simple Lie ring in which all adjoint images are abelian is abelian. -/
theorem abelian_of_abelian_ad_images [Finite V]
    (hs : Irreducible (fun x y : V => ⁅x, y⁆))
    (h : ∀ x y z : V, ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0) : ∀ x y : V, ⁅x, y⁆ = 0 := by
  intro x y
  by_contra hxy
  have : Nontrivial V := ⟨_, _, hxy⟩
  have trivial (I : AddSubgroup V) (hr : ∀ a b : V, a ∈ I → ⁅a, b⁆ ∈ I)
      (hc : ∀ a b : V, a ∈ I → b ∈ I → ⁅a, b⁆ = 0) : ∀ a ∈ I, a = 0 := by
    have hl : ∀ a b : V, b ∈ I → ⁅a, b⁆ ∈ I := by
      intro a b hb
      rw [← lie_skew]
      exact I.neg_mem (hr b a hb)
    exact (hs I hl hr).resolve_right fun all => hxy (hc x y (all x) (all y))
  have : LieRing.IsNilpotent V := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := ℤ) (L := V)).2
    intro z
    let D := ad ℤ V z
    -- Two equal powers give an image on which D acts surjectively.
    obtain ⟨n, k, hnk⟩ : ∃ n k : ℕ, D ^ n = D ^ (n + k + 1) := by
      obtain ⟨i, j, hij, hp⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (fun v => (D ^ n) v))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        exact ⟨i, k, LinearMap.ext (congrFun hp)⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        exact ⟨j, k, LinearMap.ext (congrFun hp.symm)⟩
    let I := (D ^ n).range.toAddSubgroup
    have hr : ∀ a b : V, a ∈ I → ⁅a, b⁆ ∈ I := by
      rintro _ b ⟨a, rfl⟩
      refine ⟨(D ^ k) ⁅⁅z, a⁆, b⁆, ?_⟩
      change (D ^ n) ((D ^ k) _) = ⁅(D ^ n) a, b⁆
      rw [← mul_apply_eq_comp, ← pow_add, hnk]
      exact (bracket_iterate h z a b (n+k)).symm
    have hc : ∀ a b : V, a ∈ I → b ∈ I → ⁅a, b⁆ = 0 := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change ⁅(D ^ n) a, (D ^ n) b⁆ = 0
      rw [hnk, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact h z _ _
    exact ⟨n, LinearMap.ext fun a => trivial I hr hc _ ⟨a, rfl⟩⟩
  -- Engel now gives a nonzero centre, contradicting the same ideal test.
  let Z := center ℤ V
  have : Nontrivial Z := LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨c, hc⟩ := exists_ne (0 : Z)
  have hz (b : V) (hb : b ∈ Z) (a : V) : ⁅a, b⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℤ V V b).mp hb a
  have ht := trivial Z.toSubmodule.toAddSubgroup
    (fun a b ha => by rw [← lie_skew, hz a ha, neg_zero]; exact Z.zero_mem)
    (fun a b _ hb => hz b hb a)
  exact hc (Subtype.ext (ht c c.property))

end Lie

variable {V : Type u} [AddCommGroup V] {b : V → V → V}

/-- The properties of the additive defect supplied by an affine multiplication group. -/
structure Laws (b : V → V → V) : Prop where
  add_left : ∀ x y z, b (x + y) z = b x z + b y z
  add_right : ∀ x y z, b x (y + z) = b x y + b x z
  left_surj : ∀ x, Surjective fun y => y + b x y
  right_surj : ∀ x, Surjective fun y => y + b y x
  left_aut : ∀ x y z, b (y + b x y) (z + b x z) = b y z + b x (b y z)
  right_aut : ∀ x y z, b (y + b y x) (z + b z x) = b y z + b (b y z) x
  flex : ∀ x y, b x (b y x) = b (b x y) x

namespace Laws

variable (d : Laws b)

include d

theorem zero_left (x : V) : b 0 x = 0 :=
  map_zero (AddMonoidHom.mk' (fun y => b y x) (fun y z => d.add_left y z x))

theorem zero_right (x : V) : b x 0 = 0 :=
  map_zero (AddMonoidHom.mk' (b x) (d.add_right x))

theorem neg_left (x y : V) : b (-x) y = -b x y :=
  map_neg (AddMonoidHom.mk' (fun z => b z y) (fun z t => d.add_left z t y)) x

theorem neg_right (x y : V) : b x (-y) = -b x y :=
  map_neg (AddMonoidHom.mk' (b x) (d.add_right x)) y

/-- Flexibility puts every square in the two-sided annihilator. -/
theorem square (x y : V) : b y (b x x) = 0 ∧ b (b x x) y = 0 := by
  constructor
  · obtain ⟨z, rfl⟩ := d.left_surj x y
    have e := d.left_aut x z x
    rw [d.add_right, d.add_left, d.flex] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · obtain ⟨z, rfl⟩ := d.right_surj x y
    have e := d.right_aut x x z
    rw [d.add_left, d.add_right, d.flex] at e
    exact add_left_cancel (e.trans (add_zero _).symm)

/-- The annihilator is an ideal. In a simple affine loop this forces alternation. -/
theorem alternating (hs : Irreducible b) (x : V) : b x x = 0 := by
  let I : AddSubgroup V := {
    carrier := {v | ∀ y, b y v = 0 ∧ b v y = 0}
    zero_mem' := fun y => ⟨d.zero_right y, d.zero_left y⟩
    add_mem' := by
      intro a c ha hc y
      rw [d.add_right, d.add_left, (ha y).1, (ha y).2, (hc y).1, (hc y).2, add_zero]
      exact ⟨rfl, rfl⟩
    neg_mem' := by
      intro a ha y
      rw [d.neg_right, d.neg_left, (ha y).1, (ha y).2, neg_zero]
      exact ⟨rfl, rfl⟩ }
  have hl : ∀ a c, c ∈ I → b a c ∈ I := fun a c hc => by
    rw [(hc a).1]
    exact I.zero_mem
  have hr : ∀ a c, a ∈ I → b a c ∈ I := fun a c ha => by
    rw [(ha c).2]
    exact I.zero_mem
  rcases hs I hl hr with h | h
  · exact h _ (d.square x)
  · exact (h x x).1

theorem derivation_defect (x y z : V) :
    b x (b y z) = b (b x y) z + b y (b x z) + b (b x y) (b x z) := by
  apply add_left_cancel (a := b y z)
  rw [← d.left_aut, d.add_left, d.add_right, d.add_right]
  abel

/-- Polarization of the derivation defect works also in characteristic two. -/
theorem polar (x t y z : V) :
    b (b x y) (b t z) + b (b t y) (b x z) = 0 := by
  apply add_left_cancel (a := b (x + t) (b y z))
  conv_rhs => rw [add_zero, d.derivation_defect (x + t) y z]
  simp only [d.add_left, d.add_right]
  rw [d.derivation_defect x y z, d.derivation_defect t y z]
  abel

theorem w2 (hs : Irreducible b) (x y z : V) :
    b (b x y) (b x z) = 0 := by
  have skew : b x y = -b y x := by
    have h := d.alternating hs (x + y)
    rw [d.add_left, d.add_right, d.add_right, d.alternating hs x,
      d.alternating hs y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have h := d.polar x y x z
  rw [d.alternating hs x, d.zero_left, zero_add] at h
  rw [skew, d.neg_left, h, neg_zero]

/-- Both linear parts preserving the bimap leave only the additive loop law. -/
theorem vanishes [Finite V] (hs : Irreducible b) : ∀ x y, b x y = 0 := by
  let : Bracket V V := ⟨b⟩
  let : LieRing V := LieRing.mk d.add_left d.add_right (d.alternating hs) (by
    intro x y z
    change b x (b y z) = b (b x y) z + b y (b x z)
    rw [d.derivation_defect, d.w2 hs, add_zero])
  exact abelian_of_abelian_ad_images hs (d.w2 hs)

end Laws

end Palomar.Affine
