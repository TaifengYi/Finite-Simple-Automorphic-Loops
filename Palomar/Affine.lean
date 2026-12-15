module

public import Palomar.AffineLie
public import Palomar.Inversion
public import Palomar.Regular
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A simple automorphic loop with a regular abelian normal subgroup

We put an additive law on the point set by evaluating the regular subgroup
at the loop identity. Every inner mapping is additive. Removing the additive
translation from a left or right loop translation gives such an inner mapping.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Function

universe u

variable {Q : Type u} (L : Loop Q)

section Additive

variable [AddCommGroup Q]

/-- The difference between loop multiplication and the background addition. -/
def defect (x y : Q) := L.mul x y - x - y

theorem mul_eq_add_defect (x y : Q) : L.mul x y = x + y + L.defect x y := by
  unfold defect
  abel

/-- In affine coordinates the two linear parts preserve the defect. -/
theorem defect_laws (ha : L.Automorphic) (he : L.e = 0)
    (hm : ∀ x, Equiv.addLeft x ∈ L.mlt)
    (hl : ∀ g ∈ L.mlt, g L.e = L.e → ∀ x y, g (x + y) = g x + g y) :
    Affine.Laws L.defect := by
  let l := fun x => Equiv.addLeft (-x) * L.left x
  let r := fun x => Equiv.addLeft (-x) * L.right x
  have lm (x) : l x ∈ L.mlt := L.mlt.mul_mem (hm _) (L.left_mem x)
  have rm (x) : r x ∈ L.mlt := L.mlt.mul_mem (hm _) (L.right_mem x)
  have le (x) : l x L.e = L.e := by
    change -x + L.mul x L.e = L.e
    rw [L.mul_one, he, neg_add_cancel]
  have re (x) : r x L.e = L.e := by
    change -x + L.mul L.e x = L.e
    rw [L.one_mul, he, neg_add_cancel]
  have la (x y) : l x y = y + L.defect x y := by
    change -x + L.mul x y = _
    unfold defect
    abel
  have ra (x y) : r x y = y + L.defect y x := by
    change -x + L.mul y x = _
    unfold defect
    abel
  have pres (g : Perm Q) (hg : g ∈ L.mlt) (hf : g L.e = L.e) (x y : Q) :
      L.defect (g x) (g y) = g (L.defect x y) := by
    let a := AddMonoidHom.mk' g (hl g hg hf)
    change L.mul (g x) (g y) - g x - g y = a (L.mul x y - x - y)
    rw [map_sub, map_sub, ← ha g hg hf]
    rfl
  have a1 (x y z) : L.defect (x + y) z = L.defect x z + L.defect y z := by
    have h := hl (r z) (rm z) (re z) x y
    rw [ra, ra, ra] at h
    apply add_left_cancel (a := x + y)
    rw [h]
    abel
  have a2 (x y z) : L.defect x (y + z) = L.defect x y + L.defect x z := by
    have h := hl (l x) (lm x) (le x) y z
    rw [la, la, la] at h
    apply add_left_cancel (a := y + z)
    rw [h]
    abel
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z
    obtain ⟨y, hy⟩ := (l x).surjective z
    exact ⟨y, (la x y).symm.trans hy⟩
  · intro x z
    obtain ⟨y, hy⟩ := (r x).surjective z
    exact ⟨y, (ra x y).symm.trans hy⟩
  · intro x y z
    rw [← la, ← la, pres _ (lm x) (le x), la]
  · intro x y z
    rw [← ra, ← ra, pres _ (rm x) (re x), ra]
  · intro x y
    have h := L.flexible ha x y
    simp only [L.mul_eq_add_defect, a1, a2] at h
    apply add_left_cancel (a := x + y + x + L.defect x y + L.defect y x + L.defect x x)
    exact Eq.trans (by abel) (h.symm.trans (by abel))

/-- A two-sided ideal of the defect gives a translation-invariant coset relation. -/
theorem irreducible_defect [Finite Q] (hs : L.Simple) (d : Affine.Laws L.defect) :
    Affine.Irreducible L.defect := by
  intro I hl hr
  let r := fun x y : Q => x - y ∈ I
  have he : Equivalence r := by
    refine ⟨fun x => by change x - x ∈ I; rw [sub_self]; exact I.zero_mem, ?_, ?_⟩
    · intro x y h
      change y - x ∈ I
      rw [← neg_sub]
      exact I.neg_mem h
    · intro x y z h h'
      change x - z ∈ I
      rw [← sub_add_sub_cancel x y z]
      exact I.add_mem h h'
  have hi : L.Invariant r := by
    intro g hg
    change g ∈ (Subgroup.closure (Set.range L.left ∪ Set.range L.right)).toSubmonoid at hg
    rw [Subgroup.closure_toSubmonoid_of_finite] at hg
    refine Submonoid.closure_induction (motive := fun f _ =>
      ∀ ⦃x y⦄, r x y → r (f x) (f y)) ?_ (fun _ _ h => h)
      (fun _ _ _ _ ha hb _ _ h => ha (hb h)) hg
    rintro f (⟨z, rfl⟩ | ⟨z, rfl⟩) x y h
    · change L.mul z x - L.mul z y ∈ I
      have e : L.mul z x - L.mul z y = x - y + L.defect z (x - y) := by
        rw [L.mul_eq_add_defect, L.mul_eq_add_defect, sub_eq_add_neg x y,
          d.add_right, d.neg_right]
        abel
      rw [e]
      exact I.add_mem h (hl z _ h)
    · change L.mul x z - L.mul y z ∈ I
      have e : L.mul x z - L.mul y z = x - y + L.defect (x - y) z := by
        rw [L.mul_eq_add_defect, L.mul_eq_add_defect, sub_eq_add_neg x y,
          d.add_left, d.neg_left]
        abel
      rw [e]
      exact I.add_mem h (hr _ z h)
  rcases hs r he hi with h | h
  · exact Or.inl fun x hx => h (x := x) (y := 0) (by simpa [r] using hx)
  · exact Or.inr fun x => by simpa [r] using h x 0

/-- In these coordinates the loop is the abelian group itself. -/
theorem mul_eq_add_of_affine [Finite Q] (ha : L.Automorphic) (hs : L.Simple)
    (he : L.e = 0) (hm : ∀ x, Equiv.addLeft x ∈ L.mlt)
    (hl : ∀ g ∈ L.mlt, g L.e = L.e → ∀ x y, g (x + y) = g x + g y)
    (x y : Q) : L.mul x y = x + y := by
  have d := L.defect_laws ha he hm hl
  rw [L.mul_eq_add_defect, d.vanishes (L.irreducible_defect hs d), add_zero]

end Additive

variable [Finite Q]

/-- A regular abelian normal subgroup of the multiplication group gives a group law.
Only the two solvability axioms of a loop, automorphicity and simplicity are used. -/
theorem associative_of_regular_abelian (ha : L.Automorphic) (hs : L.Simple)
    (N : Subgroup (Perm Q)) (hN : N ≤ L.mlt)
    (hNor : ∀ g ∈ L.mlt, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hAb : ∀ m ∈ N, ∀ n ∈ N, Commute m n)
    (hReg : Bijective fun n : N => n.val L.e) : L.Associative := by
  let : CommGroup N := {
    (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hAb a a.property b b.property).eq }
  let f := L.regularEquiv N hReg
  let e : Q ≃ Additive N := f.symm.trans Additive.ofMul
  let : AddCommGroup Q := e.addCommGroup
  have he : L.e = 0 := rfl
  have trans (n : N) (y : Q) : f n + y = n.val y := by
    change f (f.symm (f n) * f.symm y) = n.val y
    rw [f.symm_apply_apply]
    change n.val (f (f.symm y)) = n.val y
    rw [f.apply_symm_apply]
  have hm : ∀ x : Q, Equiv.addLeft x ∈ L.mlt := by
    intro x
    obtain ⟨n, rfl⟩ := f.surjective x
    have eq : Equiv.addLeft (f n) = n.val := Equiv.ext (trans n)
    rw [eq]
    exact hN n.property
  have hl : ∀ g ∈ L.mlt, g L.e = L.e → ∀ x y, g (x + y) = g x + g y := by
    intro g hg hfix x y
    obtain ⟨n, rfl⟩ := f.surjective x
    let m : N := ⟨g * n.val * g⁻¹, hNor _ hg _ n.property⟩
    have teq (v : Q) : m.val (g v) = g (n.val v) := by
      change g (n.val (g⁻¹ (g v))) = _
      rw [Perm.inv_def, Equiv.symm_apply_apply]
    have me : g (f n) = f m := by
      change g (n.val L.e) = m.val L.e
      rw [← teq L.e, hfix]
    rw [trans, me, trans, teq]
  intro x y z
  simp only [L.mul_eq_add_of_affine ha hs he hm hl, add_assoc]

/-- Regular normal subgroups are impossible for a nonassociative counterexample,
without any order, solvability or classification hypothesis. -/
theorem associative_of_regular_normal (ha : L.Automorphic) (hs : L.Simple)
    (N : Subgroup (Perm Q)) (hN : N ≤ L.mlt)
    (hNor : ∀ g ∈ L.mlt, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hReg : Bijective fun n : N => n.val L.e) : L.Associative := by
  rcases L.associative_or_regular_abelian N hReg hs hNor with h | h
  · exact h
  · exact L.associative_of_regular_abelian ha hs N hN hNor h hReg

end Palomar.Loop
