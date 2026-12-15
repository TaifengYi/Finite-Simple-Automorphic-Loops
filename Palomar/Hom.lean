module

public import Palomar.Basic
public import Palomar.OrbitData
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Homomorphisms of loops

A loop homomorphism induces compatible actions of translations. On a subloop,
a word fixing the identity lifts to a word fixing the ambient identity. On a
quotient there is an extra step: remove a left translation by a kernel element.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q Y : Type*} {L : Loop Q} {M : Loop Y}

/-- Map of operations. Preservation of the identity is a consequence. -/
def Hom (L : Loop Q) (M : Loop Y) (f : Q → Y) : Prop :=
  ∀ x y, f (L.mul x y) = M.mul (f x) (f y)

variable {f : Q → Y}

theorem Hom.map_one (hf : L.Hom M f) : f L.e = M.e :=
  M.left_cancel (x := f L.e) (by rw [← hf, L.one_mul, M.mul_one])

/-- The monodromy of a word of translations is compatible with a homomorphism. -/
theorem Hom.lift_of_surjective (hf : L.Hom M f) (hs : Function.Surjective f)
    {p : Perm Y} (hp : p ∈ M.mlt) :
    ∃ g ∈ L.mlt, ∀ x, f (g x) = p (f x) := by
  refine M.mlt_induction (P := fun p => ∃ g ∈ L.mlt, ∀ x, f (g x) = p (f x)) ?_ ?_ ?_ ?_ ?_ hp
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨_, L.left_mem x, hf x⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨_, L.right_mem x, fun z => hf z x⟩
  · exact ⟨_, L.mlt.one_mem, fun _ => rfl⟩
  · intro a b ha hb
    obtain ⟨g, hg, h⟩ := ha
    obtain ⟨g', hg', h'⟩ := hb
    exact ⟨_, L.mlt.mul_mem hg hg', fun x => (h _).trans (congrArg a (h' x))⟩
  · intro a ha
    obtain ⟨g, hg, h⟩ := ha
    refine ⟨_, L.mlt.inv_mem hg, fun x => Perm.eq_inv_iff_eq.mpr ?_⟩
    rw [← h, Perm.inv_def, Equiv.apply_symm_apply]

theorem Hom.extend (hf : L.Hom M f) {g : Perm Q} (hg : g ∈ L.mlt) :
    ∃ p ∈ M.mlt, ∀ x, f (g x) = p (f x) := by
  refine L.mlt_induction (P := fun g => ∃ p ∈ M.mlt, ∀ x, f (g x) = p (f x)) ?_ ?_ ?_ ?_ ?_ hg
  · intro x
    exact ⟨_, M.left_mem (f x), hf x⟩
  · intro x
    exact ⟨_, M.right_mem (f x), fun z => hf z x⟩
  · exact ⟨_, M.mlt.one_mem, fun _ => rfl⟩
  · intro a b ha hb
    obtain ⟨p, hp, h⟩ := ha
    obtain ⟨p', hp', h'⟩ := hb
    exact ⟨_, M.mlt.mul_mem hp hp', fun x => (h _).trans (congrArg p (h' x))⟩
  · intro a ha
    obtain ⟨p, hp, h⟩ := ha
    refine ⟨_, M.mlt.inv_mem hp, fun x => Perm.eq_inv_iff_eq.mpr ?_⟩
    rw [← h, Perm.inv_def, Equiv.apply_symm_apply]

theorem Hom.invariant (hf : L.Hom M f) : L.Invariant (fun x y => f x = f y) := by
  intro g hg x y hxy
  obtain ⟨p, _, h⟩ := hf.extend hg
  rw [h, h, hxy]

theorem automorphic_of_injective (ha : M.Automorphic) (f : Q → Y)
    (hi : Function.Injective f) (hf : L.Hom M f) : L.Automorphic := by
  intro g hg he x y
  obtain ⟨p, hp, h⟩ := hf.extend hg
  have hp' := ha p hp (by rw [← hf.map_one, ← h, he])
  apply hi
  rw [h, hf x y, hp', hf, h, h]

theorem affineMap_of_mem (ha : L.Automorphic) {g : Perm Q} (hg : g ∈ L.mlt) :
    L.AffineMap g := by
  refine ⟨(L.left (g L.e))⁻¹ * g, ha _ (L.mlt.mul_mem
    (L.mlt.inv_mem (L.left_mem _)) hg) ?_, ?_⟩
  · rw [Perm.mul_apply, Perm.inv_eq_iff_eq, left_apply, L.mul_one]
  · intro x
    exact ((L.left (g L.e)).apply_symm_apply (g x)).symm

theorem AffineMap.of_surjective {g : Perm Q} {p : Perm Y}
    (hg : L.AffineMap g) (hf : L.Hom M f) (hs : Function.Surjective f)
    (h : ∀ x, f (g x) = p (f x)) : M.AffineMap p := by
  obtain ⟨a, ha, hga⟩ := hg
  let b := (M.left (p M.e))⁻¹ * p
  have hba (x) : f (a x) = b (f x) := by
    apply (M.left (p M.e)).injective
    change M.mul (p M.e) (f (a x)) = M.left (p M.e) ((M.left (p M.e)).symm (p (f x)))
    rw [Equiv.apply_symm_apply, ← hf.map_one, ← h, ← h, hga x, hf]
  refine ⟨b, ?_, fun x => ((M.left (p M.e)).apply_symm_apply (p x)).symm⟩
  rintro y z
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨w, rfl⟩ := hs z
  rw [← hf x w, ← hba, ha, hf, hba, hba]

/-- Automorphic loops are closed under homomorphic images. -/
theorem automorphic_of_surjective (ha : L.Automorphic) (f : Q → Y)
    (hs : Function.Surjective f) (hf : ∀ x y, f (L.mul x y) = M.mul (f x) (f y)) :
    M.Automorphic := by
  intro p hp he x y
  obtain ⟨g, hg, h⟩ := Hom.lift_of_surjective hf hs hp
  obtain ⟨a, ha', hpa⟩ := (affineMap_of_mem ha hg).of_surjective hf hs h
  have pa : p = a := Perm.ext fun z => by rw [hpa z, he, M.one_mul]
  rw [pa]
  exact ha' x y

/-- Push a loop through a surjection whose fibres form a system of blocks.
This construction works without any finiteness assumption. -/
noncomputable def ofSurjective (L : Loop Q) (f : Q → Y) (hs : Function.Surjective f)
    (hi : L.Invariant (fun x y => f x = f y)) : Loop Y := by
  classical
  let t := Function.surjInv hs
  have ht : ∀ y, f (t y) = y := Function.surjInv_eq hs
  let m := fun a b => f (L.mul (t a) (t b))
  have mul_eq (x y : Q) : m (f x) (f y) = f (L.mul x y) :=
    (hi _ (L.right_mem (t (f y))) (ht (f x))).trans (hi _ (L.left_mem x) (ht (f y)))
  have inv_l (x : Q) {y z : Q} (h : f (L.mul x y) = f (L.mul x z)) : f y = f z := by
    have h' := hi _ (L.mlt.inv_mem (L.left_mem x))
      (x := L.left x y) (y := L.left x z) h
    simpa only [Perm.inv_def, Equiv.symm_apply_apply] using h'
  have inv_r (x : Q) {y z : Q} (h : f (L.mul y x) = f (L.mul z x)) : f y = f z := by
    have h' := hi _ (L.mlt.inv_mem (L.right_mem x))
      (x := L.right x y) (y := L.right x z) h
    simpa only [Perm.inv_def, Equiv.symm_apply_apply] using h'
  refine ⟨f L.e, m, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [mul_eq, L.one_mul]
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [mul_eq, L.mul_one]
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    constructor
    · intro u v
      obtain ⟨a, rfl⟩ := hs u
      obtain ⟨b, rfl⟩ := hs v
      rw [mul_eq, mul_eq]
      exact inv_l x
    · intro u
      obtain ⟨a, rfl⟩ := hs u
      obtain ⟨b, hb⟩ := (L.left_bijective x).2 a
      exact ⟨f b, (mul_eq x b).trans (congrArg f hb)⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    constructor
    · intro u v
      obtain ⟨a, rfl⟩ := hs u
      obtain ⟨b, rfl⟩ := hs v
      dsimp only
      rw [mul_eq, mul_eq]
      exact inv_r x
    · intro u
      obtain ⟨a, rfl⟩ := hs u
      obtain ⟨b, hb⟩ := (L.right_bijective x).2 a
      exact ⟨f b, (mul_eq b x).trans (congrArg f hb)⟩

theorem hom_ofSurjective (L : Loop Q) (f : Q → Y) (hs : Function.Surjective f)
    (hi : L.Invariant (fun x y => f x = f y)) :
    L.Hom (L.ofSurjective f hs hi) f := by
  intro x y
  let t := Function.surjInv hs
  have ht : ∀ y, f (t y) = y := Function.surjInv_eq hs
  exact ((hi _ (L.right_mem (t (f y))) (ht (f x))).trans
    (hi _ (L.left_mem x) (ht (f y)))).symm

/-- A finite subset containing the identity and closed under multiplication is a subloop. -/
def restrict (L : Loop Q) (s : Set Q) [Finite s] (he : L.e ∈ s)
    (hc : ∀ ⦃x y⦄, x ∈ s → y ∈ s → L.mul x y ∈ s) : Loop s where
  e := ⟨L.e, he⟩
  mul x y := ⟨L.mul x y, hc x.2 y.2⟩
  one_mul x := Subtype.ext (L.one_mul x)
  mul_one x := Subtype.ext (L.mul_one x)
  left_bijective _ := Finite.injective_iff_bijective.mp
    fun _ _ h => Subtype.ext (L.left_cancel (congrArg Subtype.val h))
  right_bijective _ := Finite.injective_iff_bijective.mp
    fun _ _ h => Subtype.ext (L.right_cancel (congrArg Subtype.val h))

end Palomar.Loop
