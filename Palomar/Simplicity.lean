module

public import Palomar.Hom
public import Palomar.Inversion

/-!
# The usual definitions of loop simplicity and of a group

No finiteness or automorphic hypothesis is needed here. We compare invariant
equivalences with congruences for multiplication and both divisions, and with
subloops invariant under all inner mappings.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

universe u

variable {Q : Type u} (L : Loop Q)

/-- A congruence of the algebra with multiplication and both divisions. -/
structure Congruence (r : Q → Q → Prop) : Prop extends Equivalence r where
  mul : ∀ {x x' y y'}, r x x' → r y y' → r (L.mul x y) (L.mul x' y')
  leftDiv : ∀ {x x' y y'}, r x x' → r y y' → r ((L.left x)⁻¹ y) ((L.left x')⁻¹ y')
  rightDiv : ∀ {x x' y y'}, r x x' → r y y' → r ((L.right y)⁻¹ x) ((L.right y')⁻¹ x')

theorem congruence_iff (r : Q → Q → Prop) :
    L.Congruence r ↔ Equivalence r ∧ L.Invariant r := by
  constructor
  · intro hr
    refine ⟨hr.toEquivalence, ?_⟩
    let P (g : Perm Q) := ∀ x y, r (g x) (g y) ↔ r x y
    have inv {g : Perm Q} (h : P g) : P g⁻¹ := by
      intro x y
      simpa only [Perm.inv_def, Equiv.apply_symm_apply] using (h (g⁻¹ x) (g⁻¹ y)).symm
    intro g hg x y hxy
    suffices P g from (this x y).mpr hxy
    refine L.mlt_induction (P := P) ?_ ?_ (fun _ _ => Iff.rfl)
      (fun a b ha hb x y => (ha (b x) (b y)).trans (hb x y)) (fun _ => inv) hg
    · intro a x y
      refine ⟨fun h => ?_, hr.mul (hr.refl a)⟩
      simpa only [Perm.inv_def, Equiv.symm_apply_apply] using hr.leftDiv (hr.refl a) h
    · intro a x y
      refine ⟨fun h => ?_, fun h => hr.mul h (hr.refl a)⟩
      simpa only [Perm.inv_def, Equiv.symm_apply_apply] using hr.rightDiv h (hr.refl a)
  · rintro ⟨he, hi⟩
    have hm {x x' y y'} (hx : r x x') (hy : r y y') : r (L.mul x y) (L.mul x' y') :=
      he.trans (hi _ (L.right_mem _) hx) (hi _ (L.left_mem _) hy)
    refine ⟨he, hm, ?_, ?_⟩
    · intro a b x y hab hxy
      let u := (L.left a)⁻¹ x
      have h : r (L.left b u) y :=
        he.trans (hm (he.symm hab) (he.refl u)) (by
          change r (L.left a ((L.left a).symm x)) y
          rwa [Equiv.apply_symm_apply])
      simpa only [u, Perm.inv_def, Equiv.symm_apply_apply] using hi _ (L.mlt.inv_mem (L.left_mem b)) h
    · intro x y a b hxy hab
      let u := (L.right a)⁻¹ x
      have h : r (L.right b u) y :=
        he.trans (hm (he.refl u) (he.symm hab)) (by
          change r (L.right a ((L.right a).symm x)) y
          rwa [Equiv.apply_symm_apply])
      simpa only [u, Perm.inv_def, Equiv.symm_apply_apply] using hi _ (L.mlt.inv_mem (L.right_mem b)) h

/-- Normality means invariance under the stabilizer of the identity in the
multiplication group. The first four fields state the subloop condition. -/
structure NormalSubloop (N : Set Q) : Prop where
  one : L.e ∈ N
  mul : ∀ {x y}, x ∈ N → y ∈ N → L.mul x y ∈ N
  leftDiv : ∀ {x y}, x ∈ N → y ∈ N → (L.left x)⁻¹ y ∈ N
  rightDiv : ∀ {x y}, x ∈ N → y ∈ N → (L.right y)⁻¹ x ∈ N
  inner : ∀ g ∈ L.mlt, g L.e = L.e → ∀ x ∈ N, g x ∈ N

theorem normal_class {r : Q → Q → Prop} (hr : L.Congruence r) :
    L.NormalSubloop {x | r L.e x} where
  one := hr.refl _
  mul hx hy := by simpa only [Set.mem_ofPred, L.one_mul] using hr.mul hx hy
  leftDiv hx hy := by simpa only [Set.mem_ofPred, L.left_e, inv_one, Perm.one_apply] using hr.leftDiv hx hy
  rightDiv hx hy := by simpa only [Set.mem_ofPred, L.right_e, inv_one, Perm.one_apply] using hr.rightDiv hx hy
  inner g hg he x hx := by
    have h := ((L.congruence_iff r).mp hr).2 g hg (x := L.e) (y := x) hx
    rwa [he] at h

theorem congruence_of_normal {N : Set Q} (hn : L.NormalSubloop N) :
    L.Congruence (fun x y => (L.left x)⁻¹ y ∈ N) := by
  let r := fun x y => (L.left x)⁻¹ y ∈ N
  have hi : L.Invariant r := by
    intro g hg x y h
    let p := (L.left (g x))⁻¹ * g * L.left x
    have hp : p ∈ L.mlt := L.mlt.mul_mem
      (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) hg) (L.left_mem _)
    have he : p L.e = L.e := by
      simp only [p, Perm.mul_apply, left_apply, L.mul_one, Perm.inv_eq_iff_eq]
    have h' := hn.inner p hp he _ h
    simpa only [r, p, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply] using h'
  have inv (x) : (L.left x)⁻¹ x = L.e := by rw [Perm.inv_eq_iff_eq, left_apply, L.mul_one]
  apply (L.congruence_iff r).mpr
  refine ⟨⟨?_, ?_, ?_⟩, hi⟩
  · intro x
    change (L.left x)⁻¹ x ∈ N
    rw [inv]
    exact hn.one
  · intro x y h
    have h' : r ((L.left x)⁻¹ y) L.e := hn.leftDiv h hn.one
    simpa only [Perm.inv_def, Equiv.apply_symm_apply, left_apply, L.mul_one] using
      hi _ (L.left_mem x) h'
  · intro x y z hxy hyz
    have h := hi _ (L.mlt.inv_mem (L.left_mem x)) hyz
    let a := (L.left x)⁻¹ y
    let b := (L.left x)⁻¹ z
    have h' : L.mul a ((L.left a)⁻¹ b) ∈ N := hn.mul hxy h
    change L.left a ((L.left a).symm b) ∈ N at h'
    rwa [Equiv.apply_symm_apply] at h'

/-- The definition used in the development is equivalent to requiring that
there be no proper nontrivial normal subloop. It allows the one-point loop. -/
theorem simple_iff_normal :
    L.Simple ↔ ∀ N : Set Q, L.NormalSubloop N → N = {L.e} ∨ N = Set.univ := by
  constructor
  · intro hs N hn
    obtain ⟨he, hi⟩ := (L.congruence_iff _).mp (L.congruence_of_normal hn)
    rcases hs _ he hi with h | h
    · left
      exact Set.eq_singleton_iff_unique_mem.mpr ⟨hn.one, fun x hx =>
        (h (x := L.e) (y := x) (by simpa using hx)).symm⟩
    · right
      exact Set.eq_univ_of_forall fun x => by simpa using h L.e x
  · intro hn r he hi
    rcases hn _ (L.normal_class ((L.congruence_iff r).mpr ⟨he, hi⟩)) with h | h
    · left
      intro x y hxy
      have h' := hi _ (L.mlt.inv_mem (L.left_mem x)) hxy
      have hx : (L.left x)⁻¹ x = L.e := by rw [Perm.inv_eq_iff_eq, left_apply, L.mul_one]
      rw [hx] at h'
      have hy : (L.left x)⁻¹ y ∈ ({L.e} : Set Q) := h ▸ (show (L.left x)⁻¹ y ∈
        {a | r L.e a} from h')
      rw [Set.mem_singleton_iff, Perm.inv_eq_iff_eq, left_apply, L.mul_one] at hy
      exact hy.symm
    · right
      have hr (x) : r L.e x := Set.eq_univ_iff_forall.mp h x
      exact fun x y => he.trans (he.symm (hr x)) (hr y)

/-- A group structure with precisely the pre-existing multiplication and unit. -/
def IsGroup : Prop :=
  ∃ _G : Group Q, (∀ x y : Q, x * y = L.mul x y) ∧ (1 : Q) = L.e

/-- The group structure supplied by associativity, with the loop inverse. -/
@[instance_reducible] noncomputable def groupOfAssociative (h : L.Associative) : Group Q where
  mul := L.mul
  one := L.e
  inv := L.inv
  one_mul := L.one_mul
  mul_one := L.mul_one
  mul_assoc := h
  inv_mul_cancel x := by
    change L.mul (L.inv x) x = L.e
    apply L.left_cancel (x := x)
    rw [← h, L.mul_inv, L.one_mul, L.mul_one]

theorem isGroup_iff : L.IsGroup ↔ L.Associative := by
  constructor
  · rintro ⟨G, hm, _⟩ x y z
    simp only [← hm, mul_assoc]
  · exact fun h => ⟨L.groupOfAssociative h, fun _ _ => rfl, rfl⟩

end Palomar.Loop
