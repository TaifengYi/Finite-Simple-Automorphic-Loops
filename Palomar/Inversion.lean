module

public import Palomar.Basic

@[expose] public section

/-!
# Inversion in an automorphic loop

We follow the short proof of Vojtěchovský, *Three lectures on automorphic loops*,
Propositions 1.2–1.4.  A useful way to use the automorphic hypothesis is this:
if two elements of the multiplication group agree at the identity, their relative
permutation preserves products and inverses.  This also gives a direct formula for
the action of inversion by conjugation on the entire multiplication group.
-/

namespace Palomar.Loop

open Equiv

universe u

variable {Q : Type u} (L : Loop Q)

/-- The solution to `x * a = e`. For an automorphic loop it is also a left inverse. -/
noncomputable def inv (x : Q) : Q := (L.left x)⁻¹ L.e

@[simp] theorem mul_inv (x : Q) : L.mul x (L.inv x) = L.e :=
  (L.left x).apply_symm_apply L.e

theorem inv_eq_of_mul_eq {x y : Q} (h : L.mul x y = L.e) : L.inv x = y :=
  (L.left_bijective x).1 ((L.mul_inv x).trans h.symm)

@[simp] theorem inv_e : L.inv L.e = L.e :=
  L.inv_eq_of_mul_eq (L.one_mul _)

section Transport

variable (ha : L.Automorphic) {p q : Perm Q}
  (hp : p ∈ L.mlt) (hq : q ∈ L.mlt) (he : p L.e = q L.e)

include ha hp hq he

/-- Two transporters from the identity to the same point differ by an automorphism. -/
theorem relative_isAut : L.IsAut (q⁻¹ * p) := by
  apply ha _ (L.mlt.mul_mem (L.mlt.inv_mem hq) hp)
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
  exact he

theorem transport_mul {x y z w : Q} (hx : p x = q z) (hy : p y = q w) :
    p (L.mul x y) = q (L.mul z w) := by
  have h := L.relative_isAut ha hp hq he x y
  rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Perm.inv_eq_iff_eq.mpr hx, Perm.inv_eq_iff_eq.mpr hy, Perm.inv_eq_iff_eq] at h
  exact h

theorem transport_inv {x z : Q} (hx : p x = q z) :
    p (L.inv x) = q (L.inv z) := by
  have h := L.transport_mul ha hp hq he hx
    (show p (L.inv x) = q (q.symm (p (L.inv x))) from (q.apply_symm_apply _).symm)
  rw [L.mul_inv, he] at h
  exact q.symm_apply_eq.mp (L.inv_eq_of_mul_eq (q.injective h.symm)).symm

end Transport

theorem flexible (ha : L.Automorphic) (x y : Q) :
    L.mul (L.mul x y) x = L.mul x (L.mul y x) := by
  let z := (L.left x).symm (L.right x y)
  have hz : L.right x y = L.left x z := ((L.left x).apply_symm_apply _).symm
  have ht := L.transport_mul ha (L.right_mem x) (L.left_mem x) (by simp)
    (show L.right x x = L.left x x from rfl) hz
  exact ht.trans (congrArg (L.left x) hz.symm)

theorem inv_mul (ha : L.Automorphic) (x : Q) : L.mul (L.inv x) x = L.e := by
  apply (L.left_bijective x).1
  rw [← L.flexible ha, L.mul_inv, L.one_mul, L.mul_one]

theorem inv_inv (ha : L.Automorphic) (x : Q) : L.inv (L.inv x) = x :=
  L.inv_eq_of_mul_eq (L.inv_mul ha x)

/-- Flexibility also holds with the last occurrence of the variable inverted. -/
theorem flexible_inv (ha : L.Automorphic) (x y : Q) :
    L.mul x (L.mul y (L.inv x)) = L.mul (L.mul x y) (L.inv x) :=
  L.transport_inv ha (L.mlt.mul_mem (L.left_mem x) (L.left_mem y))
    (L.left_mem (L.mul x y)) (by simp) (x := x) (z := x) (L.flexible ha x y).symm

/-- The antiautomorphic inverse property, manuscript §2.2. -/
theorem aaip (ha : L.Automorphic) (x y : Q) :
    L.inv (L.mul x y) = L.mul (L.inv y) (L.inv x) := by
  let a := L.mul x y
  let b := (L.left a).symm x
  have hab : L.mul a b = x := (L.left a).apply_symm_apply x
  let p := L.left a * L.left b
  have hp : p ∈ L.mlt := L.mlt.mul_mem (L.left_mem _) (L.left_mem _)
  have he : p L.e = L.left x L.e := by
    change L.mul a (L.mul b L.e) = L.mul x L.e
    rw [L.mul_one, L.mul_one, hab]
  have hb : p b = L.left x (L.inv y) := by
    have h : p (L.inv b) = L.left x y := by
      change L.mul a (L.mul b (L.inv b)) = a
      rw [L.mul_inv, L.mul_one]
    simpa only [L.inv_inv ha] using L.transport_inv ha hp (L.left_mem x) he h
  let c := (L.left b).symm (L.inv a)
  have hbc : L.mul b c = L.inv a := (L.left b).apply_symm_apply _
  have hc : p c = L.left x (L.inv x) := by
    change L.mul a (L.mul b c) = L.mul x (L.inv x)
    rw [hbc, L.mul_inv, L.mul_inv]
  have h := L.transport_mul ha hp (L.left_mem x) he hb hc
  rw [hbc] at h
  change L.mul a (L.mul b (L.inv a)) = L.mul x _ at h
  rw [L.flexible_inv ha, hab] at h
  exact (L.left_bijective x).1 h

/-- The inversion permutation. -/
noncomputable def inversion (ha : L.Automorphic) : Perm Q where
  toFun := L.inv
  invFun := L.inv
  left_inv := L.inv_inv ha
  right_inv := L.inv_inv ha

variable (ha : L.Automorphic)

@[simp] theorem inversion_apply (x : Q) : L.inversion ha x = L.inv x := rfl

@[simp] theorem inversion_inv : (L.inversion ha)⁻¹ = L.inversion ha := rfl

@[simp] theorem inversion_mul_self : L.inversion ha * L.inversion ha = 1 := by
  exact inv_mul_cancel (L.inversion ha)

theorem inversion_conj_left (x : Q) :
    L.inversion ha * L.left x * (L.inversion ha)⁻¹ = L.right (L.inv x) := by
  ext y
  change L.inv (L.mul x (L.inv y)) = L.mul y (L.inv x)
  rw [L.aaip ha, L.inv_inv ha]

theorem inversion_conj_right (x : Q) :
    L.inversion ha * L.right x * (L.inversion ha)⁻¹ = L.left (L.inv x) := by
  ext y
  change L.inv (L.mul (L.inv y) x) = L.mul (L.inv x) y
  rw [L.aaip ha, L.inv_inv ha]

theorem commute_inversion {g : Perm Q} (hg : g ∈ L.mlt) (he : g L.e = L.e) :
    Commute g (L.inversion ha) := by
  apply Perm.commute_iff_functionCommute.mpr
  intro x
  exact L.transport_inv ha hg (L.mlt.one_mem) he
    (show g x = (1 : Perm Q) (g x) from rfl)

/-- Conjugation by inversion switches the left translation part of any transporter
to a right translation and preserves its inner part. -/
theorem inversion_conj (g : Perm Q) (hg : g ∈ L.mlt) :
    L.inversion ha * g * (L.inversion ha)⁻¹ =
      L.right (L.inv (g L.e)) * (L.left (g L.e))⁻¹ * g := by
  ext x
  let q := L.left (g L.e)
  have h : g (L.inv x) = q (L.inv (q.symm (g x))) :=
    L.transport_inv ha hg (L.left_mem _) (by simp) (q.apply_symm_apply _).symm
  change L.inv (g (L.inv x)) = L.mul (q.symm (g x)) (L.inv (g L.e))
  rw [h]
  exact (L.aaip ha _ _).trans (congrArg (fun z => L.mul z _) (L.inv_inv ha _))

theorem inversion_conj_mem {g : Perm Q} (hg : g ∈ L.mlt) :
    L.inversion ha * g * (L.inversion ha)⁻¹ ∈ L.mlt := by
  rw [L.inversion_conj ha g hg]
  exact L.mlt.mul_mem (L.mlt.mul_mem (L.right_mem _) (L.mlt.inv_mem (L.left_mem _))) hg

/-- Manuscript §2.2, [19, Corollary 2.6]. -/
theorem inversion_normalizes : L.inversion ha ∈ Subgroup.normalizer L.mlt := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨L.inversion_conj_mem ha, fun h => ?_⟩
  have h' := L.inversion_conj_mem ha h
  rw [← mul_assoc, ← mul_assoc, L.inversion_mul_self ha, _root_.one_mul, mul_assoc,
    L.inversion_inv ha, L.inversion_mul_self ha, _root_.mul_one] at h'
  exact h'

theorem commutative_of_inversion_mem (h : L.inversion ha ∈ L.mlt) :
    L.Commutative := by
  have hJ := ha _ h (by simp)
  intro x y
  apply (L.inversion ha).injective
  exact (hJ x y).trans (L.aaip ha y x).symm

theorem inversion_not_mem (hn : ¬L.Commutative) : L.inversion ha ∉ L.mlt :=
  fun h => hn (L.commutative_of_inversion_mem ha h)

theorem inversion_ne_one (hn : ¬L.Commutative) : L.inversion ha ≠ 1 := by
  intro h
  apply L.inversion_not_mem ha hn
  rw [h]
  exact L.mlt.one_mem

theorem inversion_eq_one_iff : L.inversion ha = 1 ↔ ∀ x, L.mul x x = L.e := by
  constructor
  · intro hj x
    have hx : L.inv x = x := Equiv.congr_fun hj x
    simpa only [hx] using L.mul_inv x
  · intro h
    ext x
    exact L.inv_eq_of_mul_eq (h x)

/-- Equation (2) of the manuscript.  Equality of transported inversions is an
invariant equivalence relation. Its universal case would make inversion trivial. -/
theorem commute_inversion_iff (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    {g : Perm Q} (hg : g ∈ L.mlt) : Commute g (L.inversion ha) ↔ g L.e = L.e := by
  refine ⟨fun h => ?_, L.commute_inversion ha hg⟩
  let d (x : Q) := L.left x * L.inversion ha * (L.left x)⁻¹
  have de : d L.e = L.inversion ha := by simp [d]
  have transport (p : Perm Q) (hp : p ∈ L.mlt) :
      d (p L.e) = p * L.inversion ha * p⁻¹ := by
    let q := L.left (p L.e)
    have hc := L.commute_inversion ha (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem (p L.e))) hp)
      (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; simp)
    have hc' := congrArg (fun z => q * z * p⁻¹) hc.eq
    change q * L.inversion ha * q⁻¹ = _
    change q * (q⁻¹ * p * L.inversion ha) * p⁻¹ =
      q * (L.inversion ha * (q⁻¹ * p)) * p⁻¹ at hc'
    simpa only [mul_assoc, mul_inv_cancel, _root_.mul_one, mul_inv_cancel_left] using hc'.symm
  have equivariant (p : Perm Q) (hp : p ∈ L.mlt) (x : Q) :
      d (p x) = p * d x * p⁻¹ := by
    simpa only [Perm.mul_apply, left_apply, L.mul_one, mul_inv_rev, mul_assoc, d] using
      transport (p * L.left x) (L.mlt.mul_mem hp (L.left_mem x))
  have hi : L.Invariant (fun x y => d x = d y) := by
    intro p hp x y hxy
    rw [equivariant p hp, equivariant p hp, hxy]
  rcases hs (fun x y => d x = d y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ hi with hinj | hall
  · apply hinj
    rw [transport g hg, h.eq, mul_inv_cancel_right, de]
  · apply False.elim
    apply hj
    ext x
    have hc : d x = d L.e := hall x L.e
    rw [de] at hc
    calc
      L.inversion ha x = d x x := congrArg (fun p : Perm Q => p x) hc.symm
      _ = x := by
        have hx : (L.left x)⁻¹ x = L.e := Perm.inv_eq_iff_eq.mpr (L.mul_one x).symm
        rw [show d x = _ from rfl, Perm.mul_apply, Perm.mul_apply, hx, inversion_apply,
          inv_e, left_apply, L.mul_one]

end Palomar.Loop
