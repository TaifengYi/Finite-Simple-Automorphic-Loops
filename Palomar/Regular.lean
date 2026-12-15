module

public import Palomar.DiagonalDefects

/-!
# A regular normal group forces affine translations

The defect argument in §2.3 applies to *any* regular group normalized by both
sets of translations, even when the regular group is not the socle. Therefore
the nonabelian regular case needs neither an odd-order theorem nor a
classification of primitive permutation groups.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

universe u

variable {Q : Type u} (L : Loop Q) (N : Subgroup (Perm Q))
  (hReg : Function.Bijective fun n : N => n.val L.e)

/-- Coordinates on the loop provided by a regular permutation group. -/
noncomputable def regularEquiv : N ≃ Q := Equiv.ofBijective _ hReg

@[simp] theorem regularEquiv_apply (a : N) : L.regularEquiv N hReg a = a.val L.e := rfl

/-- A permutation normalizing a regular group is affine in regular coordinates. -/
theorem affine_of_normalizes {g : Perm Q}
    (hg : ∀ n ∈ N, g * n * g⁻¹ ∈ N) (a b : N) :
    let e := L.regularEquiv N hReg
    e.symm (g (e (a * b))) = e.symm (g (e a)) * (e.symm (g L.e))⁻¹ * e.symm (g (e b)) := by
  let e := L.regularEquiv N hReg
  let t := e.symm (g L.e)
  let α : N → N := fun n => ⟨g * n.val * g⁻¹, hg n.val n.property⟩
  have hα (n : N) : e.symm (g (e n)) = α n * t := by
    apply e.symm_apply_eq.mpr
    have ht : t.val L.e = g L.e := e.apply_symm_apply _
    change g (n.val L.e) = g (n.val (g⁻¹ (t.val L.e)))
    rw [ht, Perm.inv_def, Equiv.symm_apply_apply]
  have hm : α (a * b) = α a * α b := by
    apply Subtype.ext
    change g * (a.val * b.val) * g⁻¹ = g * a.val * g⁻¹ * (g * b.val * g⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left]
  change e.symm (g (e (a * b))) = e.symm (g (e a)) * t⁻¹ * e.symm (g (e b))
  rw [hα, hα, hα, hm, mul_inv_cancel_right, mul_assoc]

include hReg

/-- A nonassociative simple loop admits no nonabelian regular subgroup
normalized by its multiplication group. -/
theorem associative_or_regular_abelian (hs : L.Simple)
    (hNor : ∀ g ∈ L.mlt, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    L.Associative ∨ ∀ m ∈ N, ∀ n ∈ N, Commute m n := by
  let e := L.regularEquiv N hReg
  have hl (a b c : N) : e.symm (L.mul (e a) (e (b * c))) =
      e.symm (L.mul (e a) (e b)) * a⁻¹ * e.symm (L.mul (e a) (e c)) := by
    simpa only [e, left_apply, L.mul_one, Equiv.symm_apply_apply] using
      L.affine_of_normalizes N hReg (hNor _ (L.left_mem (e a))) b c
  have hr (a b c : N) : e.symm (L.mul (e (a * b)) (e c)) =
      e.symm (L.mul (e a) (e c)) * c⁻¹ * e.symm (L.mul (e b) (e c)) := by
    simpa only [e, right_apply, L.one_mul, Equiv.symm_apply_apply] using
      L.affine_of_normalizes N hReg (hNor _ (L.right_mem (e c))) a b
  rcases Diagonal.biaffine_simple L e hl hr hs with h | h
  · exact Or.inl h
  · exact Or.inr fun m hm n hn => congrArg Subtype.val (h ⟨m, hm⟩ ⟨n, hn⟩).eq

end Palomar.Loop
