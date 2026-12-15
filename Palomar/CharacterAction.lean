module

public import Palomar.Basic
public import Mathlib.RepresentationTheory.Character

/-!
# The commutant of the permutation action of a loop

Section 4.1. Reindexing the matrix product by loop division gives a direct
proof over an arbitrary commutative semiring, avoiding an averaging denominator.
-/

@[expose] public section

namespace Palomar

variable {Q k G : Type*}

namespace Loop

variable (L : Loop Q)

/-- For fixed `y`, the solution to `z * t = y` determines `t` bijectively
in terms of `z`. -/
noncomputable def solveFor (y : Q) : Equiv.Perm Q where
  toFun z := (L.left z).symm y
  invFun t := (L.right t).symm y
  left_inv z := by
    apply (L.right _).injective
    rw [Equiv.apply_symm_apply]
    exact ((L.left z).apply_symm_apply y).symm
  right_inv t := by
    apply (L.left _).injective
    rw [Equiv.apply_symm_apply]
    exact ((L.right t).apply_symm_apply y).symm

@[simp] theorem mul_solveFor (y z : Q) : L.mul z (L.solveFor y z) = y :=
  (L.left z).apply_symm_apply y

/-- For fixed `x,y`, parameterize `w` by `z` using `z * t = y`, `w = x * t`.
Right translation by `t` matches the entries of `A`. Two left translations
match the entries of `B`. The two products thus have equal sums. -/
theorem invariant_matrices_commute [Fintype Q] [CommSemiring k] (A B : Matrix Q Q k)
    (hA : ∀ g ∈ L.mlt, ∀ x y, A (g x) (g y) = A x y)
    (hB : ∀ g ∈ L.mlt, ∀ x y, B (g x) (g y) = B x y) :
    A * B = B * A := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv ((L.solveFor y).trans (L.left x))
  intro z
  let t := L.solveFor y z
  have hzt : L.mul z t = y := L.mul_solveFor y z
  have ha : A (L.mul x t) y = A x z := by
    rw [← hzt]
    exact hA _ (L.right_mem t) x z
  have hb (a : Q) : B a (L.mul a t) = B L.e t := by
    simpa using hB _ (L.left_mem a) L.e t
  change A x z * B z y = B x (L.mul x t) * A (L.mul x t) y
  rw [ha, hb x, ← hb z, hzt, mul_comm]

end Loop

namespace Character

variable [Group G] (p : G →* Equiv.Perm Q)

/-- The permutation representation on functions, with the convention that
the basis vector of `x` is sent to the basis vector of `p g x`. -/
def permRep (k : Type*) [CommSemiring k] : Representation k G (Q → k) where
  toFun g :=
    { toFun := fun f x => f ((p g)⁻¹ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext; intro f
    funext x
    change f ((p 1)⁻¹ x) = f x
    rw [map_one, inv_one, Equiv.Perm.one_apply]
  map_mul' g h := by
    apply LinearMap.ext; intro f
    funext x
    change f ((p (g * h))⁻¹ x) = f ((p h)⁻¹ ((p g)⁻¹ x))
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

theorem permRep_apply [CommSemiring k] (g : G) (f : Q → k) (x : Q) :
    permRep p k g f x = f ((p g)⁻¹ x) := rfl

theorem permRep_single [CommSemiring k] [DecidableEq Q] (g : G) (y : Q) :
    permRep p k g (Pi.single y 1) = Pi.single (p g y) 1 := by
  funext x
  simp only [permRep_apply, Pi.single_apply, Equiv.Perm.inv_eq_iff_eq]

/-- Matrix entries of an intertwiner are constant on the orbits on pairs. -/
theorem matrix_invariant [CommSemiring k] [Fintype Q] [DecidableEq Q]
    (A : Representation.IntertwiningMap (permRep p k) (permRep p k)) (g : G) (x y : Q) :
    LinearMap.toMatrix' A.toLinearMap (p g x) (p g y) =
      LinearMap.toMatrix' A.toLinearMap x y := by
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← permRep_single]
  change A (permRep p k g (Pi.single y 1)) (p g x) = A (Pi.single y 1) x
  rw [A.isIntertwining, permRep_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The commutant is commutative whenever the given action contains all
the translations, even without a faithful action or a transitivity hypothesis. -/
theorem permRep_commutative [CommSemiring k] [Finite Q] (L : Loop Q) (hp : L.mlt ≤ p.range)
    (A B : Representation.IntertwiningMap (permRep p k) (permRep p k)) :
    A.comp B = B.comp A := by
  classical
  let _ := Fintype.ofFinite Q
  apply Representation.IntertwiningMap.ext
  apply LinearMap.toMatrix'.injective
  rw [Representation.IntertwiningMap.comp_toLinearMap, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp]
  apply L.invariant_matrices_commute
  · intro f hf
    obtain ⟨g, rfl⟩ := hp hf
    exact matrix_invariant p A g
  · intro f hf
    obtain ⟨g, rfl⟩ := hp hf
    exact matrix_invariant p B g

/-- The permutation character counts fixed points. -/
theorem permRep_character (k : Type*) [CommRing k] [Finite Q] (g : G) :
    (permRep p k).character g = (Nat.card {x : Q // p g x = x} : k) := by
  classical
  let _ := Fintype.ofFinite Q
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k Q)]
  change Matrix.trace (LinearMap.toMatrix' (permRep p k g)) = _
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix'_apply, permRep_single,
    Pi.single_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [eq_comm]

end Character
end Palomar
