module

public import Palomar.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Data on a conjugacy class used in descent -/

@[expose] public section

namespace Palomar

open Equiv

variable {K Q : Type*} [Group K]

/-- The conjugates of an automorphism under the inner automorphisms. -/
def innerClass (j : MulAut K) : Set (MulAut K) :=
  Set.range fun k : K => MulAut.conj k * j * (MulAut.conj k)⁻¹

namespace Loop

/-- The decomposition of a permutation into a left translation and an automorphism. -/
def AffineMap (L : Loop Q) (g : Perm Q) : Prop :=
  ∃ a : Perm Q, L.IsAut a ∧ ∀ x, g x = L.mul (g L.e) (a x)

/-- The loop on the identity orbit in Theorem 5. The predicate `P` allows a
restriction on the automorphisms inducing its translations, as in Lemma 6. -/
structure OrbitData (L : Loop Q) (j : MulAut K) (d : Q → MulAut K)
    (P : MulAut K → Prop) : Prop where
  automorphic : L.Automorphic
  injective : Function.Injective d
  range_eq : Set.range d = innerClass j
  base : d L.e = j
  inverse : ∀ x y, L.mul x y = L.e → d y = j * d x * j⁻¹
  left : ∀ x, ∃ a : MulAut K, P a ∧ ∀ y, d (L.mul x y) = a * d y * a⁻¹
  right : ∀ x, ∃ a : MulAut K, P a ∧ ∀ y, d (L.mul y x) = a * d y * a⁻¹
  inner : ∀ k : K, ∃ g : Perm Q, L.AffineMap g ∧
    ∀ x, d (g x) = MulAut.conj k * d x * (MulAut.conj k)⁻¹

end Loop

end Palomar
