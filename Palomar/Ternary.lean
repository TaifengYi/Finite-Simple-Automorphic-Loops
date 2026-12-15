module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.Abel

/-!
# Identities of the trilinear operation associated with involutory translations
-/

@[expose] public section

namespace Palomar.Ternary

variable {V : Type*} [AddCommGroup V]

/-- A trilinear operation encoded by endomorphisms `D a b`. The subset
`M` spans the additive group, and its members satisfy additional identities.
In the application, `I + D a b` is an inverse inner mapping for `a,b ∈ M`. -/
structure Laws (M : Set V) (D : V → V → AddMonoid.End V) : Prop where
  two : ∀ x : V, x + x = 0
  span : AddSubgroup.closure M = ⊤
  add_left : ∀ x y z, D (x + y) z = D x z + D y z
  add_right : ∀ x y z, D x (y + z) = D x y + D x z
  flip : ∀ a b c, D a b c = D c b a
  alt : ∀ a b, D a b a = 0
  diag : ∀ a ∈ M, D a a = 0
  zero_comp : ∀ a ∈ M, ∀ b c, D a b * D c a = 0
  jacobi : ∀ a b c, D a b c + D b a c = D a c b
  mapD : ∀ a ∈ M, ∀ b ∈ M, ∀ x y z,
    D (x + D a b x) (y + D a b y) (z + D a b z) = D x y z + D a b (D x y z)
  mapM : ∀ a ∈ M, ∀ b ∈ M, ∀ x ∈ M, x + D a b x ∈ M
  add_mem : ∀ a ∈ M, ∀ b ∈ M, D a b + D b a = 0 → a + b ∈ M

end Palomar.Ternary
