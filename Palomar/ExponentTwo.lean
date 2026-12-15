module

public import Palomar.TernaryLoop
public import Palomar.TernaryFixed

/-!
# Finite simple automorphic loops of exponent two

The auxiliary elementary abelian group carries a trilinear operation whose
symmetrized endomorphisms have a nonzero common kernel. Irreducibility under
the inner mapping group forces that kernel to be the entire group.
-/

@[expose] public section

namespace Palomar.Loop

variable {Q : Type*} [Finite Q] (L : Loop Q)

/-- Every finite simple automorphic loop of exponent dividing two is associative. -/
theorem associative_of_exponent_two (ha : L.Automorphic)
    (ht : ∀ x, L.mul x x = L.e) (hs : L.Simple) : L.Associative := by
  cases subsingleton_or_nontrivial Q with
  | inl h => exact fun _ _ _ => h.elim _ _
  | inr h =>
    let := L.diamondAddGroup ha ht
    obtain ⟨D, hD, hmap⟩ := L.exists_ternary_laws ha ht hs
    exact L.associative_of_ternary_common ha ht hs D hD hmap hD.exists_fixed

/-- The case where inversion is the identity. -/
theorem associative_of_inversion_eq_one (ha : L.Automorphic)
    (hs : L.Simple) (hj : L.inversion ha = 1) : L.Associative :=
  L.associative_of_exponent_two ha ((L.inversion_eq_one_iff ha).mp hj) hs

end Palomar.Loop
