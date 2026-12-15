module

public import Palomar.Simplicity

/-! # The finite simple automorphic loop conjecture -/

@[expose] public section

namespace Palomar

universe u

/-- Theorem 1 as a proposition. Simplicity is formulated directly using
normal subloops and the conclusion supplies a compatible group structure. -/
def Kinyon : Prop :=
  ∀ (Q : Type u) [Finite Q] (L : Loop Q), L.Automorphic →
    (∀ N : Set Q, L.NormalSubloop N → N = {L.e} ∨ N = Set.univ) → L.IsGroup

end Palomar
