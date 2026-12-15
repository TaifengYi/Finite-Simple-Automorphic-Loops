module

public import Palomar.EvenConclusion
public import Palomar.InnerSquare
public import Palomar.Simplicity

/-!
# Every finite simple automorphic loop of even order is a group

The proof is uniform in the order. It uses Baer–Suzuki for involutions.
-/

@[expose] public section

namespace Palomar.Loop

variable {Q : Type*} [Finite Q] (L : Loop Q)
  (ha : L.Automorphic) (hs : L.Simple) (he : Even (Nat.card Q))

include ha hs he

/-- The even-order case of Theorem 1. -/
theorem associative_of_even : L.Associative :=
  L.associative_of_involution_squares ha hs he fun hnc _ hb =>
    L.left_square_of_involution ha hb hs he hnc

theorem isGroup_of_even : L.IsGroup := L.isGroup_iff.mpr (L.associative_of_even ha hs he)

end Palomar.Loop
