module

public import Palomar.Statement
public import Palomar.Even
public import Palomar.Isolated

/-!
# The two parity cases

This module isolates the two finite-group results needed in odd order.
`Palomar.Main` applies their checked proofs.
-/

@[expose] public section

namespace Palomar

universe u

namespace Loop

variable {Q : Type u} [Finite Q] (L : Loop Q)

/-- A counterexample would have even order. The even-order argument
then rules it out. -/
theorem associative_of_group_theorems (hz : IsolatedInvolutionTheorem)
    (ho : OddOrderTheorem.{u}) (ha : L.Automorphic) (hs : L.Simple) : L.Associative := by
  by_contra hna
  exact hna (L.associative_of_even ha hs (L.even_of_group_theorems ha hz ho hs hna))

end Loop

theorem kinyon_of_group_theorems (hz : IsolatedInvolutionTheorem) (ho : OddOrderTheorem.{u}) :
    Kinyon.{u} := by
  intro Q _ L ha hs
  exact L.isGroup_iff.mpr (L.associative_of_group_theorems hz ho ha (L.simple_iff_normal.mpr hs))

end Palomar
