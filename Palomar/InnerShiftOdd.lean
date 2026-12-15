module

public import Palomar.InnerShift
public import Palomar.ShiftOdd

/-! # Odd order for the commutator of a translation square and a step -/

@[expose] public section

namespace Palomar.Loop

open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
    {c b : Q} (hc : L.inv c = c) (hb : L.inv b = b)

include hc hb

theorem square_step_odd [Finite Q] (hs : L.Simple) (he : Even (Nat.card Q))
    (hnc : ¬L.Commutative) :
    Odd (orderOf ⁅L.left c ^ 2,L.coreStep ha b⁆) := by
  rw [L.square_step_commutator ha hc hb, ← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_inv]
  exact L.shift_difference_odd ha hc hs he hnc (L.mul b c)

end Palomar.Loop
