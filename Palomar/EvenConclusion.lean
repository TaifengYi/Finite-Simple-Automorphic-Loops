module

public import Palomar.DiagonalCoprime
public import Palomar.InvolutionClosure
public import Palomar.ExponentTwo
public import Palomar.OddRotation

/-!
# From involution translations to associativity

Once the translations at loop involutions square to the identity, a
nonabelian counterexample would have a nonidentity odd-order right translation
centralizing a nontrivial normal subgroup of the multiplication group.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} [Finite Q] (L : Loop Q) (ha : L.Automorphic)
  (hs : L.Simple) (he : Even (Nat.card Q))

include ha hs he

theorem associative_of_involution_squares
    (h : ¬L.Commutative → ∀ b, L.inv b = b → L.left b ^ 2 = 1) : L.Associative := by
  by_cases hj : L.inversion ha = 1
  · exact L.associative_of_inversion_eq_one ha hs hj
  obtain ⟨c, hc, hn⟩ := L.exists_fixed_inversion ha he
  have hnc := L.not_commutative_of_involution ha hs hj hn
    (by simpa only [hc] using L.mul_inv c)
  obtain ⟨u, hu, hp, ho, ht⟩ := L.exists_odd_rotation ha hs he hnc hc hn
  have hne : u ≠ 1 := fun h => hp.ne_one (by rw [h, orderOf_one])
  obtain ⟨x, hx, hcomm⟩ := L.exists_right_centralizing_involutions ha hc
    (L.coreStep_injective ha hs hj) hu ht ho hne (h hnc)
  exact L.associative_of_centralizing_involutions ha hs he
    (fun h' => hx (by simpa using Equiv.congr_fun h' L.e)) hcomm

end Palomar.Loop
