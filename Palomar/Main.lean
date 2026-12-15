module

public import Palomar.Assembly
import CFSG.LocalAnalysis.ZStar
import CFSG.FeitThompson.OddOrderTheorem

/-!
# Every finite simple automorphic loop is a group

The two group-theoretic inputs in odd order and the Baer–Suzuki theorem
used in even order are supplied by proofs in the accompanying vendor tree.
The classification of the finite simple groups is unnecessary.
-/

@[expose] public section

namespace Palomar

universe u

/-- Theorem 1 of Yi Taifeng, *Finite simple automorphic loops and local descent*.
The conclusion equips the original carrier with exactly the given operation and identity. -/
theorem kinyon : Kinyon.{u} :=
  kinyon_of_group_theorems CFSG.ZStar.glauberman_zStar
    CFSG.FeitThompson.isSolvable_of_odd_natCard

namespace Loop

variable {Q : Type u} [Finite Q] (L : Loop Q)

/-- Every finite simple automorphic loop admits a compatible group structure. -/
theorem isGroup_of_finite_simple_automorphic (ha : L.Automorphic) (hs : L.Simple) :
    L.IsGroup := kinyon Q L ha (L.simple_iff_normal.mp hs)

/-- The associativity identity for the original multiplication. -/
theorem associative_of_finite_simple_automorphic (ha : L.Automorphic) (hs : L.Simple) :
    L.Associative := L.isGroup_iff.mp (L.isGroup_of_finite_simple_automorphic ha hs)

/-- The group, with the original multiplication, identity, and loop inverse. -/
@[instance_reducible] noncomputable def groupOfFiniteSimpleAutomorphic
    (ha : L.Automorphic) (hs : L.Simple) : Group Q :=
  L.groupOfAssociative (L.associative_of_finite_simple_automorphic ha hs)

end Loop
end Palomar
