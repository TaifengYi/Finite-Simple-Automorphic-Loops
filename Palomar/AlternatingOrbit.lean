module

public import Palomar.Alternating
public import Palomar.AlternatingAut
public import Palomar.BlocksOrbit
public import Palomar.AlternatingSix

/-!
# Exclusion of alternating socles

Transport the permutation and automorphism results of §3.1 along an
arbitrary given isomorphism of the simple group with an alternating group.
-/

@[expose] public section

namespace Palomar.Loop.OrbitData

open Equiv

variable {Q K A : Type*} [Group K] {L : Loop Q} {j : MulAut K} {d : Q → MulAut K}
  {P : MulAut K → Prop}

variable [Fintype A] [DecidableEq A]

/-- Exclude the almost simple action for any alternating socle in degree
five or at least seven, including after descent. -/
theorem not_alternating_ne_six (h : L.OrbitData j d P) (hj : j ≠ 1)
    (e : K ≃* alternatingGroup A) (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A) : False := by
  have hs : IsSimpleGroup (alternatingGroup A) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
  have : IsSimpleGroup K := e.isSimpleGroup
  have hnK : ¬ IsMulCommutative K := by
    rw [e.isMulCommutative, alternatingGroup.isMulCommutative_iff_card_le_three,
      Nat.card_eq_fintype_card]
    omega
  let ρ := (MulAut.congr e).trans (Alternating.conjugation hn).symm
  have hρ (k : K) : ρ (MulAut.conj k) = (e k : Perm A) := by
    have he : MulAut.congr e (MulAut.conj k) = MulAut.conj (e k) := by
      ext x
      simp [MulAut.congr_apply]
    simp [ρ, he]
  have hJ : Function.Involutive (ρ j) := by
    intro i
    rw [← Perm.mul_apply, ← map_mul, h.induced_square hnK hj, map_one, Perm.one_apply]
  have hJ' : ρ j ≠ 1 := fun h' => hj (ρ.injective (h'.trans (map_one ρ).symm))
  refine L.no_alternating_involution_action (by omega) _ (h.conjugates ρ.toMonoidHom)
    hJ hJ' ?_
  intro t
  obtain ⟨k, rfl⟩ := e.surjective t
  rw [← hρ]
  exact h.full_class ρ.toMonoidHom k

/-- No alternating simple group can be the local group in the
nontrivial inversion case, in any degree. -/
theorem not_alternating (h : L.OrbitData j d P) (hj : j ≠ 1)
    (e : K ≃* alternatingGroup A) (hn : 5 ≤ Fintype.card A) : False := by
  by_cases h6 : Fintype.card A = 6
  · exact h.not_alternating_six hj e h6
  · exact h.not_alternating_ne_six hj e (by omega)

end Palomar.Loop.OrbitData
