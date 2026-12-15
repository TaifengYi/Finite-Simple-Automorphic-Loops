module

public import Palomar.FourthOdd
public import Palomar.CosetExtension
public import Palomar.CosetSimple
import Palomar.SimpleAction
import Mathlib.Tactic.Group

/-!
# The fourth power is nonconstant on every automorphism coset

This proves the full fourth-power statement quoted on page 8 of the
manuscript. In the case of an outer square, we adjoin that square to the
inner automorphisms. Fusion of the square and Burnside transfer reduce
the problem to odd order. The Sylow coordinate calculation excludes odd
order directly, without the odd order theorem.
-/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]

/-- No coset of the inner automorphism group has exponent dividing four. -/
theorem not_all_fourth_one (hna : ¬ IsMulCommutative T) (α : MulAut T)
    (h : ∀ x : T, (MulAut.conj x * α) ^ 4 = 1) : False := by
  have hs := splits_of_four hna α h
  by_cases ha : α ^ 2 = 1
  · have hf (x : T) : α (α x) = x := by
      change (α * α) x = x
      rw [← sq, ha, MulAut.one_apply]
    apply no_four_coset hna α 1
    constructor
    · intro x
      rw [hf, one_mul, inv_one, mul_one]
    · intro x
      have hx := hs x
      rw [hf] at hx
      simpa only [mul_one, mul_assoc] using hx
  obtain ⟨H, β, t, hi, hβ, ht⟩ := coset_extension α h ha
  obtain ⟨P, _, _, hp⟩ :=
    hβ.fusion (normal_centralizer hna H hi) (normal_two hna H hi) ht
  exact hs.no_odd hna (transfer_odd hna H hi P hp)

/-- In every finite nonabelian simple group and for every automorphism α,
some inner multiple has a different fourth power. -/
theorem nonconstant_fourth_power (hna : ¬ IsMulCommutative T) (α : MulAut T) :
    ∃ x : T, (MulAut.conj x * α) ^ 4 ≠ α ^ 4 := by
  by_contra! hc
  have ha : α ^ 4 = 1 := by
    apply centralizes_inner_trivial hna
    intro k
    have he : MulAut.conj k * α * (MulAut.conj k)⁻¹ =
        MulAut.conj (k * (α k)⁻¹) * α := by
      rw [map_mul, map_inv, ← conjugate_inner]
      group
    have hm := hc (k * (α k)⁻¹)
    rw [← he, ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply] at hm
    exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hm).symm
  exact not_all_fourth_one hna α (fun x => (hc x).trans ha)

end Palomar.Diagonal

