module

public import Palomar.ConjugateInverse
public import Palomar.Fourth
import Mathlib.Tactic.Group

/-!
# Fourth powers on an automorphism coset

For a centerless group the equations below encode an automorphism α
whose square is conjugation by t, with fourth powers trivial throughout
the coset. A group element is real when it is conjugate to its inverse.
-/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T]

structure FourCoset (α : MulAut T) (t : T) : Prop where
  square : ∀ x : T, α (α x) = t * x * t⁻¹
  value : ∀ x : T, (x * α x * t) * (x * α x * t) = 1

/-- The square of a member of the coset cannot centralize a nontrivial
real element of odd order. -/
def NoRealOdd (t : T) : Prop :=
  ∀ z : T, Odd (orderOf z) → t * z * t⁻¹ = z →
    ∀ w : T, w * z * w⁻¹ = z⁻¹ → z = 1

namespace FourCoset

variable {α : MulAut T} {t : T} (h : FourCoset α t)

include h

theorem sq_one : t * t = 1 := by simpa using h.value 1

theorem twist (x : T) : FourCoset (MulAut.conj x * α) (x * α x * t) where
  square z := by
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, h.square]
    group
  value z := by
    have he : z * (MulAut.conj x * α) z * (x * α x * t) =
        z * x * α (z * x) * t := by
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul]
      group
    rw [he]
    exact h.value _

theorem conjugate (g : T) : ∃ β : MulAut T, FourCoset β (g * t * g⁻¹) := by
  have hh := h.twist (g * (α g)⁻¹)
  rw [map_mul α, map_inv α, h.square] at hh
  have he : g * (α g)⁻¹ * (α g * (t * g * t⁻¹)⁻¹) * t = g * t * g⁻¹ := by group
  rw [he] at hh
  exact ⟨_, hh⟩

theorem splitting : SplitsFour α := by
  intro z
  calc
    _ = (z * α z * t) * (z * α z * t) := by
      rw [h.square (α z), h.square z]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [inv_eq_of_mul_eq_one_right h.sq_one]
    _ = 1 := h.value _

theorem odd_fixed {z : T} (ho : Odd (orderOf z)) (hz : α z = z) : z = 1 := by
  have hz4 := h.splitting z
  simp only [hz] at hz4
  have hd : orderOf z ∣ 2 ^ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul]
    simpa only [pow_two, mul_assoc] using hz4)
  exact orderOf_eq_one_iff.mp
    (((Nat.coprime_two_right.mpr ho).pow_right 2).eq_one_of_dvd hd)

theorem no_real [Finite T] : NoRealOdd t := by
  intro z ho hz w hw
  have hs : α (α z) = z := (h.square z).trans hz
  have hp (n : ℕ) : (z ^ n * α z ^ n) ^ 2 = 1 := by
    have hα : α (α (z ^ n)) = z ^ n := by rw [map_pow, map_pow, hs]
    have hh := h.splitting (z ^ n)
    rw [hα, map_pow] at hh
    simpa only [pow_two, mul_assoc] using hh
  obtain ⟨g, hg⟩ := conjugate_inverse z (α z) ho (by
    rw [← map_pow, pow_orderOf_eq_one, map_one]) hp
  exact (h.twist (g * w)⁻¹).odd_fixed ho (by
    rw [MulAut.mul_apply, MulAut.conj_apply, hg, ← hw]
    group)

/-- Some square is nontrivial, since otherwise the automorphism would
send every element to its inverse. -/
theorem some_square (hna : ¬ IsMulCommutative T) :
    ∃ s : T, s ≠ 1 ∧ ∃ β : MulAut T, FourCoset β s := by
  by_cases ht : t = 1
  · suffices ∃ x : T, x * α x * t ≠ 1 by
      obtain ⟨x, hx⟩ := this
      exact ⟨_, hx, _, h.twist x⟩
    by_contra! hn
    have hi (z : T) : α z = z⁻¹ := by
      have hz := hn z
      rw [ht, mul_one] at hz
      exact inv_eq_of_mul_eq_one_right hz |>.symm
    apply hna
    refine ⟨⟨fun a b => ?_⟩⟩
    apply inv_injective
    rw [← hi, map_mul, hi, hi, mul_inv_rev]
  · exact ⟨t, ht, _, h⟩

end FourCoset

end Palomar.Diagonal
