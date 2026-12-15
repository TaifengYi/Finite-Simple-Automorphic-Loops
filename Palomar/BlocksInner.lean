module

public import Palomar.BlocksOrbit
public import Palomar.Parity

/-!
# A test for an inner inversion label

The local descent data do not stipulate outerness. But an inner label
cannot have a distinct commuting conjugate. Such a conjugate would give
a loop involution, whereas an inner inversion acts as an automorphism
and forces the loop to be commutative.
-/

@[expose] public section

namespace Palomar.Loop.OrbitData

variable {Q K : Type*} [Group K] [IsSimpleGroup K]
  {L : Loop Q} {j : MulAut K} {d : Q → MulAut K} {P : MulAut K → Prop}

theorem no_inner_commuting (h : L.OrbitData j d P) (hn : ¬ IsMulCommutative K)
    (hj : j ≠ 1) (hin : j ∈ (MulAut.conj : K →* MulAut K).range)
    (u : K) (hne : MulAut.conj u * j * (MulAut.conj u)⁻¹ ≠ j)
    (hc : Commute j (MulAut.conj u * j * (MulAut.conj u)⁻¹)) : False := by
  obtain ⟨k, hk⟩ := hin
  have hmem : L.inversion h.automorphic ∈ L.mlt := by
    have he := h.innerAction_induces k
    rw [hk] at he
    rw [h.induces_inversion.unique h.injective he]
    exact h.innerAction_mem hn hj k
  have hinv : L.inversion h.automorphic ≠ 1 := by
    intro h1
    apply hj
    ext t
    apply h.faithful hn hj
    have he := h.conjugate_action h.induces_inversion t
    rw [h1, _root_.inv_one, _root_.one_mul, _root_.mul_one] at he
    exact he.symm
  obtain ⟨x, hx⟩ := h.class_point u
  have hne' : x ≠ L.e := fun he => hne (by rw [← hx, he, h.base])
  have hx' : L.inv x = x := h.injective (by
    rw [h.inverse x _ (L.mul_inv x), hx, mul_inv_eq_iff_eq_mul.mpr hc.eq])
  have hsq : L.mul x x = L.e := by simpa only [hx'] using L.mul_inv x
  exact L.not_commutative_of_involution h.automorphic (h.simple_nonassociative hn hj).1
    hinv hne' hsq (L.commutative_of_inversion_mem h.automorphic hmem)

end Palomar.Loop.OrbitData
