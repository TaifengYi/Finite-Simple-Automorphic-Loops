module

public import Palomar.InnerRectangle
import Mathlib.Tactic.Group

/-!
# Commuting odd-order directions

A mixed commutator of two commuting odd-order inner mappings inverted by
`P_a` need not be trivial. Its symmetry under left translation by `a` is
enough to prove that the square of this translation preserves commuting
directions.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- An odd-order permutation in the multiplication group inverted by the
base label is a step at a point in its orbit of the identity. -/
theorem odd_anti_step {z : Perm Q} (hm : z ∈ L.mlt) (ho : Odd (orderOf z))
    (hj : L.inversion ha * z * (L.inversion ha)⁻¹ = z⁻¹) :
    ∃ k : ℕ, L.coreStep ha ((z ^ k) L.e) = z := by
  obtain ⟨j,hj'⟩ := ho.exists_bit1
  let k := j+1
  have hp : L.inversion ha * z ^ k * (L.inversion ha)⁻¹ = (z ^ k)⁻¹ := by
    change MulAut.conj _ _ = _
    rw [map_pow, MulAut.conj_apply, hj, inv_pow]
  have hp' : L.inversion ha * (z ^ k)⁻¹ * L.inversion ha = z ^ k := by
    change L.inversion ha * (z ^ k)⁻¹ * (L.inversion ha)⁻¹ = _
    rw [← conj_inv, hp, _root_.inv_inv]
  refine ⟨k, ?_⟩
  rw [coreStep, L.label_transport ha _ (L.mlt.pow_mem hm k), mul_assoc, mul_assoc,
    ← mul_assoc (L.inversion ha), hp', ← pow_add,
    show k+k = orderOf z + 1 by unfold k; omega, pow_succ, pow_orderOf_eq_one, _root_.one_mul]

variable {a : Q} (h : L.inv a = a)

include h

/-- A point fixed by the involution step has its own step commuting with
left translation by that involution. -/
theorem commute_step_of_fixed {x : Q} (hf : L.coreStep ha a x = x) :
    Commute (L.left a) (L.coreStep ha x) := by
  have hm := L.coreStep_mem_inn ha h
  have he : L.mul a x = L.mul x a := by
    have htr : L.right a * L.coreStep ha a = L.left a := by
      rw [L.coreStep_translations ha, h, (L.commute_left_right ha a).symm.left_comm,
        mul_inv_cancel, _root_.mul_one]
    have he' := Equiv.congr_fun htr x
    rw [Perm.mul_apply, hf, right_apply, left_apply] at he'
    exact he'.symm
  have hx := congrArg (L.coreStep ha) he
  have hx' := L.coreStep_equivariant ha hm x
  rw [hf] at hx'
  have htx : Commute (L.coreStep ha a) (L.coreStep ha x) :=
    mul_inv_eq_iff_eq_mul.mp hx'.symm
  have hl := (L.commute_translations (ha _ (L.inn_le_mlt hm) (L.inn_fix hm)) hf).1
  rw [L.coreStep_left ha, L.coreStep_left ha x, hl.symm.mul_inv_cancel, htx.eq] at hx
  exact mul_inv_eq_iff_eq_mul.mp (mul_right_cancel hx)

theorem commute_left_odd_anti {z : Perm Q} (hm : z ∈ L.mlt) (ho : Odd (orderOf z))
    (hj : L.inversion ha * z * (L.inversion ha)⁻¹ = z⁻¹) (ht : Commute (L.coreStep ha a) z) :
    Commute (L.left a) z := by
  obtain ⟨k,hk⟩ := L.odd_anti_step ha hm ho hj
  have he := Equiv.congr_fun (ht.pow_right k).eq L.e
  rw [Perm.mul_apply, Perm.mul_apply, L.inn_fix (L.coreStep_mem_inn ha h)] at he
  exact hk ▸ L.commute_step_of_fixed ha h he

variable {u v : Perm Q} (hu : u ∈ L.inn) (hv : v ∈ L.inn)
  (htu : L.coreStep ha a * u * (L.coreStep ha a)⁻¹ = u⁻¹)
  (htv : L.coreStep ha a * v * (L.coreStep ha a)⁻¹ = v⁻¹)
  (hou : Odd (orderOf u)) (hov : Odd (orderOf v)) (hc : Commute u v)

include hu hv htu htv hou hov hc

/-- The mixed commutator is unchanged by left translation. -/
theorem commute_mixed :
    let l := L.left a
    Commute l ⁅u, l * v * l⁻¹⁆ ∧ ⁅u, l * v * l⁻¹⁆ = ⁅l * u * l⁻¹, v⁆ := by
  let l := L.left a
  let V := l * v * l⁻¹
  let U := l * u * l⁻¹
  let z := ⁅u,V⁆
  obtain ⟨_,_,_,_,h₁⟩ := L.odd_inner_pair ha h hu htu hou
  obtain ⟨b,_,_,hb,h₂⟩ := L.odd_inner_pair ha h hv htv hov
  have htp : L.coreStep ha a * (u*v) * (L.coreStep ha a)⁻¹ = (u*v)⁻¹ := by
    rw [← conj_mul, htu, htv, mul_inv_rev, hc.inv_inv.eq]
  have hop := (hou.mul hov).of_dvd_nat hc.orderOf_mul_dvd_mul_orderOf
  obtain ⟨_,_,_,_,h₃⟩ := L.odd_inner_pair ha h (L.inn.mul_mem hu hv) htp hop
  rw [← conj_mul] at h₃
  have hUV : Commute U V := (Commute.conj_iff l).mpr hc
  have hpair := Difference.pair hc hUV h₁ h₂ h₃
  refine ⟨?_, Difference.pair_exchange hc hUV h₁ h₂ h₃⟩
  have hm : z ∈ L.mlt := by
    have hm₁ := L.inn_le_mlt hu
    have hm₂ : V ∈ L.mlt := L.mlt.mul_mem
      (L.mlt.mul_mem (L.left_mem _) (L.inn_le_mlt hv)) (L.mlt.inv_mem (L.left_mem _))
    unfold z
    rw [commutatorElement_def]
    exact L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.mul_mem hm₁ hm₂) (L.mlt.inv_mem hm₁))
      (L.mlt.inv_mem hm₂)
  have ho : Odd (orderOf z) := by
    apply hou.of_dvd_nat
    rw [orderOf_dvd_iff_pow_eq_one, show z = ⁅u,V⁆ from rfl,
      hpair.1.commutatorElement_pow_left, pow_orderOf_eq_one]
    simp
  have hj : L.inversion ha * z * (L.inversion ha)⁻¹ = z⁻¹ := by
    have hju := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
    have hjV : L.inversion ha * V * (L.inversion ha)⁻¹ = V⁻¹ := by
      change L.left a * v * (L.left a)⁻¹ = _ at hb
      unfold V l
      rw [hb, L.coreStep_inverted ha]
    unfold z
    rw [conjugate_commutatorElement, hju.mul_inv_cancel, hjV, commutatorElement_inv_right,
      ← commutatorElement_inv]
    simpa only [_root_.inv_inv] using hpair.2.inv_inv.mul_inv_cancel
  have htV : L.coreStep ha a * V * (L.coreStep ha a)⁻¹ = V⁻¹ := by
    have hl : Commute (L.coreStep ha a) l := by
      rw [L.coreStep_translations ha, h]
      exact (Commute.refl _).mul_left (L.commute_left_right ha a).symm.inv_left
    unfold V
    rw [← conj_mul, ← conj_mul, hl.mul_inv_cancel, htv, ← conj_inv, hl.mul_inv_cancel, conj_inv]
  exact L.commute_left_odd_anti ha h hm ho hj (Difference.fixed_cross htu htV hpair.1 hpair.2)

omit h hu hv htu htv hou hov hc in
private theorem commute_difference {G : Type*} [Group G] {x y l : G}
    (h₁ : Commute l ⁅x, l * y * l⁻¹⁆)
    (h₂ : ⁅x, l * y * l⁻¹⁆ = ⁅l * x * l⁻¹, y⁆) :
    Commute (x⁻¹ * (l ^ 2 * x * (l ^ 2)⁻¹)) (l * y * l⁻¹) := by
  have he := h₁.mul_inv_cancel
  conv_lhs at he => arg 1; arg 2; rw [h₂]
  rw [conjugate_commutatorElement,
    show l * (l * x * l⁻¹) * l⁻¹ = l ^ 2 * x * (l ^ 2)⁻¹ by rw [sq]; group] at he
  rw [commutatorElement_def, commutatorElement_def] at he
  apply mul_inv_eq_iff_eq_mul.mp
  let p := l ^ 2 * x * (l ^ 2)⁻¹
  let q := l * y * l⁻¹
  calc
    _ = x⁻¹ * (p * q * p⁻¹) * x := by
      change x⁻¹ * p * q * (x⁻¹ * p)⁻¹ = _
      group
    _ = q := by
      have h' : p * q * p⁻¹ = x * q * x⁻¹ := mul_right_cancel he
      rw [h']
      group

/-- A square of a left translation preserves commutation between odd-order
directions inverted by the corresponding involution. -/
theorem commute_odd_double (hi : Function.Injective (L.coreStep ha)) :
    Commute u (L.left a ^ 2 * v * (L.left a ^ 2)⁻¹) := by
  obtain ⟨h₁,h₂⟩ := L.commute_mixed ha h hu hv htu htv hou hov hc
  have h₃ := commute_difference h₁ h₂
  let p := L.left a ^ 2
  have hp : p ∈ L.inn := L.left_sq_mem h
  have hm : u⁻¹ * (p * u * p⁻¹) ∈ L.inn := L.inn.mul_mem (L.inn.inv_mem hu)
    (L.inn.mul_mem (L.inn.mul_mem hp hu) (L.inn.inv_mem hp))
  have h₄ := L.commute_double ha hi h hv htv hov hm h₃
  have h₅ := h₄.mul_left ((Commute.conj_iff p).mpr hc).inv_left
  rwa [mul_assoc, mul_inv_cancel, _root_.mul_one, Commute.inv_left_iff] at h₅

end Palomar.Loop
