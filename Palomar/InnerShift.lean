module

public import Palomar.InnerEven
public import Palomar.InnerFamily
import Mathlib.Tactic.Group

/-!
# Commutators between translation squares and involution steps

At an involution `c` put `t = P_c` and `h = L_c²`. The commutator of
`h` with any other involution step is a conjugate of a shift difference.
Consequently it centralizes all squares of products with `t`.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
    {c b : Q} (hc : L.inv c = c) (hb : L.inv b = b)

include hc

theorem commute_step_translation :
    Commute (L.coreStep ha c) (L.left c) := by
  rw [L.coreStep_translations ha, hc]
  exact (Commute.refl _).mul_left (L.commute_left_right ha c).symm.inv_left

include ha in
theorem involution_right_sq : L.right c ^ 2 = L.left c ^ 2 := by
  rw [← L.coreStep_mul_left ha hc, (L.commute_step_translation ha hc).mul_pow,
    sq (L.coreStep ha c), L.coreStep_mul_self ha hc, _root_.one_mul]

include ha in
theorem shift_quotient (x : Q) :
    L.mul c ((L.shiftInner c (L.mul x c))⁻¹ c) = (L.left x)⁻¹ ((L.left c ^ 2) x) := by
  have hr : (L.right c)⁻¹ (L.mul x c) = x := Perm.inv_eq_iff_eq.mpr rfl
  rw [shiftInner, hr, mul_inv_rev, mul_inv_rev, _root_.inv_inv, Perm.mul_apply]
  change L.left c ((L.left c).symm _) = _
  rw [apply_symm_apply, ← L.involution_right_sq ha hc, sq]
  rfl

include hb

/-- A commutator of the square and a step is a conjugated shift difference. -/
theorem square_step_commutator :
    let t := L.coreStep ha c
    let h := L.left c ^ 2
    let g := L.shiftInner c (L.mul b c)
    ⁅h,L.coreStep ha b⁆ = h * (t * g⁻¹ * t * g)⁻¹ * h⁻¹ := by
  let h := L.left c ^ 2
  let g := L.shiftInner c (L.mul b c)
  have hg : g⁻¹ ∈ L.inn := L.inn.inv_mem (L.shiftInner_mem _ _)
  have hh : h ∈ L.inn := L.left_sq_mem hc
  have hf {k : Perm Q} (hk : k ∈ L.inn) {x : Q} (hx : L.inv x = x) : L.inv (k x) = k x :=
    (Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hk) (L.inn_fix hk)).symm.eq x).trans
      (congrArg k hx)
  have hd : L.mul b (L.mul c (g⁻¹ c)) = h b := by
    rw [L.shift_quotient ha hc b]
    exact (L.left b).apply_symm_apply _
  have h₁ := L.twist_factor ha hb (x := L.mul c (g⁻¹ c)) (by rw [hd]; exact hf hh hb)
  have h₂ := L.twist_conj ha hc (hf hg hc)
  rw [hd, L.coreStep_equivariant ha hh] at h₁
  rw [L.coreStep_equivariant ha hg, _root_.inv_inv] at h₂
  dsimp only
  rw [commutatorElement_def, ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hb)]
  refine h₁.trans (h₂.symm.trans ?_)
  simp only [mul_inv_rev, _root_.inv_inv,
    ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc), mul_assoc]
  rfl

/-- Exchanging the involutions exchanges the two entries of this commutator. -/
theorem square_step_exchange :
    ⁅L.left c ^ 2,L.coreStep ha b⁆ = ⁅L.coreStep ha c,L.left b ^ 2⁆ := by
  let t := L.coreStep ha c
  let s := L.coreStep ha b
  let h := L.left c ^ 2
  let k := L.left b ^ 2
  have hc' := mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)
  have hb' := mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hb)
  have he : h * (s*t) * h⁻¹ = k * (s*t) * k⁻¹ := by
    have hi := L.aaip ha c b
    rw [hc,hb] at hi
    have hp := congrArg Inv.inv (L.twist_conj ha hb hc)
    rw [← hi, L.twist_inv ha, _root_.inv_inv, conj_inv,
      mul_inv_rev, ← hc', ← hb'] at hp
    exact (L.twist_conj ha hc hb).trans hp.symm
  have ht : Commute t h := (L.commute_step_translation ha hc).pow_right 2
  have hs : Commute s k := (L.commute_step_translation ha hb).pow_right 2
  rw [← conj_mul, ← conj_mul, ht.symm.mul_inv_cancel, hs.symm.mul_inv_cancel] at he
  have ht' : t = t⁻¹ := hc'
  have hs' : s = s⁻¹ := hb'
  have he' : ⁅s,h⁆ = ⁅k,t⁆ := by
    rw [commutatorElement_def, commutatorElement_def, ← ht', ← hs']
    have hss : s * s = 1 := L.coreStep_mul_self ha hb
    have htt : t * t = 1 := L.coreStep_mul_self ha hc
    calc
      _ = s * (h * s * h⁻¹ * t) * t := by simp only [mul_assoc, htt, _root_.mul_one]
      _ = _ := by rw [he, ← mul_assoc s s, hss, _root_.one_mul]
  simpa only [commutatorElement_inv] using congrArg Inv.inv he'

/-- Every square displacement from the first involution centralizes
the commutator of its translation square with the second step. -/
theorem square_step_commutes_sq {d : Q} (hd : L.inv d = d) :
    Commute ⁅L.left c ^ 2,L.coreStep ha b⁆ ((L.coreStep ha d * L.coreStep ha c) ^ 2) := by
  let H := L.left c ^ 2
  let g := L.shiftInner c (L.mul b c)
  have hm : H⁻¹ ∈ L.inn := L.inn.inv_mem (L.left_sq_mem hc)
  have hd' : L.inv (H⁻¹ d) = H⁻¹ d :=
    (Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hm) (L.inn_fix hm)).symm.eq d).trans
      (congrArg (fun x => H⁻¹ x) hd)
  have hx := (L.shift_difference_commutes ha hc hd' (L.mul b c)).inv_left.conj H
  have ht : Commute H (L.coreStep ha c) := (L.commute_step_translation ha hc).symm.pow_left 2
  have hd'' : H * L.coreStep ha (H⁻¹ d) * H⁻¹ = L.coreStep ha d := by
    rw [L.coreStep_equivariant ha hm, _root_.inv_inv]
    group
  have he : H * (L.coreStep ha (H⁻¹ d) * L.coreStep ha c) ^ 2 * H⁻¹ =
      (L.coreStep ha d * L.coreStep ha c) ^ 2 := by
    change MulAut.conj H _ = _
    rw [map_pow, MulAut.conj_apply, ← conj_mul, hd'', ht.mul_inv_cancel]
  rw [he] at hx
  rw [L.square_step_commutator ha hc hb]
  exact hx

/-- In particular the commutator centralizes every odd-order inner mapping
inverted by the first involution step. -/
theorem square_step_centralizes {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹) (ho : Odd (orderOf u)) :
    Commute ⁅L.left c ^ 2,L.coreStep ha b⁆ u := by
  obtain ⟨d,hd,hdu,-⟩ := L.odd_inner_pair ha hc hu ht ho
  have he := L.square_step_commutes_sq ha hc hb hd
  rw [← hdu] at he
  obtain ⟨i,hi⟩ := ho.exists_bit1
  have hx : (u ^ 2) ^ (i+1) = u := by
    rw [← pow_mul, show 2*(i+1) = orderOf u + 1 by omega, pow_succ, pow_orderOf_eq_one,
      _root_.one_mul]
  exact hx ▸ he.pow_right (i+1)

end Palomar.Loop
