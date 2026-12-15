module

public import Palomar.DiagonalDelta
public import Palomar.DiagonalPower
import Mathlib.Tactic.Group

/-!
# Transport of odd-order elements inverted by a label product

For an involution c the inner mapping obtained by shifting the starting point
of a left translation by c acts on the whole set of odd-order inner mappings
inverted by the label product of c. The shifting permutation is independent
of the chosen odd-order element.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q)

noncomputable def shiftInner (c z : Q) : Perm Q :=
  (L.left z)⁻¹ * L.left ((L.right c)⁻¹ z) * L.left c

theorem shiftInner_mem (c z : Q) : L.shiftInner c z ∈ L.inn := by
  refine L.mem_inn.mpr ⟨L.mlt.mul_mem
    (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _)) (L.left_mem _)) (L.left_mem _), ?_⟩
  unfold shiftInner
  rw [Perm.mul_apply, Perm.mul_apply, L.left_apply c, L.mul_one, Perm.inv_eq_iff_eq, L.left_apply z,
    L.mul_one]
  exact (L.right c).apply_symm_apply _

theorem shift_fixes_iff {c z : Q} (hc : L.inv c = c) :
    L.shiftInner c z c = c ↔ (L.right c * L.right c) z = z := by
  have h : L.mul c c = L.e := by simpa only [hc] using L.mul_inv c
  unfold shiftInner
  rw [Perm.mul_apply, Perm.mul_apply, L.left_apply c, h, left_apply, L.mul_one,
    Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
  exact eq_comm

variable (ha : L.Automorphic) {c : Q} (hc : L.inv c = c)
    {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u))

include ha

theorem twist_inv (w : Q) : L.twist (L.inv w) = (L.twist w)⁻¹ := by
  have hm := L.twist_mem ha w
  have h := (L.commute_inversion ha (L.inn_le_mlt hm) (L.inn_fix hm)).symm.mul_inv_cancel
  change MulAut.conj (L.inversion ha) (L.twist w) = _ at h
  rw [twist, map_mul, map_inv, MulAut.conj_apply, MulAut.conj_apply,
    L.inversion_conj_right ha, L.inversion_conj_left ha] at h
  rw [show L.twist w = L.right w * (L.left w)⁻¹ from rfl, ← h, mul_inv_rev, _root_.inv_inv]
  rfl

include hc hu ht ho

/-- The right displacement carries c to u(c) after conjugation by any
left translation. -/
theorem shift_apply (z : Q) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    ((L.left z)⁻¹ * s * L.left z) c = u c ∧
      ((L.left z)⁻¹ * s * L.left z) L.e = L.shiftInner c z ((L.left c)⁻¹ (u c)) := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  obtain ⟨_, _, _, he, h⟩ := L.odd_inner_pair ha hc hu ht ho
  have hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹ := by
    unfold X
    rw [he, L.coreStep_inverted ha]
  have h' := L.right_orbit ha hc hu (X := X) rfl hi h 1
  rw [pow_one, pow_one] at h'
  constructor
  · rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact (Equiv.congr_fun h' z).symm
  · change ((L.left z)⁻¹ * s * L.left z) L.e = _
    rw [Perm.mul_apply, Perm.mul_apply, L.left_apply z, L.mul_one, shiftInner,
      Perm.mul_apply ((L.left z)⁻¹ * _), Perm.inv_def (L.left c), apply_symm_apply,
      Perm.mul_apply (L.left z)⁻¹]
    have h'' := Equiv.congr_fun h' ((L.right c)⁻¹ z)
    rw [Perm.mul_apply, Perm.inv_def (L.right c), apply_symm_apply] at h''
    exact congrArg (fun w => (L.left z)⁻¹ w) h''.symm

omit ho in
theorem twist_odd_quotient :
    L.twist ((L.left c)⁻¹ (u c)) = u ^ 2 := by
  have hx : L.mul c ((L.left c)⁻¹ (u c)) = u c := (L.left c).apply_symm_apply _
  have hb : L.inv (L.mul c ((L.left c)⁻¹ (u c))) = L.mul c ((L.left c)⁻¹ (u c)) := by
    rw [hx]
    have hj := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
    exact (Equiv.congr_fun hj.eq c).trans (congrArg u hc)
  rw [← L.twist_factor ha hc hb, hx, L.coreStep_equivariant ha hu, sq]
  have hc₂ := L.coreStep_mul_self ha hc
  have h' := congrArg Inv.inv ht
  rw [mul_inv_rev, mul_inv_rev, _root_.inv_inv, _root_.inv_inv,
    inv_eq_of_mul_eq_one_right hc₂, ← mul_assoc] at h'
  rw [mul_assoc, mul_assoc, ← mul_assoc (L.coreStep ha c), h']

theorem shift_twist (z : Q) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    L.twist (((L.left z)⁻¹ * s * L.left z) L.e) =
      L.shiftInner c z * u ^ 2 * (L.shiftInner c z)⁻¹ := by
  dsimp only
  rw [(L.shift_apply ha hc hu ht ho z).2, L.twist_equivariant ha (L.shiftInner_mem c z),
    L.twist_odd_quotient ha hc hu ht]

variable (hi : Function.Injective (L.coreStep ha))

include hi

/-- The point reached from the identity is inverted by the same label
product, though the left translation used to shift it is arbitrary. -/
theorem shift_point_inverted (z : Q) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    let g := (L.left z)⁻¹ * s * L.left z
    L.coreStep ha c (g L.e) = L.inv (g L.e) := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  let g := (L.left z)⁻¹ * s * L.left z
  have hX : X ∈ L.mlt := L.mlt.mul_mem
    (L.mlt.mul_mem (L.left_mem _) (L.inn_le_mlt hu)) (L.mlt.inv_mem (L.left_mem _))
  have hg : g ∈ L.mlt := L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _))
    (L.mlt.mul_mem (L.inn_le_mlt hu) hX)) (L.left_mem _)
  have hcomm : Commute g u := (L.right_displacement_centralizes ha hc hu ht ho hi z).1
  have he : (u⁻¹ * g) L.e = g L.e := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact (congrArg g (L.inn_fix hu)).symm.trans (Equiv.congr_fun hcomm.eq L.e)
  have hf : (u⁻¹ * g) c = c :=
    Perm.inv_eq_iff_eq.mpr (L.shift_apply ha hc hu ht ho z).1
  have h := L.label_equivariant ha
    (L.mlt.mul_mem (L.mlt.inv_mem (L.inn_le_mlt hu)) hg) c
  rw [hf] at h
  have hc' : Commute (L.label ha c) (u⁻¹ * g) :=
    (mul_inv_eq_iff_eq_mul.mp h.symm : Commute _ _).symm
  have hb : L.label ha c L.e = L.e := by
    have h' := L.coreStep_apply_e ha c
    rw [coreStep, Perm.mul_apply, inversion_apply, L.inv_e] at h'
    exact h'.trans (by simpa only [hc] using L.mul_inv c)
  have hfix : L.label ha c (g L.e) = g L.e := by
    have h' := Equiv.congr_fun hc'.eq L.e
    rw [Perm.mul_apply, Perm.mul_apply (u⁻¹ * g), he, hb, he] at h'
    exact h'
  change (L.label ha c * L.inversion ha) (g L.e) = L.inversion ha (g L.e)
  have hJ : Commute (L.inversion ha) (L.label ha c) :=
    mul_inv_eq_iff_eq_mul.mp ((L.label_inversion ha c).symm.trans (congrArg _ hc))
  rw [hJ.symm.eq, Perm.mul_apply, hfix]

/-- The same shift sends every odd-order element inverted by the label
product to another element inverted by it. -/
theorem shift_inverted (z : Q) :
    let t := L.coreStep ha c
    let v := L.shiftInner c z * u * (L.shiftInner c z)⁻¹
    t * v * t⁻¹ = v⁻¹ := by
  let t := L.coreStep ha c
  let v := L.shiftInner c z * u * (L.shiftInner c z)⁻¹
  let w := ((L.left z)⁻¹ * (u * (L.left c * u * (L.left c)⁻¹)) * L.left z) L.e
  have h : t * L.twist w * t⁻¹ = (L.twist w)⁻¹ := by
    rw [← L.twist_equivariant ha (L.coreStep_mem_inn ha hc), L.shift_point_inverted ha hc hu ht ho hi,
      L.twist_inv ha]
  have hw : L.twist w = v ^ 2 := by
    unfold v
    rw [← MulAut.conj_apply, ← map_pow]
    exact L.shift_twist ha hc hu ht ho z
  rw [hw] at h
  have hv : Odd (orderOf v) := by
    unfold v
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact ho
  obtain ⟨k, hk⟩ := hv.exists_bit1
  have hp : (v ^ 2) ^ (k + 1) = v := by
    rw [← pow_mul, show 2 * (k + 1) = orderOf v + 1 by omega, pow_succ, pow_orderOf_eq_one,
      _root_.one_mul]
  change MulAut.conj t v = v⁻¹
  rw [← hp, map_pow, MulAut.conj_apply, h, inv_pow]

end Palomar.Loop
