module

public import Palomar.InnerUnique
public import Palomar.Powers
import Mathlib.Tactic.Group

/-!
# Products of two involution labels

For loop involutions `c,b`, the product of their label steps is determined
by the single element `x` with `c x = b`. Conjugating that product by the
square of the left translation gives the corresponding expression at `c b`.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q)

/-- The inner mapping comparing right and left translation by the same point. -/
noncomputable def twist (x : Q) : Perm Q := L.right x * (L.left x)⁻¹

theorem twist_mem (ha : L.Automorphic) (x : Q) : L.twist x ∈ L.inn := by
  refine L.mem_inn.mpr ⟨L.mlt.mul_mem (L.right_mem _) (L.mlt.inv_mem (L.left_mem _)), ?_⟩
  change L.mul (L.inv x) x = L.e
  exact L.inv_mul ha _

variable (ha : L.Automorphic)

theorem coreStep_translations (x : Q) :
    L.coreStep ha x = L.left x * (L.right (L.inv x))⁻¹ := by
  rw [← L.inversion_conj_left ha]
  simp only [coreStep, label, mul_inv_rev, inversion_inv, mul_assoc]

theorem coreStep_inverse (x : Q) :
    L.coreStep ha (L.inv x) = (L.coreStep ha x)⁻¹ := by
  rw [coreStep, L.label_inversion ha]
  simp only [coreStep, mul_inv_rev, inversion_inv, label_inv, mul_assoc,
    inversion_mul_self, _root_.mul_one]

theorem coreStep_right (x y : Q) :
    L.coreStep ha (L.mul x y) = L.right y * L.coreStep ha x * (L.right y)⁻¹ *
      L.coreStep ha y := by
  have h := L.label_equivariant ha (L.right_mem y) x
  have he := L.label_transport ha (L.right y) (L.right_mem y)
  rw [right_apply] at h
  rw [right_apply, L.one_mul] at he
  unfold coreStep
  rw [h,he]
  simp only [mul_assoc, inv_mul_cancel_left, inversion_mul_self,
    _root_.one_mul, ← mul_assoc (L.inversion ha) (L.inversion ha)]

include ha

theorem twist_equivariant {g : Perm Q} (hg : g ∈ L.inn) (x : Q) :
    L.twist (g x) = g * L.twist x * g⁻¹ := by
  have hg' := ha g (L.inn_le_mlt hg) (L.inn_fix hg)
  have hl : g * L.left x * g⁻¹ = L.left (g x) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    exact Equiv.ext (hg' x)
  have hr : g * L.right x * g⁻¹ = L.right (g x) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    exact Equiv.ext fun y => hg' y x
  rw [twist, twist, ← conj_mul, ← conj_inv, hl, hr]

variable {c b : Q} (hc : L.inv c = c)

include hc

omit ha in
theorem left_sq_mem : L.left c ^ 2 ∈ L.inn := by
  refine L.mem_inn.mpr ⟨L.mlt.pow_mem (L.left_mem _) _, ?_⟩
  rw [sq, Perm.mul_apply, left_apply, left_apply, L.mul_one]
  simpa only [hc] using L.mul_inv c

theorem coreStep_mul_left : L.coreStep ha c * L.left c = L.right c := by
  have hl := L.coreStep_translations ha c
  rw [hc] at hl
  have hi : L.coreStep ha c = (L.coreStep ha c)⁻¹ :=
    mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)
  rw [hi, hl, mul_inv_rev, _root_.inv_inv, inv_mul_cancel_right]

/-- If `c x` is another involution, the inner mapping `P_c` inverts `x`. -/
theorem step_inverts_factor {x : Q} (hb : L.inv (L.mul c x) = L.mul c x) :
    L.coreStep ha c x = L.inv x := by
  have h := L.aaip ha c x
  rw [hb,hc] at h
  apply (L.right c).injective
  have ht := L.coreStep_translations ha c
  rw [hc] at ht
  have htr : L.right c * L.coreStep ha c = L.left c := by
    rw [ht, (L.commute_left_right ha c).symm.left_comm, mul_inv_cancel, _root_.mul_one]
  exact (Equiv.congr_fun htr x).trans h

/-- A label product of involutions is an inner mapping at their left quotient. -/
theorem twist_factor {x : Q} (hb : L.inv (L.mul c x) = L.mul c x) :
    L.coreStep ha (L.mul c x) * L.coreStep ha c = L.twist x := by
  let t := L.coreStep ha c
  have ht : t = t⁻¹ := mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)
  have hx : t x = L.inv x := L.step_inverts_factor ha hc hb
  have hm : t ∈ L.inn := L.coreStep_mem_inn ha hc
  have ht' := ha t (L.inn_le_mlt hm) (L.inn_fix hm)
  have hr : t * L.right x * t⁻¹ = L.right (L.inv x) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← hx]
    exact Equiv.ext fun y => ht' y x
  have hp : t * L.coreStep ha x * t⁻¹ = (L.coreStep ha x)⁻¹ := by
    rw [← L.coreStep_equivariant ha hm, hx, L.coreStep_inverse ha]
  rw [L.coreStep_right ha]
  calc
    _ = L.right x * (t * L.right x * t⁻¹)⁻¹ * (t * L.coreStep ha x * t⁻¹) := by
      change L.right x * t * (L.right x)⁻¹ * L.coreStep ha x * t = _
      conv_lhs => arg 2; rw [ht]
      group
    _ = _ := by rw [hr,hp,L.coreStep_translations ha, mul_inv_rev, _root_.inv_inv,
                      mul_assoc, inv_mul_cancel_left, twist]

/-- Double conjugation recovers the inner mapping at the product itself. -/
theorem twist_conj (hb : L.inv b = b) :
    L.left c ^ 2 * (L.coreStep ha b * L.coreStep ha c) * (L.left c ^ 2)⁻¹ =
      L.twist (L.mul c b) := by
  let x := (L.left c)⁻¹ b
  have hx : L.mul c x = b := (L.left c).apply_symm_apply b
  have hh : (L.left c ^ 2) x = L.mul c b := by
    rw [sq, Perm.mul_apply, left_apply, left_apply, hx]
  have hp := L.twist_factor ha hc (x := x) (by rw [hx, hb])
  rw [hx] at hp
  rw [hp, ← L.twist_equivariant ha (L.left_sq_mem hc), hh]

variable {u g : Perm Q} (hu : u ∈ L.inn)
  (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
  (ho : Odd (orderOf u))

include hu ht ho

/-- Odd-order inner mappings inverted by `P_c` come from a pair of involutions. -/
theorem odd_inner_pair :
    ∃ b, L.inv b = b ∧ u = L.coreStep ha b * L.coreStep ha c ∧
      L.left c * u * (L.left c)⁻¹ = L.coreStep ha (L.mul c b) ∧
      Commute u (L.left c * u * (L.left c)⁻¹) := by
  obtain ⟨k,hk⟩ := ho.exists_bit1
  let t := L.coreStep ha c
  let n := u ^ (k+1)
  have hn : n ∈ L.inn := L.inn.pow_mem hu _
  have ht' : t * n * t⁻¹ = n⁻¹ := by
    change (MulAut.conj t) (u ^ (k+1)) = _
    rw [map_pow, MulAut.conj_apply, ht, inv_pow]
  have he : n * t * n⁻¹ * t⁻¹ = u := by
    rw [mul_assoc, mul_assoc, ← mul_assoc t, ← conj_inv, ht', _root_.inv_inv]
    unfold n
    rw [← pow_add, show k+1+(k+1) = orderOf u + 1 by omega, pow_succ, pow_orderOf_eq_one,
      _root_.one_mul]
  have hb : L.inv (n c) = n c := by
    have h := Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hn) (L.inn_fix hn)).eq c
    rw [Perm.mul_apply, Perm.mul_apply, inversion_apply, inversion_apply, hc] at h
    exact h.symm
  refine ⟨n c, hb, ?_, ?_, ?_⟩
  · rw [L.coreStep_equivariant ha hn]
    exact he.symm.trans (by rw [← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)])
  · have h := L.step_pair_eq ha hc ⟨n,hn⟩
    change L.left c * (n * t * n⁻¹ * t⁻¹) * (L.left c)⁻¹ = _ at h
    rwa [he] at h
  · have h := (L.involution_step ha hc hn).1
    change Commute (n * t * n⁻¹ * t⁻¹)
      (L.left c * (n * t * n⁻¹ * t⁻¹) * (L.left c)⁻¹) at h
    rwa [he] at h

omit hc hu ht ho in
theorem commute_twist_of_core (hi : Function.Injective (L.coreStep ha))
    (hg : g ∈ L.inn) {x : Q} (h : Commute g (L.coreStep ha x)) :
    Commute g (L.twist x) := by
  have hx : g x = x := hi ((L.coreStep_equivariant ha hg _).trans h.mul_inv_cancel)
  exact mul_inv_eq_iff_eq_mul.mp ((L.twist_equivariant ha hg x).symm.trans (congrArg _ hx))

omit hc hu ht ho in
/-- Centralizing the first conjugate implies centralizing the second. -/
theorem commute_double (hi : Function.Injective (L.coreStep ha)) {c : Q} (hc : L.inv c = c)
    {u g : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (hg : g ∈ L.inn) (h : Commute g (L.left c * u * (L.left c)⁻¹)) :
    Commute g (L.left c ^ 2 * u * (L.left c ^ 2)⁻¹) := by
  obtain ⟨b,hb,hu',hp,-⟩ := L.odd_inner_pair ha hc hu ht ho
  rw [hu', L.twist_conj ha hc hb]
  rw [hp] at h
  exact L.commute_twist_of_core ha hi hg h

end Palomar.Loop
