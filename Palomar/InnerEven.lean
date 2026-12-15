module

public import Palomar.OddTransport
public import Palomar.InnerRectangle
import Mathlib.Tactic.Group

/-!
# Transport of squares with no restriction on order

For any two loop involutions `b,c` put `u = P_b P_c`. The shift at `c`
takes `u²` to a permutation again inverted by `P_c`. The two-step
displacement argument works at even order by retaining the square.
-/

@[expose] public section

namespace Palomar

open Equiv

namespace Displacement

variable {G : Type*} [Group G]

/-- The square version of the displacement identity needs no assumption
on the order of the displacement. -/
theorem difference_sq {J X s B : G}
    (hs : J * s * J⁻¹ = s * (X ^ 2)⁻¹)
    (h₁ : Commute J (B⁻¹ * s⁻¹ * B * s⁻¹))
    (h₂ : Commute J (B⁻¹ * (s ^ 2)⁻¹ * B * (s ^ 2)⁻¹)) :
    Commute (B⁻¹ * s⁻¹ * B * s⁻¹) (X ^ 2) := by
  let z := B⁻¹ * s⁻¹ * B * s⁻¹
  have h : Commute J (s * z * s⁻¹) := by
    have he : s * z * s⁻¹ =
        z⁻¹ * (B⁻¹ * (s ^ 2)⁻¹ * B * (s ^ 2)⁻¹) := by unfold z; group
    rw [he]
    exact h₁.inv_right.mul_right h₂
  have hc : Commute (s⁻¹ * J * s) z := by
    simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using h.conj s⁻¹
  have hx := hc.mul_left h₁.inv_left
  have he : s⁻¹ * J * s * J⁻¹ = (X ^ 2)⁻¹ := by
    rw [mul_assoc, mul_assoc, ← mul_assoc J, hs, inv_mul_cancel_left]
  rw [he, Commute.inv_left_iff] at hx
  exact hx.symm

end Displacement

namespace Loop

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic) {c : Q} (hc : L.inv c = c)
    {u X : Perm Q} (hu : u ∈ L.inn)
    (hX : L.left c * u * (L.left c)⁻¹ = X)
    (hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹)
    (h : Commute u X)

include hc hu hX hi h

theorem displacement_shift_sq (x : Q) :
    let s := u * X
    let g := (L.left x)⁻¹ * s * L.left x
    Commute g (u ^ 2) ∧ g c = u c ∧ g L.e = L.shiftInner c x ((L.left c)⁻¹ (u c)) := by
  let s := u * X
  let g := (L.left x)⁻¹ * s * L.left x
  let B := L.left x * (L.right c)⁻¹
  let z := B⁻¹ * s⁻¹ * B * s⁻¹
  have orbit := L.right_orbit ha hc hu hX hi h
  have hm (k : ℕ) : B⁻¹ * (s ^ k)⁻¹ * B * (s ^ k)⁻¹ ∈ L.inn := by
    have hmem := L.inn.pow_mem hu k
    have hj := L.commute_inversion ha (L.inn_le_mlt hmem) (L.inn_fix hmem)
    have hf : L.inv ((u ^ k) c) = (u ^ k) c := by
      simpa only [Perm.mul_apply, inversion_apply, hc] using Equiv.congr_fun hj.symm.eq c
    have hk := L.delta_mem_inn ha hf x
    rw [orbit, mul_inv_rev] at hk
    refine Displacement.remove_left _ k (L.delta_mem_inn ha hc x) ?_
    simpa only [B, s, mul_assoc] using hk
  have hm₁ : z ∈ L.inn := by simpa only [pow_one] using hm 1
  have hJ {w : Perm Q} (hw : w ∈ L.inn) : Commute (L.inversion ha) w :=
    (L.commute_inversion ha (L.inn_le_mlt hw) (L.inn_fix hw)).symm
  have hz : Commute z (X ^ 2) := by
    refine Displacement.difference_sq ?_ (hJ hm₁) (hJ (hm 2))
    change MulAut.conj (L.inversion ha) (u * X) = u * X * _
    rw [map_mul, MulAut.conj_apply, MulAut.conj_apply, (hJ hu).mul_inv_cancel, hi]
    group
  have hR : L.right c * u * (L.right c)⁻¹ = X⁻¹ := by
    have he := congrArg (MulAut.conj (L.inversion ha)) hX
    rw [map_mul, map_inv, map_mul] at he
    simpa only [MulAut.conj_apply, (hJ hu).mul_inv_cancel, L.inversion_conj_left ha, hc,
      hi] using he
  have hr : L.right c * u ^ 2 * (L.right c)⁻¹ = (X ^ 2)⁻¹ := by
    change MulAut.conj _ _ = _
    rw [map_pow, MulAut.conj_apply, hR, inv_pow]
  have he : L.right c * g * (L.right c)⁻¹ = s⁻¹ * z⁻¹ := by unfold g z B; group
  have h₁ := orbit 1
  rw [pow_one,pow_one] at h₁
  refine ⟨?_, ?_, ?_⟩
  · apply (Commute.conj_iff (L.right c)).mp
    rw [he,hr]
    exact (((h.mul_left (Commute.refl _)).pow_right 2).inv_left.mul_left hz.inv_left).inv_right
  · rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact (Equiv.congr_fun h₁ x).symm
  · change g L.e = _
    unfold g
    rw [Perm.mul_apply, Perm.mul_apply, L.left_apply x, L.mul_one, shiftInner,
      Perm.mul_apply ((L.left x)⁻¹ * _), Perm.inv_def (L.left c), apply_symm_apply,
      Perm.mul_apply (L.left x)⁻¹]
    have h' := Equiv.congr_fun h₁ ((L.right c)⁻¹ x)
    rw [Perm.mul_apply, Perm.inv_def (L.right c), apply_symm_apply] at h'
    exact congrArg (fun y => ((L.left x)⁻¹ : Perm Q) y) h'.symm

variable (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)

include ht

/-- The shift preserves inversion of the square. -/
theorem shift_square_inverted (x : Q) :
    let t := L.coreStep ha c
    let v := L.shiftInner c x * u ^ 2 * (L.shiftInner c x)⁻¹
    t * v * t⁻¹ = v⁻¹ := by
  let s := u * X
  let g := (L.left x)⁻¹ * s * L.left x
  let d := L.label ha c
  have hx : X ∈ L.mlt := hX ▸
    L.mlt.mul_mem (L.mlt.mul_mem (L.left_mem c) (L.inn_le_mlt hu)) (L.mlt.inv_mem (L.left_mem c))
  have hg : g ∈ L.mlt := L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _))
    (L.mlt.mul_mem (L.inn_le_mlt hu) hx)) (L.left_mem _)
  obtain ⟨hcomm,hc',he⟩ := L.displacement_shift_sq ha hc hu hX hi h x
  have hd : d L.e = L.e := by
    have h' := L.coreStep_apply_e ha c
    rw [coreStep, Perm.mul_apply, inversion_apply, L.inv_e] at h'
    exact h'.trans (by simpa only [hc] using L.mul_inv c)
  have hgd : g * d * g⁻¹ = u ^ 2 * d := by
    have h₁ : g * d * g⁻¹ = u * d * u⁻¹ := by
      unfold d
      rw [← L.label_equivariant ha hg, ← L.label_equivariant ha (L.inn_le_mlt hu), hc']
    have h₂ : d * u * d⁻¹ = u⁻¹ := by
      unfold d
      rw [coreStep, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (L.inversion ha),
        ← mul_assoc (L.inversion ha * u),
        (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm.mul_inv_cancel,
        ← mul_assoc] at ht
      exact ht
    rw [h₁, mul_assoc, mul_inv_eq_iff_eq_mul.mp
      (show d * u⁻¹ * d⁻¹ = u by rw [← conj_inv, h₂, _root_.inv_inv]), sq, mul_assoc]
  have hfix : d (g L.e) = g L.e := by
    have h₁ := Equiv.congr_fun (mul_inv_eq_iff_eq_mul.mp hgd) L.e
    have h₂ := Equiv.congr_fun hcomm.eq L.e
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hd] at h₁
    rw [Perm.mul_apply, Perm.mul_apply, L.inn_fix (L.inn.pow_mem hu 2)] at h₂
    exact (u ^ 2 : Perm Q).injective (h₁.symm.trans h₂)
  have htw : L.coreStep ha c (g L.e) = L.inv (g L.e) := by
    have hJ : Commute (L.inversion ha) d :=
      mul_inv_eq_iff_eq_mul.mp ((L.label_inversion ha c).symm.trans (congrArg _ hc))
    change (d * L.inversion ha) (g L.e) = L.inversion ha (g L.e)
    rw [hJ.symm.eq, Perm.mul_apply, hfix]
  have hw : L.twist (g L.e) = L.shiftInner c x * u ^ 2 * (L.shiftInner c x)⁻¹ := by
    rw [he, L.twist_equivariant ha (L.shiftInner_mem c x), L.twist_odd_quotient ha hc hu ht]
  dsimp only
  rw [← hw, ← L.twist_equivariant ha (L.coreStep_mem_inn ha hc), htw, L.twist_inv ha]

omit hu hX hi h ht

variable {b : Q} (hb : L.inv b = b)

include hb

/-- The shifted square identity, for a pair of arbitrary loop involutions. -/
theorem shift_pair_inverted (x : Q) :
    let t := L.coreStep ha c
    let u := L.coreStep ha b * t
    let v := L.shiftInner c x * u ^ 2 * (L.shiftInner c x)⁻¹
    t * v * t⁻¹ = v⁻¹ := by
  let t := L.coreStep ha c
  let u := L.coreStep ha b * t
  have hm : u ∈ L.inn := L.inn.mul_mem (L.coreStep_mem_inn ha hb) (L.coreStep_mem_inn ha hc)
  have ht : t * u * t⁻¹ = u⁻¹ := by
    unfold u t
    rw [mul_assoc (L.coreStep ha c), mul_inv_cancel_right, mul_inv_rev,
      ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc),
      ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hb)]
  have hu : u (L.mul c b) = L.mul c b := by
    have hu' : u = L.label ha b * L.label ha c := by
      unfold u t
      conv_lhs => arg 2; rw [mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)]
      simp only [coreStep, mul_inv_rev, label_inv, mul_assoc, mul_inv_cancel_left]
    rw [hu']
    exact L.labels_fix_product ha hc hb
  have hcomm : Commute u (L.coreStep ha (L.mul c b)) :=
    mul_inv_eq_iff_eq_mul.mp ((L.coreStep_equivariant ha hm _).symm.trans (congrArg _ hu))
  exact L.shift_square_inverted ha hc hm (L.step_product_conj ha hc b).symm
    (L.coreStep_inverted ha _) hcomm ht x

/-- The difference between the step at `c` and its conjugate by the shift
centralizes the squares of all products with the step at `c`. -/
theorem shift_difference_commutes (x : Q) :
    let t := L.coreStep ha c
    let g := L.shiftInner c x
    Commute (t * g⁻¹ * t * g) ((L.coreStep ha b * t) ^ 2) := by
  let t := L.coreStep ha c
  let g := L.shiftInner c x
  let w := (L.coreStep ha b * t) ^ 2
  have h₁ : t * w * t⁻¹ = w⁻¹ := by
    change (MulAut.conj t) ((L.coreStep ha b * t) ^ 2) = _
    rw [map_pow, MulAut.conj_apply, mul_assoc t, mul_inv_cancel_right,
      ← inv_pow, mul_inv_rev, ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc),
      ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hb)]
  have h₂ : t * (g * w * g⁻¹) * t⁻¹ = (g * w * g⁻¹)⁻¹ := L.shift_pair_inverted ha hc hb x
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    _ = t * (g⁻¹ * (t * (g * w * g⁻¹) * t⁻¹) * g) * t⁻¹ := by
      change t * g⁻¹ * t * g * w * (t * g⁻¹ * t * g)⁻¹ = _
      group
    _ = _ := by
      rw [h₂, show g⁻¹ * (g * w * g⁻¹)⁻¹ * g = w⁻¹ by group,
        ← conj_inv, h₁, _root_.inv_inv]

end Loop

end Palomar
