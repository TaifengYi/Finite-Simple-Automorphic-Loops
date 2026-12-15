module

public import Palomar.DiagonalQuotient
public import Palomar.OddTransport
public import Palomar.PowerTransport
import Mathlib.Tactic.Group

/-!
# Powers of points inverted by the step of an involution

Suppose that the inversion labels separate points. For a loop involution
`c`, consider the points with odd-order step that are inverted by `P_c`.
At each test point `z`, a single inner mapping permutes this set. Combined
with a commuting pair of displacements this proves that translations by
these points respect all integer powers.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
    {c : Q} (hc : L.inv c = c) (hi : Function.Injective (L.coreStep ha))

include hc hi

section Rotation

variable {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u))

include hu ht ho

/-- The entire displacement orbit at a test point is described by powers
of the single point reached in one step. -/
theorem shift_power (z : Q) (n : ℤ) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    let g := (L.left z)⁻¹ * s * L.left z
    (g ^ n) L.e = L.power (g L.e) n := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  let g := (L.left z)⁻¹ * s * L.left z
  have hn : L.coreStep ha c * u ^ n * (L.coreStep ha c)⁻¹ = (u ^ n)⁻¹ := by
    change MulAut.conj _ _ = _
    rw [map_zpow, MulAut.conj_apply, ht, inv_zpow]
  have hon : Odd (orderOf (u ^ n)) := by
    apply ho.of_dvd_nat
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hX : X ^ n = L.left c * u ^ n * (L.left c)⁻¹ :=
    (map_zpow (MulAut.conj (L.left c)) u n).symm
  have h : Commute u X := (L.odd_inner_pair ha hc hu ht ho).choose_spec.2.2.2
  have hg : g ^ n = (L.left z)⁻¹ * s ^ n * L.left z := by
    simpa only [MulAut.conj_apply, _root_.inv_inv] using
      (map_zpow (MulAut.conj (L.left z)⁻¹) s n).symm
  have hs : s ^ n = u ^ n * (L.left c * u ^ n * (L.left c)⁻¹) := by
    rw [← hX, ← h.mul_zpow]
  change (g ^ n) L.e = L.power (g L.e) n
  rw [hg, hs, (L.shift_apply ha hc (L.inn.zpow_mem hu n) hn hon z).2,
    L.power_step_quotient ha hc hu ht hi, (L.shift_apply ha hc hu ht ho z).2]
  apply hi
  rw [L.coreStep_equivariant ha (L.shiftInner_mem c z), L.coreStep_power ha,
    L.coreStep_power ha, L.coreStep_equivariant ha (L.shiftInner_mem c z)]
  exact map_zpow (MulAut.conj _) _ _

omit hi in
theorem shift_point_odd (z : Q) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    let g := (L.left z)⁻¹ * s * L.left z
    Odd (orderOf (L.coreStep ha (g L.e))) := by
  dsimp only
  rw [(L.shift_apply ha hc hu ht ho z).2, L.coreStep_equivariant ha (L.shiftInner_mem c z),
    ← MulAut.conj_apply, MulEquiv.orderOf_eq, L.step_quotient ha hc hu ht]
  have h : (L.left c)⁻¹ * u ^ 2 * L.left c = MulAut.conj (L.left c)⁻¹ (u ^ 2) := by
    rw [MulAut.conj_apply, _root_.inv_inv]
  rw [h, MulEquiv.orderOf_eq]
  exact ho.of_dvd_nat (orderOf_pow_dvd _)

/-- The right translation at the shifted point commutes with the original
displacement. -/
theorem commute_right_shift (z : Q) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    let g := (L.left z)⁻¹ * s * L.left z
    Commute s (L.right (g L.e)) := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  let g := (L.left z)⁻¹ * s * L.left z
  let w := g L.e
  have hX : X ∈ L.mlt := L.mlt.mul_mem
    (L.mlt.mul_mem (L.left_mem _) (L.inn_le_mlt hu)) (L.mlt.inv_mem (L.left_mem _))
  have hg : g ∈ L.mlt := L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _))
    (L.mlt.mul_mem (L.inn_le_mlt hu) hX)) (L.left_mem _)
  have h₁ : Commute g u := (L.right_displacement_centralizes ha hc hu ht ho hi z).1
  have h₂ : Commute g X := (L.right_displacement_centralizes ha hc hu ht ho hi z).2
  have hw : u w = w := by
    change u (g L.e) = g L.e
    simpa only [Perm.mul_apply, L.inn_fix hu] using Equiv.congr_fun h₁.symm.eq L.e
  have hc₁ : Commute u (L.right w) :=
    (L.commute_translations (ha _ (L.inn_le_mlt hu) (L.inn_fix hu)) hw).2
  have hu' : Commute (L.coreStep ha w) u :=
    (mul_inv_eq_iff_eq_mul.mp ((L.coreStep_equivariant ha hu w).symm.trans (congrArg _ hw)) :
      Commute u (L.coreStep ha w)).symm
  have hw' : Commute (L.twist w) X := by
    rw [L.twist_of_step_inverted ha hc (L.shift_point_inverted ha hc hu ht ho hi z)]
    exact hu'.conj (L.left c)
  obtain ⟨b,-,-,hb,-⟩ := L.odd_inner_pair ha hc hu ht ho
  change X = L.coreStep ha (L.mul c b) at hb
  have hj : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹ := by
    rw [hb,L.coreStep_inverted ha]
  have hh := h₂.inv_left.conj (L.inversion ha)
  rw [hj, Commute.inv_right_iff] at hh
  have hx : Commute (L.coreStep ha w) X := by
    change Commute (L.coreStep ha (g L.e)) X
    rw [coreStep, L.label_transport ha g hg]
    simpa only [L.inversion_inv ha, mul_assoc] using h₂.mul_left hh
  rw [hb] at hx hw'
  have hc₂ := (L.coreStep_commuting_product ha w (L.mul c b)
    (L.shift_point_odd ha hc hu ht ho z) hx hw').2.1.symm
  rw [← hb] at hc₂
  exact hc₁.mul_left hc₂

theorem right_shift_power (z : Q) (n : ℤ) :
    let s := u * (L.left c * u * (L.left c)⁻¹)
    let w := ((L.left z)⁻¹ * s * L.left z) L.e
    L.right (L.power w n) z = (L.right w ^ n) z := by
  let s := u * (L.left c * u * (L.left c)⁻¹)
  let g := (L.left z)⁻¹ * s * L.left z
  let w := g L.e
  have he : s z = L.right w z := by
    have h : (L.left z)⁻¹ (s z) = w := by
      unfold w g
      conv_rhs => rw [Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one]
    change s z = L.left z w
    exact Perm.inv_eq_iff_eq.mp h
  have h := commute_powers_apply (L.commute_right_shift ha hc hi hu ht ho z) he n
  have hp : g ^ n = (L.left z)⁻¹ * s ^ n * L.left z := by
    simpa only [MulAut.conj_apply, _root_.inv_inv] using
      (map_zpow (MulAut.conj (L.left z)⁻¹) s n).symm
  have hk : (g ^ n) L.e = L.power w n := L.shift_power ha hc hi hu ht ho z n
  rw [hp, Perm.mul_apply, Perm.mul_apply, left_apply, L.mul_one, Perm.inv_eq_iff_eq] at hk
  exact hk.symm.trans h

end Rotation

/-- The shift maps the points with odd step inverted by the step at `c`
into themselves. -/
theorem shift_preserves_odd (z : Q) {x : Q}
    (hx : L.coreStep ha c x = L.inv x) (ho : Odd (orderOf (L.coreStep ha x))) :
    L.coreStep ha c (L.shiftInner c z x) = L.inv (L.shiftInner c z x) ∧
      Odd (orderOf (L.coreStep ha (L.shiftInner c z x))) := by
  obtain ⟨u,hu,ht,ho',rfl⟩ := L.exists_step_rotation ha hc hi hx ho
  rw [← (L.shift_apply ha hc hu ht ho' z).2]
  exact ⟨L.shift_point_inverted ha hc hu ht ho' hi z, L.shift_point_odd ha hc hu ht ho' z⟩

/-- An odd-order point inverted by the step of an involution is right
power alternative, provided the inversion labels separate points. -/
theorem right_power_of_step_inverted [Finite Q] {y : Q}
    (hty : L.coreStep ha c y = L.inv y) (hoy : Odd (orderOf (L.coreStep ha y))) (n : ℤ) :
    L.right (L.power y n) = L.right y ^ n := by
  ext z
  let S := {x : Q // L.coreStep ha c x = L.inv x ∧ Odd (orderOf (L.coreStep ha x))}
  let f : S → S := fun x => ⟨L.shiftInner c z x.val, L.shift_preserves_odd ha hc hi z
    x.property.1 x.property.2⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext ((L.shiftInner c z).injective (congrArg Subtype.val h))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf ⟨y,hty,hoy⟩
  have he : L.shiftInner c z x.val = y := congrArg Subtype.val hx
  obtain ⟨u,hu,ht,ho',hk⟩ := L.exists_step_rotation ha hc hi x.property.1 x.property.2
  have h := L.right_shift_power ha hc hi hu ht ho' z n
  dsimp only at h
  rw [(L.shift_apply ha hc hu ht ho' z).2, hk, he] at h
  exact h

/-- The left translation has the same power property by inversion. -/
theorem left_power_of_step_inverted [Finite Q] {y : Q}
    (hty : L.coreStep ha c y = L.inv y) (hoy : Odd (orderOf (L.coreStep ha y))) (n : ℤ) :
    L.left (L.power y n) = L.left y ^ n := by
  have h := congrArg (MulAut.conj (L.inversion ha))
    (L.right_power_of_step_inverted ha hc hi hty hoy (-n))
  rw [map_zpow, MulAut.conj_apply, L.inversion_conj_right ha, L.power_neg ha,
    L.inv_inv ha, MulAut.conj_apply, L.inversion_conj_right ha, zpow_neg] at h
  have h' := congrArg (MulAut.conj (L.inversion ha))
    (L.right_power_of_step_inverted ha hc hi hty hoy (-1))
  rw [map_zpow, MulAut.conj_apply, L.inversion_conj_right ha, L.power_neg_one,
    L.inv_inv ha, MulAut.conj_apply, L.inversion_conj_right ha, zpow_neg_one] at h'
  rw [h]
  simpa only [inv_zpow] using congrArg (fun a : Perm Q => a ^ n) h'.symm

end Palomar.Loop
