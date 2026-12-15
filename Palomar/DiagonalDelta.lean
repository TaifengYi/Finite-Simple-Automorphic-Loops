module

public import Palomar.InnerRotation
import Mathlib.Tactic.Group

/-!
# Odd displacements and translations

Let `u` be an inner mapping of odd order inverted by the label of an
involution `c`, and put `X = L_c u L_c⁻¹`. The right translation along
the orbit of `c` is the displacement `s = u X`. Applying two steps of
this displacement to the right translation in a four-letter inner
mapping gives a centralizer identity valid at every point of the loop.
-/

@[expose] public section

namespace Palomar

namespace Displacement

variable {G : Type*} [Group G]

/-- Two consecutive differences of the translated product determine an
element commuting with the odd part inverted by the symmetry. -/
theorem difference {J X s B : G} (ho : Odd (orderOf X))
    (hs : J * s * J⁻¹ = s * (X ^ 2)⁻¹)
    (h₁ : Commute J (B⁻¹ * s⁻¹ * B * s⁻¹))
    (h₂ : Commute J (B⁻¹ * (s ^ 2)⁻¹ * B * (s ^ 2)⁻¹)) :
    Commute (B⁻¹ * s⁻¹ * B * s⁻¹) X := by
  let z := B⁻¹ * s⁻¹ * B * s⁻¹
  have h : Commute J (s * z * s⁻¹) := by
    have he : s * z * s⁻¹ =
        z⁻¹ * (B⁻¹ * (s ^ 2)⁻¹ * B * (s ^ 2)⁻¹) := by unfold z; group
    rw [he]
    exact h₁.inv_right.mul_right h₂
  have hc := h.mul_inv_cancel
  change MulAut.conj J (s * z * s⁻¹) = _ at hc
  have hJ : MulAut.conj J z = z := h₁.mul_inv_cancel
  rw [map_mul, map_inv, map_mul, hJ, MulAut.conj_apply, hs, mul_inv_rev, inv_inv] at hc
  have he : Commute z (X ^ 2) := by
    have h' : (X ^ 2)⁻¹ * z * X ^ 2 = z := by
      apply mul_left_cancel (a := s)
      apply mul_right_cancel (b := s⁻¹)
      simpa only [mul_assoc] using hc
    exact (Commute.inv_left_iff.mp (show Commute (X ^ 2)⁻¹ z from
      mul_inv_eq_iff_eq_mul.mp (by rw [inv_inv, h']))).symm
  obtain ⟨n, hn⟩ := ho.exists_bit1
  have hp : (X ^ 2) ^ (n + 1) = X := by
    rw [← pow_mul, show 2 * (n + 1) = orderOf X + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  simpa only [hp] using he.pow_right (n + 1)

/-- Removing the first factor compares the `k`th product with the initial one. -/
theorem remove_left (H : Subgroup G) {A B s : G} (k : ℕ)
    (h₀ : A * B ∈ H) (hk : A * (s ^ k)⁻¹ * (B * (s ^ k)⁻¹) ∈ H) :
    B⁻¹ * (s ^ k)⁻¹ * B * (s ^ k)⁻¹ ∈ H := by
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using
    H.mul_mem (H.inv_mem h₀) hk

end Displacement

namespace Loop

open Equiv

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

include ha

/-- The four-letter product is inner, with no restriction on `x`. -/
theorem delta_mem_inn {c : Q} (hc : L.inv c = c) (x : Q) :
    L.left (L.inv x) * (L.right c)⁻¹ * (L.left x * (L.right c)⁻¹) ∈ L.inn := by
  have h : (L.right c)⁻¹ L.e = c := Perm.inv_eq_iff_eq.mpr (by
    simpa only [right_apply, hc] using (L.mul_inv c).symm)
  have hx : (L.right c)⁻¹ (L.mul x c) = x := Perm.inv_eq_iff_eq.mpr rfl
  refine L.mem_inn.mpr ⟨L.mlt.mul_mem
    (L.mlt.mul_mem (L.left_mem _) (L.mlt.inv_mem (L.right_mem _)))
    (L.mlt.mul_mem (L.left_mem _) (L.mlt.inv_mem (L.right_mem _))), ?_⟩
  simp only [Perm.mul_apply, h, left_apply, hx, L.inv_mul ha]

/-- The orbit of an involution under an inner mapping of odd order.
The formula itself needs just the commuting pair property. -/
theorem right_orbit {c : Q} (hc : L.inv c = c)
    {u X : Perm Q} (hu : u ∈ L.inn) (hX : L.left c * u * (L.left c)⁻¹ = X)
    (hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹)
    (h : Commute u X) (k : ℕ) :
    L.right ((u ^ k) c) = (u * X) ^ k * L.right c := by
  have hj := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
  have hR : L.right c * u * (L.right c)⁻¹ = X⁻¹ := by
    have he := congrArg (MulAut.conj (L.inversion ha)) hX
    rw [map_mul, map_inv, map_mul] at he
    simpa only [MulAut.conj_apply, hj.mul_inv_cancel, L.inversion_conj_left ha, hc,
      hi] using he
  have hR' : L.right c * ((u ^ k)⁻¹) * (L.right c)⁻¹ = X ^ k := by
    change MulAut.conj (L.right c) ((u ^ k)⁻¹) = _
    rw [map_inv, map_pow, MulAut.conj_apply, hR, inv_pow, _root_.inv_inv]
  have hmem := L.inn.pow_mem hu k
  have h₀ := ha _ (L.inn_le_mlt hmem) (L.inn_fix hmem)
  calc
    _ = u ^ k * L.right c * (u ^ k)⁻¹ := by
      ext y
      rw [Perm.mul_apply, Perm.mul_apply, right_apply, right_apply, h₀]
      simp
    _ = _ := by rw [h.mul_pow, ← hR']; group

/-- In the four-letter products, moving the involution one step around
its orbit gives an inner mapping centralizing `X`. -/
theorem delta_centralizes {c : Q} (hc : L.inv c = c)
    {u X : Perm Q} (hu : u ∈ L.inn) (ho : Odd (orderOf u))
    (hX : L.left c * u * (L.left c)⁻¹ = X)
    (hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹)
    (h : Commute u X) (x : Q) :
    let B := L.left x * (L.right c)⁻¹
    let s := u * X
    B⁻¹ * s⁻¹ * B * s⁻¹ ∈ L.inn ∧ Commute (B⁻¹ * s⁻¹ * B * s⁻¹) X := by
  let B := L.left x * (L.right c)⁻¹
  let s := u * X
  have hm (k : ℕ) : B⁻¹ * (s ^ k)⁻¹ * B * (s ^ k)⁻¹ ∈ L.inn := by
    have hmem := L.inn.pow_mem hu k
    have hj := L.commute_inversion ha (L.inn_le_mlt hmem) (L.inn_fix hmem)
    have hf : L.inv ((u ^ k) c) = (u ^ k) c := by
      simpa only [Perm.mul_apply, inversion_apply, hc] using Equiv.congr_fun hj.symm.eq c
    have hk := L.delta_mem_inn ha hf x
    rw [L.right_orbit ha hc hu hX hi h k, mul_inv_rev] at hk
    refine Displacement.remove_left _ k (L.delta_mem_inn ha hc x) ?_
    simpa only [B, s, mul_assoc] using hk
  have hm₁ : B⁻¹ * s⁻¹ * B * s⁻¹ ∈ L.inn := by simpa only [pow_one] using hm 1
  have hJ {g : Perm Q} (hg : g ∈ L.inn) : Commute (L.inversion ha) g :=
    (L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)).symm
  refine ⟨hm₁, Displacement.difference ?_ ?_ (hJ hm₁) (hJ (hm 2))⟩
  · rw [← hX, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact ho
  · change MulAut.conj (L.inversion ha) (u * X) = u * X * _
    rw [map_mul, MulAut.conj_apply, MulAut.conj_apply, (hJ hu).mul_inv_cancel, hi]
    group

variable {c : Q} (hc : L.inv c = c) {u : Perm Q}
    (hu : u ∈ L.inn) (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u))

include hc hu ht ho

/-- The basic odd right displacement commutes with every left translate of
each of its two components. -/
theorem right_displacement_centralizes (hj : Function.Injective (L.coreStep ha)) (x : Q) :
    let X := L.left c * u * (L.left c)⁻¹
    let s := u * X
    Commute ((L.left x)⁻¹ * s * L.left x) u ∧
      Commute ((L.left x)⁻¹ * s * L.left x) X := by
  let X := L.left c * u * (L.left c)⁻¹
  let U := L.left c ^ 2 * u * (L.left c ^ 2)⁻¹
  let s := u * X
  obtain ⟨b, -, -, hp, h⟩ := L.odd_inner_pair ha hc hu ht ho
  change Commute u X at h
  have hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹ := by
    unfold X
    rw [hp, L.coreStep_inverted ha]
  have hJ := (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm
  have hR : L.right c * u * (L.right c)⁻¹ = X⁻¹ := by
    change MulAut.conj (L.right c) u = X⁻¹
    have he := hi
    change MulAut.conj (L.inversion ha) (L.left c * u * (L.left c)⁻¹) = _ at he
    rw [map_mul, map_mul, map_inv] at he
    simpa only [MulAut.conj_apply, L.inversion_conj_left ha, hc, hJ.mul_inv_cancel] using he
  have hU : L.left c * X * (L.left c)⁻¹ = U := by unfold X U; rw [sq]; group
  have hR' : L.right c * X * (L.right c)⁻¹ = U⁻¹ := by
    have h' := L.left_sq_mem hc
    have hm : U ∈ L.inn := L.inn.mul_mem (L.inn.mul_mem h' hu) (L.inn.inv_mem h')
    have hj' := (L.commute_inversion ha (L.inn_le_mlt hm) (L.inn_fix hm)).symm
    have he := congrArg (MulAut.conj (L.inversion ha)) hU
    rw [map_mul, map_mul, map_inv] at he
    simp only [MulAut.conj_apply, L.inversion_conj_left ha, hc, hi, hj'.mul_inv_cancel,
      ← conj_inv] at he
    rw [← he, _root_.inv_inv]
  have hXU : Commute X U := by
    have he := h.conj (L.left c)
    change Commute X (L.left c * X * (L.left c)⁻¹) at he
    rwa [hU] at he
  have huU : Commute u U := L.commute_double ha hj hc hu ht ho hu h
  have hsX : Commute s X := h.mul_left (Commute.refl _)
  have hsU : Commute s U := huU.mul_left hXU
  let B := L.left x * (L.right c)⁻¹
  let z := B⁻¹ * s⁻¹ * B * s⁻¹
  obtain ⟨hm, hz⟩ := L.delta_centralizes ha hc hu ho (X := X) rfl hi h x
  change Commute z X at hz
  have hzU : Commute z U := L.commute_double ha hj hc hu ht ho hm hz
  have he : L.right c * ((L.left x)⁻¹ * s * L.left x) * (L.right c)⁻¹ =
      s⁻¹ * z⁻¹ := by unfold z B; group
  constructor
  · apply (Commute.conj_iff (L.right c)).mp
    rw [he, hR]
    exact (hsX.inv_left.mul_left hz.inv_left).inv_right
  · apply (Commute.conj_iff (L.right c)).mp
    rw [he, hR']
    exact (hsU.inv_left.mul_left hzU.inv_left).inv_right

/-- In particular each left translation conjugates this right displacement
to a commuting permutation. -/
theorem right_displacement_self (hj : Function.Injective (L.coreStep ha)) (x : Q) :
    let X := L.left c * u * (L.left c)⁻¹
    let s := u * X
    Commute ((L.left x)⁻¹ * s * L.left x) s := by
  have h := L.right_displacement_centralizes ha hc hu ht ho hj x
  exact h.1.mul_right h.2

end Loop

end Palomar
