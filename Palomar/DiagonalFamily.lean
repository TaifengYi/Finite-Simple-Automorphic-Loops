module

public import Palomar.DiagonalDelta
public import Palomar.DiagonalShift
public import Palomar.InnerFamily
import Mathlib.Tactic.Group

/-!
# A family of commuting directions

Along the orbit of an odd-order inner mapping inverted by `P_c`, all
left translates of the basic right displacement commute with the entire
family of conjugates of the inner mapping by powers of `L_c`.
-/

@[expose] public section

namespace Palomar

namespace Displacement

variable {G : Type*} [Group G]

/-- A two-step shift of the centralizer and the one-step inclusion
suffice to centralize every conjugate in this family. -/
theorem all_shifts (H : Subgroup G) {l u : G} (hl : l ^ 2 ∈ H)
    (h₁ : ∀ g ∈ H, Commute g (l * u * l⁻¹) → Commute g u)
    (h₂ : ∀ g ∈ H, Commute g (l * u * l⁻¹) ↔ Commute g (l⁻¹ * u * l))
    {g : G} (hg : g ∈ H) (hc : Commute g (l * u * l⁻¹)) (k : ℤ) :
    Commute g (l ^ k * u * (l ^ k)⁻¹) := by
  let p := l ^ 2
  let X := l * u * l⁻¹
  let C (i : ℤ) := p ^ i * g * (p ^ i)⁻¹
  have hm (i : ℤ) : C i ∈ H :=
    H.mul_mem (H.mul_mem (H.zpow_mem hl i) hg) (H.inv_mem (H.zpow_mem hl i))
  have step (i : ℤ) : Commute (C (i+1)) X ↔ Commute (C i) X := by
    have he : C (i+1) = p * C i * p⁻¹ := by
      unfold C
      rw [add_comm, zpow_one_add]
      group
    have hx : X = p * (l⁻¹ * u * l) * p⁻¹ := by unfold X p; rw [sq]; group
    rw [he]
    conv_lhs => arg 2; rw [hx]
    rw [Commute.conj_iff]
    exact (h₂ _ (hm i)).symm
  have ha (i : ℤ) : Commute (C i) X := by
    induction i using Int.induction_on with
    | zero => simpa only [C, zpow_zero, inv_one, one_mul, mul_one] using hc
    | succ i ih => exact (step _).mpr ih
    | pred i ih => exact (step _).mp (by rw [sub_add_cancel]; exact ih)
  have hconj (i : ℤ) : p ^ i * C (-i) * (p ^ i)⁻¹ = g := by
    unfold C
    rw [zpow_neg]
    group
  let i := k / 2
  have hp : p ^ i = l ^ (2*i) := by unfold p; rw [zpow_mul, zpow_ofNat]
  rcases show k = 2*i ∨ k = 2*i + 1 by unfold i; omega with he|he
  · have h := (h₁ _ (hm (-i)) (ha (-i))).conj (p ^ i)
    rwa [hconj, hp, ← he] at h
  · have h := (ha (-i)).conj (p ^ i)
    rw [hconj, hp] at h
    rw [he, zpow_add_one]
    simpa only [X, mul_assoc, mul_inv_rev] using h

end Displacement

namespace Loop

open Equiv

variable {Q : Type*} [Finite Q] (L : Loop Q) (ha : L.Automorphic)
    {c : Q} (hc : L.inv c = c) {u : Perm Q}
    (hu : u ∈ L.inn) (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (hi : Function.Injective (L.coreStep ha))

include hc hu ht ho hi

/-- An inner mapping centralizing the first conjugate centralizes them all. -/
theorem commute_conj_family {g : Perm Q} (hg : g ∈ L.inn)
    (he : Commute g (L.left c * u * (L.left c)⁻¹)) (i : ℤ) :
    Commute g (L.left c ^ i * u * (L.left c ^ i)⁻¹) :=
  Displacement.all_shifts L.inn (L.left_sq_mem hc)
    (fun _ hm h => (L.commute_double_iff ha hc hu ht ho hi hm).mp
      (L.commute_double ha hi hc hu ht ho hm h))
    (fun _ hm => L.commute_conj_iff ha hc hu ht ho hi hm) hg he i

/-- A conjugate of the right displacement commutes with the entire family. -/
theorem commute_displacement_family (z : Q) (i : ℤ) :
    let X := L.left c * u * (L.left c)⁻¹
    let s := u * X
    Commute ((L.left z)⁻¹ * s * L.left z)
      (L.left c ^ i * u * (L.left c ^ i)⁻¹) := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  let B := L.left z * (L.right c)⁻¹
  let d := B⁻¹ * s⁻¹ * B * s⁻¹
  obtain ⟨b,-,-,hp,h⟩ := L.odd_inner_pair ha hc hu ht ho
  have hj : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹ := by
    unfold X
    rw [hp, L.coreStep_inverted ha]
  obtain ⟨hm,hd⟩ := L.delta_centralizes ha hc hu ho rfl hj h z
  have hdf := L.commute_conj_family ha hc hu ht ho hi hm hd (i+1)
  have hsf := (L.step_zpower_commute ha hc hu ht ho hi (i+1)).mul_left
    (show Commute X _ from by
      simpa only [zpow_one] using L.step_family_commute ha hc hu ht ho hi 1 (i+1))
  have ht' : Commute (L.coreStep ha c) (L.left c) := by
    rw [L.coreStep_translations ha c, hc]
    exact (Commute.refl _).mul_left (L.commute_left_right ha c).symm.inv_left
  have he : L.right c * ((L.left z)⁻¹ * s * L.left z) * (L.right c)⁻¹ = s⁻¹ * d⁻¹ := by
    unfold d B
    group
  have hR : L.right c * (L.left c ^ i * u * (L.left c ^ i)⁻¹) * (L.right c)⁻¹ =
      (L.left c ^ (i+1) * u * (L.left c ^ (i+1))⁻¹)⁻¹ := by
    rw [← L.coreStep_mul_left ha hc, add_comm, zpow_one_add,
      show L.coreStep ha c * L.left c * (L.left c ^ i * u * (L.left c ^ i)⁻¹) *
        (L.coreStep ha c * L.left c)⁻¹ = L.coreStep ha c *
          (L.left c ^ (1+i) * u * (L.left c ^ (1+i))⁻¹) * (L.coreStep ha c)⁻¹ by
            rw [zpow_one_add]; group]
    rw [← conj_mul, ← conj_mul, (ht'.zpow_right _).mul_inv_cancel, ht,
      (ht'.zpow_right _).inv_right.mul_inv_cancel, zpow_one_add, ← conj_inv]
  apply (Commute.conj_iff (L.right c)).mp
  rw [he,hR]
  exact (hsf.inv_left.mul_left hdf.inv_left).inv_right

end Loop
end Palomar
