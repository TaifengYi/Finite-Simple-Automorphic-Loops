module

public import Palomar.InnerCentral
import Mathlib.Tactic.Group

/-!
# Shifts of a conjugate by an involution translation

Write `l = L_c` with `c` a loop involution. If an odd-order inner
mapping `u` is inverted by `P_c`, then `l u l⁻¹` and `l⁻¹ u l` have
the same centralizer in the inner mapping group. The two-power part of
a change of involution is controlled by the rectangle lemma.
-/

@[expose] public section

namespace Palomar

open Equiv
open scoped commutatorElement

namespace Displacement

/-- Conjugation by a finite-order element cannot properly enlarge the
centralizer of a permutation inside a subgroup containing the conjugator. -/
theorem centralizer_shift {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {l X : G} (hl : l ^ 2 ∈ H)
    (step : ∀ g ∈ H, Commute g (l * X * l⁻¹) → Commute g (l⁻¹ * X * l))
    {g : G} (hg : g ∈ H) :
    Commute g (l * X * l⁻¹) ↔ Commute g (l⁻¹ * X * l) := by
  refine ⟨step g hg, fun hc => ?_⟩
  let h := l ^ 2
  have hh (y : G) (hy : Commute y (l⁻¹ * X * l)) :
      Commute (h * y * h⁻¹) (l * X * l⁻¹) := by
    have he : h * (l⁻¹ * X * l) * h⁻¹ = l * X * l⁻¹ := by unfold h; rw [sq]; group
    simpa only [he] using hy.conj h
  have hn (n : ℕ) : Commute (h ^ (n+1) * g * (h ^ (n+1))⁻¹) (l * X * l⁻¹) := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using hh _ hc
    | succ n ih =>
      have hm : h ^ (n+1) ∈ H := H.pow_mem hl _
      have hc' := hh _ (step _ (H.mul_mem (H.mul_mem hm hg) (H.inv_mem hm)) ih)
      rw [pow_succ' _ (n+1)]
      simpa only [mul_inv_rev, mul_assoc] using hc'
  have h' := hn (orderOf h - 1)
  rwa [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h'

end Displacement

namespace Loop

variable {Q : Type*} [Finite Q] (L : Loop Q) (ha : L.Automorphic)
    {c : Q} (hc : L.inv c = c) {u : Perm Q}
    (hu : u ∈ L.inn) (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) {g : Perm Q}

include hc hu ht ho

/-- A two-power separation allows a change of the base involution in a
single conjugation of an odd-order inner mapping. -/
theorem commute_conj_two (hg : g ∈ L.inn) (he : Commute g u)
    {n : ℕ} (hn : ⁅g, L.coreStep ha c⁆ ^ (2 ^ n) = 1) :
    Commute g (L.left c * u * (L.left c)⁻¹) := by
  have hb : L.inv (g c) = g c := by
    simpa only [Perm.mul_apply, inversion_apply, hc] using
      Equiv.congr_fun (L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)).symm.eq c
  have ht' : L.coreStep ha (g c) * u * (L.coreStep ha (g c))⁻¹ = u⁻¹ := by
    rw [L.coreStep_equivariant ha hg]
    simpa only [map_mul, map_inv, MulAut.conj_apply, he.mul_inv_cancel] using
      congrArg (MulAut.conj g) ht
  have hn' : (L.coreStep ha (g c) * L.coreStep ha c) ^ (2 ^ n) = 1 := by
    rw [L.coreStep_equivariant ha hg]
    rwa [commutatorElement_def, ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)] at hn
  obtain ⟨j,hj⟩ := ho.exists_bit1
  let k := j+1
  have hk : u ^ (k+k) = u := by
    rw [show k+k = orderOf u + 1 by unfold k; omega, pow_succ, pow_orderOf_eq_one, _root_.one_mul]
  obtain ⟨hd,hda⟩ := L.step_of_square_root ha hc hu ht hk
  obtain ⟨hf,hfb⟩ := L.step_of_square_root ha hb hu ht' hk
  have hR : L.StepRectangle ha c (g c) ((u ^ k) c) ((u ^ k) (g c)) k n :=
    ⟨hc,hb,hd,hf,hda.trans hfb.symm,by rw [hda], by rw [hfb],hn'⟩
  have hx := L.step_product_conj ha hc ((u ^ k) c)
  rw [hda] at hx
  have hy : g (L.mul c ((u ^ k) c)) = L.mul c ((u ^ k) c) := by
    rw [ha _ (L.inn_le_mlt hg) (L.inn_fix hg)]
    have h := Equiv.congr_fun (he.pow_right k).eq c
    rw [Perm.mul_apply, Perm.mul_apply] at h
    rw [h]
    exact (L.step_rectangle_eq ha hR).symm
  rw [← hx]
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← L.coreStep_equivariant ha hg, hy]

/-- A change over two-power separation works for the reverse conjugation. -/
theorem commute_rev_conj_two (hi : Function.Injective (L.coreStep ha))
    (hg : g ∈ L.inn) (he : Commute g u)
    {n : ℕ} (hn : ⁅g, L.coreStep ha c⁆ ^ (2 ^ n) = 1) :
    Commute g ((L.left c)⁻¹ * u * L.left c) := by
  let l := L.left c
  let p := (l ^ 2)⁻¹
  let v := p * u * p⁻¹
  have hmem : p ∈ L.inn := L.inn.inv_mem (L.left_sq_mem hc)
  have hv : v ∈ L.inn := L.inn.mul_mem (L.inn.mul_mem hmem hu) (L.inn.inv_mem hmem)
  have hlt : Commute (L.coreStep ha c) l := by
    rw [L.coreStep_translations ha c, hc]
    exact (Commute.refl _).mul_left (L.commute_left_right ha c).symm.inv_left
  have hpt : Commute (L.coreStep ha c) p := (hlt.pow_right 2).inv_right
  have htv : L.coreStep ha c * v * (L.coreStep ha c)⁻¹ = v⁻¹ := by
    unfold v
    rw [← conj_mul, ← conj_mul, hpt.mul_inv_cancel, ht, hpt.inv_right.mul_inv_cancel, ← conj_inv]
  have hov : Odd (orderOf v) := by
    change Odd (orderOf (MulAut.conj p u))
    rwa [MulEquiv.orderOf_eq]
  have hgv : Commute g v := by
    apply (L.commute_double_iff ha hc hv htv hov hi hg).mp
    have h' : L.left c ^ 2 * v * (L.left c ^ 2)⁻¹ = u := by unfold v p l; group
    rwa [h']
  have hh := L.commute_conj_two ha hc hv htv hov hg hgv hn
  have h' : L.left c * v * (L.left c)⁻¹ = (L.left c)⁻¹ * u * L.left c := by
    unfold v p l
    rw [sq]
    group
  rwa [h'] at hh

/-- The two conjugates by a left translation at an involution have the
same centralizer among inner mappings. -/
theorem commute_conj_iff (hi : Function.Injective (L.coreStep ha)) (hg : g ∈ L.inn) :
    Commute g (L.left c * u * (L.left c)⁻¹) ↔ Commute g ((L.left c)⁻¹ * u * L.left c) := by
  refine Displacement.centralizer_shift L.inn (L.left_sq_mem hc) ?_ hg
  intro y hy h
  have he : Commute y u := (L.commute_double_iff ha hc hu ht ho hi hy).mp
    (L.commute_double ha hi hc hu ht ho hy h)
  let t := L.coreStep ha c
  let v := ⁅y,t⁆
  have ht' : t * t = 1 := L.coreStep_mul_self ha hc
  obtain ⟨j,n,hj,hn⟩ := Difference.factor_two ht' y
  have htj : t * (v ^ j) * t⁻¹ = (v ^ j)⁻¹ := by
    change MulAut.conj t (⁅y,t⁆ ^ j) = _
    rw [map_pow, MulAut.conj_apply, Difference.inverted ht', inv_pow]
  have hm : v ^ j ∈ L.inn := by
    have hm' : t ∈ L.inn := L.coreStep_mem_inn ha hc
    apply L.inn.pow_mem
    unfold v
    rw [commutatorElement_def]
    exact L.inn.mul_mem (L.inn.mul_mem (L.inn.mul_mem hy hm') (L.inn.inv_mem hy))
      (L.inn.inv_mem hm')
  have step {x : Perm Q} (hx : Commute y x) (htx : t * x * t⁻¹ = x⁻¹) :
      Commute (v ^ j) x := by
    apply Commute.pow_left
    have hi' : Commute (t * y⁻¹ * t⁻¹) x := by
      have h' := hx.inv_left.conj t
      rwa [htx, Commute.inv_right_iff] at h'
    simpa only [v, commutatorElement_def, mul_assoc] using hx.mul_left hi'
  have hv := step he ht
  have hl : Commute t (L.left c) := by
    unfold t
    rw [L.coreStep_translations ha c, hc]
    exact (Commute.refl _).mul_left (L.commute_left_right ha c).symm.inv_left
  have hx := step h (by
    rw [← conj_mul, ← conj_mul, hl.mul_inv_cancel, ht, hl.inv_right.mul_inv_cancel, ← conj_inv])
  have hr := (L.commute_mixed ha hc hm hu htj ht hj ho hv).2
  rw [hx.commutator_eq, eq_comm, commutatorElement_eq_one_iff_commute] at hr
  have hh : Commute (v ^ j) ((L.left c)⁻¹ * u * L.left c) := by
    simpa only [_root_.inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, _root_.mul_one] using hr.conj (L.left c)⁻¹
  have hk := L.commute_rev_conj_two ha hc hu ht ho hi
    (L.inn.mul_mem (L.inn.inv_mem hm) hy) (hv.inv_left.mul_left he) hn
  simpa only [mul_inv_cancel_left] using hh.mul_left hk

end Loop
end Palomar
