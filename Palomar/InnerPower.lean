module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Differences from an involution

For an involution `t`, the commutators `[n,t]` are closed under taking powers.
If no nonidentity one is an involution, each has an odd order, and a square
root of that commutator gives a factorization of `n`.
-/

@[expose] public section

namespace Palomar.Difference

open Subgroup
open scoped commutatorElement

variable {H : Type*} [Group H] {N : Subgroup H} (hn : N.Normal) {t : H}
    (ht : t * t = 1)

include hn in
theorem mem {n : H} (h : n ∈ N) (s : H) : ⁅n,s⁆ ∈ N := by
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc s]
  exact N.mul_mem h (hn.conj_mem _ (N.inv_mem h) s)

include ht in
theorem inverted (n : H) : t * ⁅n,t⁆ * t⁻¹ = ⁅n,t⁆⁻¹ := by
  have hi : t = t⁻¹ := mul_eq_one_iff_eq_inv.mp ht
  rw [commutatorElement_inv, commutatorElement_def, commutatorElement_def,
    mul_assoc _ _ t⁻¹, mul_assoc _ t⁻¹ t⁻¹, ← mul_inv_rev, ht]
  simp only [inv_one, mul_one, ← hi, mul_assoc]

include ht in
theorem self_commutator_pow (n : H) (k : ℕ) : ⁅⁅n,t⁆ ^ k,t⁆ = ⁅n,t⁆ ^ (k + k) := by
  have h : t * (⁅n,t⁆ ^ k) * t⁻¹ = (⁅n,t⁆ ^ k)⁻¹ := by
    change (MulAut.conj t) (⁅n,t⁆ ^ k) = _
    rw [map_pow, MulAut.conj_apply, inverted ht, inv_pow]
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc t, ← conj_inv,
    h, inv_inv, pow_add]

include ht hn

theorem power {n : H} (h : n ∈ N) (k : ℕ) : ∃ m ∈ N, ⁅m,t⁆ = ⁅n,t⁆ ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | one => exact ⟨n, h, by simp⟩
  | more k ih _ =>
    obtain ⟨m, hm, he⟩ := ih
    refine ⟨⁅n,t⁆ * m, N.mul_mem (mem hn h t) hm, ?_⟩
    have hs : ⁅⁅n,t⁆,t⁆ = ⁅n,t⁆ ^ 2 := by
      simpa only [pow_one, one_add_one_eq_two] using self_commutator_pow ht n 1
    rw [commutatorElement_mul_left_eq_conj_mul, he, hs,
      ((Commute.refl ⁅n,t⁆).pow_right k).mul_inv_cancel, ← pow_add]

theorem odd [Finite H] (htr : ∀ n ∈ N, ⁅n,t⁆ * ⁅n,t⁆ = 1 → ⁅n,t⁆ = 1)
    {n : H} (h : n ∈ N) : Odd (orderOf ⁅n,t⁆) := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  obtain ⟨m, hm, he⟩ := power hn ht h k
  have hz := htr m hm (by rw [he, ← pow_add, ← hk, pow_orderOf_eq_one])
  rw [he, ← orderOf_dvd_iff_pow_eq_one] at hz
  have hp := orderOf_pos ⁅n,t⁆
  have hk' : 0 < k := by omega
  exact (Nat.not_dvd_of_pos_of_lt hk' (by omega)) hz

theorem factor {n : H} (h : n ∈ N) (ho : Odd (orderOf ⁅n,t⁆)) :
    ∃ k : ℕ, ∃ c ∈ N, Commute t c ∧ ⁅n,t⁆ ^ k * c = n := by
  obtain ⟨i, hi⟩ := ho.exists_bit1
  let k := i+1
  have hstep : ⁅⁅n,t⁆ ^ k,t⁆ = ⁅n,t⁆ := by
    rw [self_commutator_pow ht, show k+k = orderOf ⁅n,t⁆ + 1 by unfold k; omega,
      pow_succ, pow_orderOf_eq_one, one_mul]
  refine ⟨k, (⁅n,t⁆ ^ k)⁻¹ * n, N.mul_mem (N.inv_mem (N.pow_mem (mem hn h t) k)) h,
    ?_, mul_inv_cancel_left _ _⟩
  rw [commutatorElement_def, commutatorElement_def] at hstep
  exact (show Commute ((⁅n,t⁆ ^ k)⁻¹ * n) t by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc n, ← mul_assoc (n * t),
      ← mul_right_cancel hstep]
    group).symm

omit ht hn

variable {G : Type*} [Group G]

/-- Polarization at a commuting pair equates mixed commutators. -/
theorem pair_exchange {v u V W : G} (hvu : Commute v u) (hVW : Commute V W)
    (hv : Commute v V) (hu : Commute u W) (h : Commute (v*u) (V*W)) :
    ⁅v,W⁆ = ⁅V,u⁆ := by
  have hcore : v * W * (u * V) = W * v * (V * u) := by
    calc
      _ = v * u * (V * W) := by
        rw [mul_assoc v W, ((hu.symm).mul_right hVW.symm).eq, mul_assoc, mul_assoc]
      _ = V * W * (v * u) := h.eq
      _ = _ := by
        rw [hVW.eq, mul_assoc W, hv.symm.left_comm, mul_assoc]
  have hc := (hu.symm.mul_right hVW.symm).mul_left (hvu.mul_right hv)
  have hc' := (hVW.symm.mul_right hu.symm).mul_left (hv.mul_right hvu)
  have hz : ⁅v,W⁆ = ⁅V,u⁆ := by
    apply mul_right_cancel (b := u * V)
    rw [commutatorElement_def, commutatorElement_def]
    calc
      _ = v * W * ((W * v)⁻¹ * (u * V)) := by simp only [mul_inv_rev, mul_assoc]
      _ = v * W * (u * V) * (W * v)⁻¹ := by
        rw [hc.inv_left.eq]; simp only [mul_assoc]
      _ = _ := by rw [hcore, hc'.eq]; group
  exact hz

/-- Polarization at a commuting pair. Two products with a common conjugator
yield a mixed commutator commuting with both of its arguments. -/
theorem pair {v u V W : G} (hvu : Commute v u) (hVW : Commute V W)
    (hv : Commute v V) (hu : Commute u W) (h : Commute (v*u) (V*W)) :
    Commute v ⁅v,W⁆ ∧ Commute W ⁅v,W⁆ := by
  rw [pair_exchange hvu hVW hv hu h, commutatorElement_def]
  exact ⟨((hv.mul_right hvu).mul_right hv.inv_right).mul_right hvu.inv_right,
    ((hVW.symm.mul_right hu.symm).mul_right hVW.symm.inv_right).mul_right hu.symm.inv_right⟩

/-- If a symmetry inverts both arguments of a central commutator, then
it fixes the commutator itself. -/
theorem fixed_cross {s v w : G} (hs : s * v * s⁻¹ = v⁻¹) (hs' : s * w * s⁻¹ = w⁻¹)
    (hv : Commute v ⁅v,w⁆) (hw : Commute w ⁅v,w⁆) : Commute s ⁅v,w⁆ := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [conjugate_commutatorElement, hs, hs']
  calc
    _ = (v * w)⁻¹ * ⁅v,w⁆ * ((v * w)⁻¹)⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = _ := (hv.mul_left hw).inv_left.mul_inv_cancel

variable (f : H →* G) (p : G) (M : Subgroup H)
    (hm : M.Normal)
    (hNM : ∀ n ∈ N, ∀ m ∈ M, Commute n m)
    (hp : ∀ c : H, Commute t c → Commute (f c) p)
    (hpair : ∀ k : H, Commute (f ⁅k,t⁆) (p * f ⁅k,t⁆ * p⁻¹))

include hm hNM ht hn hp hpair

/-- A centralizer test for a pair of commuting normal subgroups. -/
theorem centralizes_mixed {n : H} (h : n ∈ N) (ho : Odd (orderOf ⁅n,t⁆))
    {m : H} (h' : m ∈ M) :
    Commute (f t) ⁅f n, p * f ⁅m,t⁆ * p⁻¹⁆ := by
  let u := ⁅m,t⁆
  let v := ⁅n,t⁆
  let w := p * f u * p⁻¹
  have hu : u ∈ M := mem hm h' t
  have hv : v ∈ N := mem hn h t
  have hprod : ⁅n*m,t⁆ = v * u := by
    rw [commutatorElement_mul_left_eq_conj_mul, (hNM n h _ hu).mul_inv_cancel]
    exact (hNM v hv _ hu).symm.eq
  have hdiag := hpair (n*m)
  rw [hprod, map_mul, ← conj_mul] at hdiag
  have hvu := (hNM v hv u hu).map f
  have hz := pair hvu ((Commute.conj_iff p).mpr hvu) (hpair n) (hpair m) hdiag
  have ht' := hp t (Commute.refl t)
  have hinv (x : H) : f t * f ⁅x,t⁆ * (f t)⁻¹ = (f ⁅x,t⁆)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, inverted ht, map_inv]
  have hw : f t * w * (f t)⁻¹ = w⁻¹ := by
    unfold w u
    rw [conj_inv, ← hinv m, ← mul_assoc, ← mul_assoc, ht'.eq]
    simp only [mul_assoc]
    rw [ht'.inv_inv.symm.eq]
  have hc := fixed_cross (hinv n) hw hz.1 hz.2
  obtain ⟨k, c, hm', he, hfac⟩ := factor hn ht h ho
  have hcw : Commute (f c) w := by
    have hp' := hp c he
    exact (hp'.mul_right ((hNM c hm' _ hu).map f)).mul_right hp'.inv_right
  change Commute (f t) ⁅f n, w⁆
  have hn' : f n = f v ^ k * f c := by rw [← map_pow, ← map_mul, hfac]
  rw [hn', commutatorElement_mul_left_eq_conj_mul, hcw.commutator_eq, mul_one,
    mul_inv_cancel, one_mul, ← hz.1.commutatorElement_pow_left]
  exact hc.pow_right k

end Palomar.Difference
