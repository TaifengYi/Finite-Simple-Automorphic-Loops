module

public import Palomar.BlocksLine
public import Palomar.BlocksIntrinsic
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Ring

/-!
# The intrinsic action on the finite projective line

The elements of order equal to the characteristic are exactly the
nontrivial translations after moving their unique fixed point to infinity.
This extends the action to every automorphism of the abstract simple group.
-/

@[expose] public section

open Matrix MulAction Subgroup
open scoped MatrixGroups Pointwise

namespace Palomar.Projective

open Loop.OrbitData

variable {F : Type*} [Field F]

local notation "K" => PSL(2, F)
local notation "A" => Line F

theorem translation (b : F) :
    ∃ g : K, g • infinity = (infinity : A) ∧ ∀ x : F, g • pt x = pt (x + b) := by
  simpa using affine 1 b one_ne_zero

theorem scaling (u : F) (hu : u ≠ 0) :
    ∃ g : K, g • infinity = (infinity : A) ∧ ∀ x : F, g • pt x = pt (u ^ 2 * x) := by
  simpa using affine u 0 hu

theorem stabilizer_scaling {g : K} (hg : g • infinity = (infinity : A))
    (hg' : g • pt (0 : F) = pt 0) :
    ∃ u : F, u ≠ 0 ∧ ∀ x : F, g • pt x = pt (u ^ 2 * x) := by
  obtain ⟨u, b, hu, hb⟩ := stabilizer_affine hg
  have h : b = 0 := pt_injective (by simpa using (hb 0).symm.trans hg')
  exact ⟨u, hu, by simpa [h] using hb⟩

theorem nonabelian (F : Type*) [Field F] : ¬ IsMulCommutative PSL(2,F) := by
  intro h
  obtain ⟨g, hg, hg'⟩ := translation (1 : F)
  obtain ⟨k, hk⟩ := exists_smul_eq PSL(2,F) infinity (pt (0 : F))
  have he : g • pt (0 : F) = pt 0 := by
    rw [← hk, ← mul_smul, mul_comm' g k, mul_smul, hg]
  rw [hg', zero_add] at he
  exact one_ne_zero (pt_injective he)

theorem scale_exists [Fintype F] (h : 4 ≤ Fintype.card F) :
    ∃ u : F, u ≠ 0 ∧ u ^ 2 ≠ 1 := by
  let s : Set F := {0, 1, -1}
  have hle : s.ncard ≤ 3 := by
    exact le_trans (Set.ncard_insert_le _ _) (by
      have hh := Set.ncard_insert_le (1 : F) ({-1} : Set F)
      rw [Set.ncard_singleton] at hh
      omega)
  obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr (show s ≠ Set.univ by
    intro he
    rw [he, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega)
  simp only [Set.mem_compl_iff, s, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hu
  exact ⟨u, hu.1, fun he => (not_or.mpr hu.2) (sq_eq_one_iff.mp he)⟩

theorem pair_moves [Fintype F] (h : 4 ≤ Fintype.card F) (a b c : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k : K, k • a = a ∧ k • b = b ∧ k • c ≠ c := by
  obtain ⟨k, hk, hk'⟩ := is_two_pretransitive_iff.mp (two_transitive (F := F)) hab
    (pt_ne (0 : F)).symm
  obtain ⟨x, hx⟩ := exists_pt (show k • c ≠ infinity from
    fun he => hac ((MulAction.injective k) (hk.trans he.symm)))
  have hx' : x ≠ 0 := fun he => hbc ((MulAction.injective k)
    (hk'.trans ((congrArg pt he).symm.trans hx.symm)))
  obtain ⟨u, hu, hu'⟩ := scale_exists h
  obtain ⟨g, hg, hg'⟩ := scaling u hu
  refine ⟨k⁻¹ * g * k, ?_, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hk, hg, inv_smul_eq_iff, hk]
  · rw [mul_smul, mul_smul, hk', hg', mul_zero, inv_smul_eq_iff, hk']
  · rw [ne_eq, mul_smul, mul_smul, inv_smul_eq_iff, hx, hg']
    intro he
    exact hu' (mul_right_cancel₀ hx' ((pt_injective he).trans (one_mul x).symm))

variable [Fintype F]

theorem translation_order {g : K} {b : F} (hb : b ≠ 0) (hg : g • infinity = (infinity : A))
    (hg' : ∀ x : F, g • pt x = pt (x + b)) : orderOf g = ringChar F := by
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F _⟩
  apply orderOf_eq_prime
  · apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
    intro i
    rw [one_smul]
    rcases cases_line i with rfl | ⟨x, rfl⟩
    · suffices ∀ n : ℕ, g ^ n • infinity = (infinity : A) from this _
      intro n
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ, mul_smul, hg, ih]
    · have hpow (n : ℕ) : g ^ n • pt x = pt (x + n * b) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_smul, ih, hg', Nat.cast_succ, add_mul, one_mul, add_assoc]
      rw [hpow, CharP.cast_eq_zero, zero_mul, add_zero]
  · intro he
    have h := hg' 0
    rw [he, one_smul, zero_add] at h
    exact hb (pt_injective h.symm)

theorem order_translation {g : K} (ho : orderOf g = ringChar F)
    (hg : g • infinity = (infinity : A)) :
    ∃ b : F, b ≠ 0 ∧ ∀ x : F, g • pt x = pt (x + b) := by
  have hp : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F _⟩
  obtain ⟨u, b, hu, hb⟩ := stabilizer_affine hg
  let c := u^2
  have hpow (n : ℕ) : ∃ t : F, ∀ x : F, g ^ n • pt x = pt (c ^ n * x + t) := by
    induction n with
    | zero => exact ⟨0, fun x => by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨c * t + b, fun x => ?_⟩
      rw [pow_succ', mul_smul, ht, hb, pow_succ', mul_assoc]
      unfold c
      congr 1
      ring
  obtain ⟨t, ht⟩ := hpow (ringChar F)
  have hpow' : g ^ ringChar F = 1 := by rw [← ho, pow_orderOf_eq_one]
  have ht' : t = 0 := pt_injective (by simpa [hpow'] using (ht 0).symm)
  have hc : c = 1 := by
    apply frobenius_inj F (ringChar F)
    rw [map_one, frobenius_def]
    exact pt_injective (by simpa [hpow', ht'] using (ht 1).symm)
  have hb' : ∀ x : F, g • pt x = pt (x + b) := by simpa [← show c = u^2 from rfl, hc] using hb
  refine ⟨b, ?_, hb'⟩
  intro he
  have hone : g = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
    intro x
    rw [one_smul]
    rcases cases_line x with rfl | ⟨x, rfl⟩
    · exact hg
    · rw [hb', he, add_zero]
  exact hp.out.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr hone))

private theorem fixed_exists {g : K} (hg : orderOf g = ringChar F) :
    ∃ i : A, g • i = i := by
  have hp : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F _⟩
  have h : IsPGroup (ringChar F) (zpowers g) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  have hnd : ¬ ringChar F ∣ Nat.card A := by
    rw [line_card, hn, ← Nat.dvd_add_iff_right (dvd_pow_self _ n.ne_zero)]
    exact hp.out.not_dvd_one
  obtain ⟨i, hi⟩ := h.nonempty_fixed_point_of_prime_not_dvd_card A hnd
  exact ⟨i, mem_fixedPoints.mp hi (⟨g, mem_zpowers g⟩ : zpowers g)⟩

theorem intrinsic (F : Type*) [Field F] [Fintype F] :
    IntrinsicAction PSL(2,F) (Line F) (ringChar F) where
  realizes i := by
    obtain ⟨g, hg, hg'⟩ := translation (1 : F)
    obtain ⟨k, hk⟩ := exists_smul_eq PSL(2,F) infinity i
    refine ⟨MulAut.conj k g, (MulEquiv.orderOf_eq _ _).trans
      (translation_order one_ne_zero hg hg'), ?_⟩
    rw [MulAut.conj_apply, mul_smul, ← hk, inv_smul_smul, mul_smul, hg]
  unique g hg := by
    obtain ⟨i, hi⟩ := fixed_exists hg
    obtain ⟨k, hk⟩ := exists_smul_eq PSL(2,F) i infinity
    have h : MulAut.conj k g • infinity = (infinity : Line F) := by
      rw [MulAut.conj_apply, mul_smul, ← hk, inv_smul_smul, mul_smul, hi]
    obtain ⟨b, hb, hb'⟩ := order_translation ((MulEquiv.orderOf_eq _ _).trans hg) h
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := exists_pt (show k • j ≠ infinity from
      fun he => hne ((MulAction.injective k) (he.trans hk.symm)))
    have ht : MulAut.conj k g • pt x = pt x := by
      rw [MulAut.conj_apply, mul_smul, ← hx, inv_smul_smul, mul_smul, hj]
    rw [hb'] at ht
    exact hb (add_left_cancel ((pt_injective ht).trans (add_zero x).symm))
  commute i g l hg hl hgi hli := by
    obtain ⟨k, hk⟩ := exists_smul_eq PSL(2,F) i infinity
    have h (t : PSL(2,F)) (ht : t • i = i) :
        MulAut.conj k t • infinity = (infinity : Line F) := by
      rw [MulAut.conj_apply, mul_smul, ← hk, inv_smul_smul, mul_smul, ht]
    obtain ⟨b, _, hb⟩ := order_translation ((MulEquiv.orderOf_eq _ _).trans hg) (h g hgi)
    obtain ⟨c, _, hc⟩ := order_translation ((MulEquiv.orderOf_eq _ _).trans hl) (h l hli)
    apply Commute.of_map (MulAut.conj k).injective
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Line F)
    intro a
    rw [mul_smul, mul_smul]
    rcases cases_line a with rfl | ⟨x, rfl⟩
    · rw [h l hli, h g hgi, h l hli]
    · rw [hc, hb, hb, hc, add_right_comm]

end Palomar.Projective
