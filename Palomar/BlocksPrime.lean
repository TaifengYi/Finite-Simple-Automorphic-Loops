module

public import Palomar.BlocksTenOrbit

/-!
# Actions with degree one more than a prime power

Divisibility forces every nonidentity label to fix at most one
auxiliary letter. A unique fixed letter identifies the label by loop
simplicity. In particular the stabilizer of that letter would
centralize the label, which can be tested on a second letter.
-/

@[expose] public section

open Equiv MulAction Subgroup
open scoped Pointwise

namespace Palomar.Loop.OrbitData

variable {Q K A : Type*} [Group K] {L : Loop Q} {j : MulAut K} {d : Q → MulAut K}
  {P : MulAut K → Prop} [MulAction K A] [MulAction (MulAut K) A]

theorem Compatible.faithful [FaithfulSMul K A] (hc : Compatible K A) :
    FaithfulSMul (MulAut K) A := by
  constructor
  intro a b he
  ext k
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro i
  obtain ⟨x, rfl⟩ := (toPerm a : Perm A).surjective i
  change a k • (a • x) = b k • (a • x)
  rw [← hc.transport_point, he, he, hc.transport_point]

private theorem prime_divisibility {q m : ℕ} (hq : IsPrimePow q) (hm : m < q)
    (hd : q ∣ m * (m - 1)) : m ≤ 1 := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  by_contra! h
  by_cases hpm : p ∣ m
  · have hpm' : ¬ p ∣ m - 1 := by
      intro h'
      have hd' := Nat.dvd_sub hpm h'
      rw [show m - (m - 1) = 1 by omega] at hd'
      exact hp.not_dvd_one hd'
    exact hm.not_ge (Nat.le_of_dvd (by omega)
      ((hp.coprime_pow_of_not_dvd hpm').symm.dvd_of_dvd_mul_right hd))
  · have hd' := (hp.coprime_pow_of_not_dvd hpm).symm.dvd_of_dvd_mul_left hd
    exact (show m - 1 < p ^ k by omega).not_ge (Nat.le_of_dvd (by omega) hd')

variable [Fintype K] [Fintype A] [IsMultiplyPretransitive K A 2] [FaithfulSMul K A]

theorem fixed_le_one (h : L.OrbitData j d P) (hc : Compatible K A)
    (hq : IsPrimePow (Fintype.card A - 1)) (hj : j ≠ 1) : (fixedBy A j).ncard ≤ 1 := by
  have := hc.faithful
  obtain ⟨i, hi⟩ : ∃ i : A, j • i ≠ i := by
    by_contra! h'
    exact hj (FaithfulSMul.eq_of_smul_eq_smul (α := A) (fun i =>
      (h' i).trans (one_smul _ _).symm))
  have hlow : 1 < (fixedBy A j)ᶜ.ncard :=
    (Set.one_lt_ncard_iff (fixedBy A j)ᶜ.toFinite).mpr
      ⟨j • i, i, fun he => hi ((MulAction.injective j) he), hi, hi⟩
  have hs := Set.ncard_add_ncard_compl (fixedBy A j)
  rw [Nat.card_eq_fintype_card] at hs
  by_cases hp : 0 < (fixedBy A j).ncard
  · exact prime_divisibility hq (by omega) (h.fixed_divisibility hc hp (by omega))
  · omega

omit [Fintype K] [Fintype A] [FaithfulSMul K A] in
theorem fixed_injective (h : L.OrbitData j d P) (hc : Compatible K A) (hs : L.Simple)
    (hn : (fixedBy A j).Nonempty) (hp : fixedBy A j ≠ Set.univ) :
    Function.Injective (fun x => fixedBy A (d x)) := by
  let r (x y : Q) := fixedBy A (d x) = fixedBy A (d y)
  have hr : L.Invariant r := by
    intro g hg x y hxy
    obtain ⟨a, ha⟩ := h.has_lift hg
    unfold r
    rw [ha x, ha y, ← smul_fixedBy, ← smul_fixedBy, show fixedBy A (d x) = _ from hxy]
  rcases hs r ⟨fun _ => rfl, fun he => Eq.symm he, fun he hf => Eq.trans he hf⟩ hr with hd | ha
  · exact hd
  have : IsPretransitive K A := isPretransitive_of_is_two_pretransitive
  obtain ⟨i, hi⟩ := hn
  apply False.elim
  apply hp
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨k, rfl⟩ := exists_smul_eq K i a
  obtain ⟨x, hx⟩ := h.class_point k
  have he : fixedBy A (d L.e) = fixedBy A (d x) := ha _ _
  rw [h.base, hx, ← smul_fixedBy, hc.set] at he
  rw [he]
  exact Set.smul_mem_smul_set hi

/-- A two-point stabilizer moving each prescribed third point excludes
the singleton fixed-set exception. -/
theorem no_fixed [IsSimpleGroup K] (h : L.OrbitData j d P) (hc : Compatible K A)
    (hq : IsPrimePow (Fintype.card A - 1)) (hn : ¬ IsMulCommutative K) (hj : j ≠ 1)
    (hpair : ∀ a b c : A, a ≠ b → a ≠ c → b ≠ c →
      ∃ k : K, k • a = a ∧ k • b = b ∧ k • c ≠ c) : ∀ a : A, j • a ≠ a := by
  intro a ha
  have hpos : 0 < (fixedBy A j).ncard :=
    (Set.ncard_pos (fixedBy A j).toFinite).mpr ⟨a, ha⟩
  have hsingle : fixedBy A j = {a} := by
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp (le_antisymm (h.fixed_le_one hc hq hj) hpos)
    have hai : a ∈ fixedBy A j := ha
    rw [hi] at hai
    exact hi.trans (congrArg singleton (Set.mem_singleton_iff.mp hai).symm)
  have := hc.faithful
  obtain ⟨b, hb⟩ : ∃ b : A, j • b ≠ b := by
    by_contra! h'
    exact hj (FaithfulSMul.eq_of_smul_eq_smul (α := A) (fun i =>
      (h' i).trans (one_smul _ _).symm))
  have hi := h.fixed_injective hc (h.simple_nonassociative hn hj).1 ⟨a, ha⟩
    (fun he => hb (mem_fixedBy.mp (he.symm ▸ Set.mem_univ b)))
  have hab : a ≠ b := fun he => hb (he ▸ ha)
  obtain ⟨k, hka, hkb, hkj⟩ := hpair a b (j • b) hab
    (fun he => hab ((MulAction.injective j) (ha.trans he))) hb.symm
  obtain ⟨x, hx⟩ := h.class_point k
  have he : x = L.e := hi (by
    simp only [hx, h.base, ← smul_fixedBy, hc.set, hsingle, Set.smul_set_singleton, hka])
  rw [he, h.base] at hx
  have hcomm : Commute (MulAut.conj k) j := mul_inv_eq_iff_eq_mul.mp hx.symm
  apply hkj
  rw [← hc k, ← mul_smul, hcomm.eq, mul_smul, hc, hkb]

omit [FaithfulSMul K A] in
/-- Two complementary centralizer orbits exchanged by the label give
the forbidden bisection whenever the common size is odd and exceeds one. -/
theorem no_complementary_orbits [IsSimpleGroup K] (h : L.OrbitData j d P)
    (hc : Compatible K A) (hn : ¬ IsMulCommutative K) {m : ℕ}
    (hm : Odd m) (hm' : 1 < m) (hn' : Fintype.card A = 2 * m)
    (i : A) (ho : orbit (innerCentralizer j) (j • i) = (orbit (innerCentralizer j) i)ᶜ) :
    False := by
  let C := innerCentralizer j
  let s := orbit C i
  have hs : j • s = sᶜ := (centralizer_orbit hc (Commute.refl j) i).trans ho
  have hsize : s.ncard = m := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hn', ← hs, Set.ncard_smul_set] at hsum
    omega
  apply h.no_odd_bisection hc hm hm' hn' s hsize
  · intro k hk
    have hmem : k ∈ C := inner_injective hn ((conjugate_inner j k).symm.trans
      (mul_inv_eq_iff_eq_mul.mpr hk.eq.symm))
    exact smul_orbit (⟨k, hmem⟩ : C) i
  · intro a ha
    rw [show a • s = orbit C (a • i) from centralizer_orbit hc ha i]
    by_cases hi : a • i ∈ s
    · exact Or.inl (orbit_eq_iff.mpr hi)
    · right
      rw [show sᶜ = orbit C (j • i) from ho.symm]
      exact orbit_eq_iff.mpr (show a • i ∈ orbit C (j • i) by rw [ho]; exact hi)

end Palomar.Loop.OrbitData
