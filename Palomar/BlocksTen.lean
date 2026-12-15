module

public import Palomar.BlocksOrbit
import Mathlib.Tactic.LinearCombination

/-!
# Bisections of sets of size twice an odd number

The overlap identity rules out even a family of bisections whose two
sides can be interchanged simultaneously by a translation. This applies
both to the ten-point action of the alternating group on six letters
and to certain projective lines.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Palomar.Loop.OrbitData

variable {Q K A : Type*} [Group K] [Fintype K] [Fintype A]
  [MulAction K A] [IsMultiplyPretransitive K A 2] [MulAction (MulAut K) A]
  {L : Loop Q} {j : MulAut K} {d : Q → MulAut K} {P : MulAut K → Prop}

omit [MulAction (MulAut K) A] [Fintype K] in
private theorem partial_overlap (K : Type*) [Group K] [MulAction K A]
    [IsMultiplyPretransitive K A 2] {m : ℕ} (hm : 1 < m) (hn : Fintype.card A = 2 * m)
    {s : Set A} (hs : s.ncard = m) :
    ∃ u : K, 0 < (s ∩ u • s).ncard ∧ (s ∩ u • s).ncard < m := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff s.toFinite).mp (by omega)
  obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr (show s ≠ Set.univ by
    intro he; rw [he, Set.ncard_univ, Nat.card_eq_fintype_card, hn] at hs; omega)
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  obtain ⟨u, hua, hub⟩ :=
    is_two_pretransitive_iff.mp (inferInstance : IsMultiplyPretransitive K A 2) hab hac
  refine ⟨u, (Set.ncard_pos (s ∩ u • s).toFinite).mpr ⟨a, ha, ?_⟩, ?_⟩
  · exact hua ▸ (Set.smul_mem_smul_set (a := u) ha)
  · have hlt : s ∩ u • s ⊂ u • s :=
      ⟨Set.inter_subset_right, fun h => hc (h (show c ∈ u • s from
        hub ▸ (Set.smul_mem_smul_set (a := u) hb))).1⟩
    simpa [Set.ncard_smul_set, hs] using Set.ncard_lt_ncard hlt

omit [MulAction (MulAut K) A] in
private theorem no_partial_uniform {m : ℕ} (hm : Odd m) (hn : Fintype.card A = 2 * m)
    {s : Set A} (hs : s.ncard = m)
    (p : Perm A) {t : ℕ} (ht : ∀ k : K, ((k • s) ∩ p • (k • s)).ncard = t)
    (ht₀ : 0 < t) (htm : t < m) : False := by
  have h := Design.overlap_equation K s (by omega) p ht
  rw [hn, hs] at h
  push_cast at h
  have hd : m ∣ 2 * t := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨4 * (t : ℤ) - 2 * m + 2 - ({i | p i = i} : Set A).ncard, ?_⟩
    apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega)
    push_cast
    linear_combination -h
  exact htm.not_ge (Nat.le_of_dvd ht₀ ((Nat.coprime_two_right.mpr hm).dvd_of_dvd_mul_left hd))

/-- For two equal odd parts, uniform displacement is impossible even
if every block is taken to the complement of its prescribed translate. -/
theorem no_odd_bisection (h : L.OrbitData j d P) (hc : Compatible K A)
    {m : ℕ} (hm : Odd m) (hm' : 1 < m) (hn : Fintype.card A = 2 * m)
    (s : Set A) (hsize : s.ncard = m)
    (hs : ∀ k : K, Commute (MulAut.conj k) j → k • s = s)
    (hp : ∀ a : MulAut K, Commute a j → a • s = s ∨ a • s = sᶜ) : False := by
  obtain ⟨B, hB, hfull, hact⟩ := h.transported_partition hc s hs hp
  obtain ⟨u, ht₀, htm⟩ := partial_overlap K hm' hn hsize
  let t := (s ∩ u • s).ncard
  let r (x y : Q) := (B x ∩ B y).ncard = t
  have hr : L.Invariant r := by
    intro g hg x y hxy
    obtain ⟨p, hpos | hneg⟩ := hact g hg
    · unfold r
      rw [hpos, hpos, ← Set.smul_set_inter, Set.ncard_smul_set]
      exact hxy
    · unfold r
      rw [hneg, hneg, ← Set.compl_union, ← Set.smul_set_union,
        ← Set.smul_set_compl, Set.ncard_smul_set]
      have h₁ := Set.ncard_inter_add_ncard_union (B x) (B y)
      have h₂ := Set.ncard_add_ncard_compl (B x ∪ B y)
      rw [Nat.card_eq_fintype_card, hn] at h₂
      rw [hB, hB, hsize] at h₁
      unfold r at hxy
      omega
  obtain ⟨a, ha⟩ := hfull 1
  obtain ⟨b, hb⟩ := hfull u
  obtain ⟨g, hg, hg'⟩ := L.displacement r hr (a := a) (b := b) (by simp [r, t, ha, hb])
  obtain ⟨p, hpos | hneg⟩ := hact g hg
  · refine no_partial_uniform (K := K) hm hn hsize p ?_ ht₀ htm
    intro k
    obtain ⟨x, hx⟩ := hfull k
    rw [← hx, ← hpos]
    exact hg' x
  · refine no_partial_uniform (K := K) hm hn hsize p (t := m - t) ?_ (by omega) (by omega)
    intro k
    obtain ⟨x, hx⟩ := hfull k
    have he := hg' x
    unfold r at he
    rw [hneg, hx, ← Set.sdiff_eq] at he
    have hcard := Set.ncard_inter_add_ncard_sdiff_eq_ncard (k • s) (p • (k • s))
    rw [Set.ncard_smul_set k, hsize] at hcard
    omega

theorem no_bisection (h : L.OrbitData j d P) (hc : Compatible K A)
    (hn : Fintype.card A = 10) (s : Set A) (hsize : s.ncard = 5)
    (hs : ∀ k : K, Commute (MulAut.conj k) j → k • s = s)
    (hp : ∀ a : MulAut K, Commute a j → a • s = s ∨ a • s = sᶜ) : False :=
  h.no_odd_bisection hc (by decide) (by decide) hn s hsize hs hp

end Palomar.Loop.OrbitData
