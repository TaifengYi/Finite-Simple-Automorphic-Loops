module

public import Palomar.BlocksCount
public import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intersection counts for doubly transitive auxiliary actions

An extension of §§3.2 and 3.4. Let `s` have size `m` in a doubly transitive
set of size `n`. If a permutation `p` of the letters has `f` fixed points
and every translate of `s` meets its `p`-image in exactly `t` letters, then

`n (n - 1) t = n m (m - 1) + f m (n - m)`.

Applying the displacement identity of the loop to a pair of blocks with
intersection below the mean forces `f = 0`. In particular `n - 1` must
divide `m (m - 1)`. This includes the case where no two blocks are disjoint.
-/

@[expose] public section

open Equiv MulAction Finset
open scoped Pointwise

namespace Palomar.Design

variable {A : Type*} [Fintype A]

open scoped Classical in
private noncomputable def χ (s : Set A) (i : A) : ℤ := if i ∈ s then 1 else 0

private theorem sum_chi (s : Set A) : ∑ i : A, χ s i = (s.ncard : ℤ) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [χ, Finset.sum_boole]

omit [Fintype A] in
private theorem chi_mul (s t : Set A) (i : A) : χ s i * χ t i = χ (s ∩ t) i := by
  simp only [χ, Set.mem_inter_iff]
  split_ifs <;> simp_all

private theorem sum_chi_mul (s t : Set A) :
    ∑ i : A, χ s i * χ t i = ((s ∩ t).ncard : ℤ) := by
  simp_rw [chi_mul]
  exact sum_chi _

variable (G : Type*) [Group G] [Fintype G] [MulAction G A]

/-- Number of translates containing both letters, with multiplicity. -/
private noncomputable def weight (s : Set A) (i j : A) : ℤ :=
  ∑ g : G, χ (g • s) i * χ (g • s) j

omit [Fintype A] in
private theorem weight_smul (s : Set A) (i j : A) (g : G) :
    weight G s (g • i) (g • j) = weight G s i j := by
  unfold weight
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  rw [show (Equiv.mulLeft g) h = g * h from rfl, mul_smul]
  have he (a : A) : χ (g • h • s) (g • a) = χ (h • s) a := by
    classical
    unfold χ
    exact if_congr Set.smul_mem_smul_set_iff rfl rfl
  rw [he i, he j]

variable [IsMultiplyPretransitive G A 2]

private theorem weights (s : Set A) (hn : 1 < Fintype.card A) :
    ∃ r b : ℤ, (∀ i, weight G s i i = r) ∧
      (∀ i j, weight G s i j = b + χ {i} j * (r - b)) := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  have : IsPretransitive G A := isPretransitive_of_is_two_pretransitive
  have hd (x : A) : weight G s x x = weight G s i i := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G i x
    exact weight_smul G s _ _ g
  refine ⟨weight G s i i, weight G s i j, hd, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [χ, hd x]
  obtain ⟨g, rfl, rfl⟩ :=
    is_two_pretransitive_iff.mp (inferInstance : IsMultiplyPretransitive G A 2) hij hxy
  rw [weight_smul G s i j g]
  simp [χ, Ne.symm hxy]

omit [IsMultiplyPretransitive G A 2] in
private theorem diag_count (s : Set A) {r : ℤ} (hd : ∀ i, weight G s i i = r) :
    (Fintype.card A : ℤ) * r = (Fintype.card G : ℤ) * s.ncard := by
  calc
    _ = ∑ i : A, weight G s i i := by simp [hd]
    _ = ∑ g : G, ∑ i : A, χ (g • s) i * χ (g • s) i := Finset.sum_comm
    _ = _ := by simp [sum_chi_mul]

omit [IsMultiplyPretransitive G A 2] in
private theorem pair_count (s : Set A) {r b : ℤ} (i : A)
    (hd : ∀ i, weight G s i i = r)
    (hw : ∀ i j, weight G s i j = b + χ {i} j * (r - b)) :
    ((Fintype.card A : ℤ) - 1) * b = ((s.ncard : ℤ) - 1) * r := by
  have h : ∑ j : A, weight G s i j = (s.ncard : ℤ) * r := by
    calc
      _ = ∑ g : G, ∑ j : A, χ (g • s) i * χ (g • s) j := Finset.sum_comm
      _ = (s.ncard : ℤ) * weight G s i i := by
        simp_rw [← Finset.mul_sum, sum_chi, Set.ncard_smul_set, weight, chi_mul, Set.inter_self]
        rw [← Finset.sum_mul, mul_comm]
      _ = _ := by rw [hd]
  simp_rw [hw, Finset.sum_add_distrib, ← Finset.sum_mul, sum_chi, Set.ncard_singleton] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_one, one_mul] at h
  linear_combination h

omit [IsMultiplyPretransitive G A 2] in
private theorem trace_count (s : Set A) {r b : ℤ} (p : Perm A)
    (hw : ∀ i j, weight G s i j = b + χ {i} j * (r - b))
    {t : ℕ} (ht : ∀ g : G, ((g • s) ∩ p • (g • s)).ncard = t) :
    (Fintype.card G : ℤ) * t =
      (Fintype.card A : ℤ) * b + ({i | p i = i} : Set A).ncard * (r - b) := by
  have hm (i : A) (S : Set A) : χ S (p⁻¹ i) = χ (p • S) i := by
    have he : i ∈ p • S ↔ p⁻¹ i ∈ S := Set.mem_smul_set_iff_inv_smul_mem
    classical
    unfold χ
    exact if_congr he.symm rfl rfl
  have he (i : A) : χ ({i} : Set A) (p⁻¹ i) = χ {j | p j = j} i := by
    have h : p⁻¹ i ∈ ({i} : Set A) ↔ p i = i := by
      rw [Set.mem_singleton_iff, Perm.inv_eq_iff_eq, eq_comm]
    classical
    unfold χ
    exact if_congr h rfl rfl
  calc
    _ = ∑ g : G, ∑ i : A, χ (g • s) i * χ (g • s) (p⁻¹ i) := by
      simp_rw [hm, sum_chi_mul, ht]
      simp
    _ = ∑ i : A, weight G s i (p⁻¹ i) := Finset.sum_comm
    _ = _ := by
      simp_rw [hw, he, Finset.sum_add_distrib, ← Finset.sum_mul, sum_chi]
      simp

/-- A permutation having constant overlap on the translates satisfies a
numerical identity determined by its fixed-point count. -/
theorem overlap_equation (s : Set A) (hn : 1 < Fintype.card A)
    (p : Perm A) {t : ℕ} (ht : ∀ g : G, ((g • s) ∩ p • (g • s)).ncard = t) :
    (Fintype.card A : ℤ) * (Fintype.card A - 1) * t =
      (Fintype.card A : ℤ) * s.ncard * (s.ncard - 1) +
        ({i | p i = i} : Set A).ncard * (s.ncard : ℤ) * (Fintype.card A - s.ncard) := by
  obtain ⟨i, _, _⟩ := Fintype.one_lt_card_iff.mp hn
  obtain ⟨r, b, hd, hw⟩ := weights G s hn
  have h₁ := diag_count G s hd
  have h₂ := pair_count G s i hd hw
  have h₃ := trace_count G s p hw ht
  let n : ℤ := Fintype.card A
  let m : ℤ := s.ncard
  let f : ℤ := ({i | p i = i} : Set A).ncard
  have hc : (Fintype.card G : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_left_cancel₀ hc
  linear_combination ((n - 1) * f + (n - f) * (m - 1)) * h₁ +
    n * (n - f) * h₂ + n * (n - 1) * h₃


/-- A nonempty proper block has a translate with overlap strictly below
the average. The identity translate has overlap strictly above it. -/
theorem exists_small_overlap (s : Set A) (hs : 0 < s.ncard) (hs' : s.ncard < Fintype.card A) :
    ∃ g : G, (Fintype.card A : ℤ) * (s ∩ g • s).ncard < (s.ncard : ℤ) * s.ncard := by
  obtain ⟨r, _, hd, _⟩ := weights G s (by omega)
  have hr := diag_count G s hd
  have hcol (i : A) : ∑ g : G, χ (g • s) i = r := by
    simpa only [weight, chi_mul, Set.inter_self] using hd i
  have hsum : ∑ g : G, ((s ∩ g • s).ncard : ℤ) = (s.ncard : ℤ) * r := by
    calc
      _ = ∑ g : G, ∑ i : A, χ s i * χ (g • s) i := by simp_rw [sum_chi_mul]
      _ = ∑ i : A, ∑ g : G, χ s i * χ (g • s) i := Finset.sum_comm
      _ = _ := by simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, sum_chi]
  by_contra! h
  have hlt : ∑ _g : G, (s.ncard : ℤ) * s.ncard <
      ∑ g : G, (Fintype.card A : ℤ) * (s ∩ g • s).ncard := by
    refine Finset.sum_lt_sum (fun i _ => h i) ⟨1, mem_univ _, ?_⟩
    rw [one_smul, Set.inter_self]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hs') (by exact_mod_cast hs)
  rw [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum,
    mul_left_comm (Fintype.card A : ℤ), hr] at hlt
  exact hlt.ne (by ring)

private theorem small_overlap_eq {n m t f : ℤ}
    (h : n * (n - 1) * t = n * m * (m - 1) + f * m * (n - m))
    (hm : 0 < m) (hn : m < n) (hf : 0 ≤ f) (ht : n * t < m * m) :
    (n - 1) * t = m * (m - 1) := by
  have hz : f = 0 := by
    by_contra hne
    have hlow : m * (n - m) ≤ f * m * (n - m) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm.le (by omega)) (by omega)
    have hhigh := mul_lt_mul_of_pos_left ht (show 0 < n - 1 by omega)
    linarith
  rw [hz, zero_mul, zero_mul, add_zero, mul_assoc, mul_assoc] at h
  exact mul_left_cancel₀ (show n ≠ 0 by omega) h

/-- A constant-overlap permutation for a block pair below the mean forces
a divisibility condition on the degree. -/
theorem dvd_of_small_overlap (s : Set A) (hs : 0 < s.ncard) (hs' : s.ncard < Fintype.card A)
    (p : Perm A) {t : ℕ} (ht : ∀ g : G, ((g • s) ∩ p • (g • s)).ncard = t)
    (hsmall : (Fintype.card A : ℤ) * t < (s.ncard : ℤ) * s.ncard) :
    Fintype.card A - 1 ∣ s.ncard * (s.ncard - 1) := by
  have he := overlap_equation G s (by omega) p ht
  have hh := small_overlap_eq he (by exact_mod_cast hs) (by exact_mod_cast hs')
    (by exact Nat.cast_nonneg _) hsmall
  refine ⟨t, ?_⟩
  have hn : 1 ≤ Fintype.card A := by omega
  have hm : 1 ≤ s.ncard := hs
  suffices ((s.ncard * (s.ncard - 1) : ℕ) : ℤ) = (((Fintype.card A - 1) * t : ℕ) : ℤ) by
    exact_mod_cast this
  push_cast [Nat.cast_sub hn, Nat.cast_sub hm]
  exact hh.symm

end Palomar.Design

namespace Palomar.Loop

variable {Q A : Type*} [Fintype A] (L : Loop Q)
  {G : Type*} [Group G] [Fintype G] [MulAction G A] [IsMultiplyPretransitive G A 2]

/-- A doubly transitive auxiliary action with equivariant block labels
satisfies a divisibility condition stronger than the disjointness test. -/
theorem block_divisibility (B : Q → Set A)
    (hB : ∀ g ∈ L.mlt, ∃ p : Perm A, ∀ x, B (g x) = p • B x)
    (s : Set A) (hs : 0 < s.ncard) (hs' : s.ncard < Fintype.card A)
    (hfull : ∀ g : G, ∃ x, B x = g • s) :
    Fintype.card A - 1 ∣ s.ncard * (s.ncard - 1) := by
  obtain ⟨u, hu⟩ := Design.exists_small_overlap G s hs hs'
  obtain ⟨a, ha⟩ := hfull 1
  rw [one_smul] at ha
  obtain ⟨b, hb⟩ := hfull u
  let r (x y : Q) := (B x ∩ B y).ncard = (s ∩ u • s).ncard
  have hr : L.Invariant r := by
    intro g hg x y hxy
    obtain ⟨p, hp⟩ := hB g hg
    unfold r
    rw [hp, hp, ← Set.smul_set_inter, Set.ncard_smul_set]
    exact hxy
  obtain ⟨g, hg, h⟩ := L.displacement r hr (a := a) (b := b) (by simp [r, ha, hb])
  obtain ⟨p, hp⟩ := hB g hg
  apply Design.dvd_of_small_overlap G s hs hs' p _ hu
  intro t
  obtain ⟨x, hx⟩ := hfull t
  rw [← hx, ← hp]
  exact h x

/-- Fixed sets under conjugation give block labels automatically. -/
theorem fixed_set_divisibility (d : Q → Perm A) (hd : L.Conjugates d)
    (s : Set A) (hs : 0 < s.ncard) (hs' : s.ncard < Fintype.card A)
    (hfull : ∀ g : G, ∃ x, {i | d x i = i} = g • s) :
    Fintype.card A - 1 ∣ s.ncard * (s.ncard - 1) := by
  refine L.block_divisibility (fun x => {i | d x i = i}) ?_ s hs hs' hfull
  intro g hg
  obtain ⟨p, hp⟩ := hd g hg
  refine ⟨p, fun x => ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := p.surjective i
  have he : p j ∈ p • {i | d x i = i} ↔ d x j = j := Set.smul_mem_smul_set_iff
  rw [he]
  simp [hp x]

end Palomar.Loop
