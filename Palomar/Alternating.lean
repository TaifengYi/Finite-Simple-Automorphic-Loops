module

public import Palomar.BlocksCount
import Mathlib.Tactic.FinCases

/-!
# The alternating-group case of §3.1

This file proves the obstruction directly for involutions on letters.
A matching is encoded by its involution, so that agreement on a moved
letter is equivalent to having an edge in common. For one transposition
we instead use disjointness of supports. No parity hypothesis is needed.
-/

@[expose] public section

open Equiv Equiv.Perm Finset MulAction

namespace Palomar.Matching

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The symmetric and alternating conjugacy classes agree for a nonidentity
involution. A transposition along one of its edges lies in the centralizer. -/
theorem even_conjugator {J : Perm A} (hJ : Function.Involutive J)
    (hJ' : J ≠ 1) (p : Perm A) :
    ∃ t : alternatingGroup A, (t : Perm A) * J * (t : Perm A)⁻¹ = p * J * p⁻¹ := by
  obtain ⟨i, hi⟩ : ∃ i, J i ≠ i := by
    by_contra! h
    exact hJ' (Perm.ext h)
  rcases Int.units_eq_one_or (sign p) with hp | hp
  · exact ⟨⟨p, mem_alternatingGroup.mpr hp⟩, rfl⟩
  let s := swap i (J i)
  have hs : J * s = s * J := by
    unfold s
    rw [mul_swap_eq_swap_mul, hJ, swap_comm (J i) i]
  have hps : p * s ∈ alternatingGroup A := by
    rw [mem_alternatingGroup, map_mul, hp, sign_swap hi.symm]
    simp
  refine ⟨⟨p * s, hps⟩, ?_⟩
  change p * s * J * (p * s)⁻¹ = _
  rw [mul_inv_rev, mul_assoc p s J, ← hs, ← mul_assoc p J s, ← mul_assoc,
    mul_inv_cancel_right]

omit [Fintype A] in
private theorem switch_avoids {J q : Perm A} (hJ : Function.Involutive J)
    (hq : Function.Involutive q) {i k x : A} (hi : J i ≠ i)
    (hqi : q i = J i) (hk : k ≠ i) (hk' : k ≠ J i)
    (he : (swap i k * q * (swap i k)⁻¹) x = J x) :
    x ≠ i ∧ q x = J x := by
  have hqi' : q (J i) = i := by rw [← hqi, hq]
  have hJi := hJ i
  have hinjJ : ∀ a b : A, J a = J b → a = b := fun _ _ h => J.injective h
  have hinjq : ∀ a b : A, q a = q b → a = b := fun _ _ h => q.injective h
  simp only [Perm.mul_apply, swap_inv, swap_apply_def] at he
  grind

/-- A new proof of the disjoint-matchings step. Among conjugates choose
one minimizing the number of common endpoints. Switching one endpoint
of a common edge with a third letter removes that edge and adds none. -/
theorem no_common_edge (hn : 3 ≤ Fintype.card A)
    {J : Perm A} (hJ : Function.Involutive J) :
    ∃ p : Perm A, ∀ i, J i ≠ i → (p * J * p⁻¹) i ≠ J i := by
  let E (p : Perm A) := univ.filter fun i => J i ≠ i ∧ (p * J * p⁻¹) i = J i
  obtain ⟨p, _, hp⟩ := univ.exists_min_image (fun p => (E p).card) univ_nonempty
  refine ⟨p, fun i hi he => ?_⟩
  have hsmall : ({i, J i} : Finset A).card < (univ : Finset A).card := by
    rw [card_univ, card_pair hi.symm]
    exact hn
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hsmall
  simp only [mem_insert, mem_singleton, not_or] at hk
  let q := p * J * p⁻¹
  have hq : Function.Involutive q := by
    intro x
    simp [q, hJ _]
  let s := swap i k
  have hred (x : A) (hx : x ∈ E (s * p)) : x ≠ i ∧ x ∈ E p := by
    obtain ⟨_, hx, hx'⟩ := mem_filter.mp hx
    rw [mul_inv_rev, mul_assoc s p J, ← mul_assoc, mul_assoc s] at hx'
    have h := switch_avoids hJ hq hi he hk.1 hk.2 hx'
    exact ⟨h.1, mem_filter.mpr ⟨mem_univ x, hx, h.2⟩⟩
  apply (hp (s * p) (mem_univ _)).not_gt
  apply card_lt_card
  exact ⟨fun _ hx => (hred _ hx).2, fun h => (hred i
    (h (mem_filter.mpr ⟨mem_univ i, hi, he⟩))).1 rfl⟩

omit [Fintype A] [DecidableEq A] in
private theorem transport_four {a b c d i j k l : A}
    (hab : [a, b, c, d].Nodup) (hij : [i, j, k, l].Nodup) :
    ∃ p : Perm A, p a = i ∧ p b = j ∧ p c = k ∧ p d = l := by
  let f (a b c d : A) (n : Fin 4) := if n = 0 then a else if n = 1 then b else if n = 2 then c else d
  have hf (a b c d : A) (h : [a, b, c, d].Nodup) : Function.Injective (f a b c d) := by
    simp at h
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  obtain ⟨p, hp⟩ := Perm.exists_extending_pair _ _ (hf _ _ _ _ hab) (hf _ _ _ _ hij)
  exact ⟨p, hp 0, hp 1, hp 2, hp 3⟩

omit [Fintype A] [DecidableEq A] in
private theorem transport_two {a b i j : A} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Perm A, p a = i ∧ p b = j :=
  is_two_pretransitive_iff.mp (Perm.isMultiplyPretransitive A 2) hab hij


omit [DecidableEq A] in
/-- A permutation of at least five letters either fixes an edge setwise
or sends an edge to a disjoint edge. -/
theorem edge_alternative (hn : 5 ≤ Fintype.card A) (p : Perm A) :
    ∃ i j, i ≠ j ∧ ((p i = i ∧ p j = j) ∨ (p i = j ∧ p j = i) ∨ [i, j, p i, p j].Nodup) := by
  classical
  by_cases h : ∃ i j, i ≠ j ∧ p i = i ∧ p j = j
  · obtain ⟨i, j, hij, hi, hj⟩ := h
    exact ⟨i, j, hij, Or.inl ⟨hi, hj⟩⟩
  have hm : ∃ i, p i ≠ i := by
    by_contra! hfix
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card A by omega)
    exact h ⟨i, j, hij, hfix i, hfix j⟩
  obtain ⟨i, hi⟩ := hm
  let S : Finset A := {i, p i, p⁻¹ i}
  have hS : S.card ≤ 3 := by
    have h₁ := card_insert_le i ({p i, p⁻¹ i} : Finset A)
    have h₂ := card_insert_le (p i) ({p⁻¹ i} : Finset A)
    simp only [card_singleton] at h₂
    exact h₁.trans (Nat.succ_le_succ h₂)
  have hcard : 1 < (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  obtain ⟨j, hj, hj'⟩ : ∃ j, j ∉ S ∧ p j ≠ j := by
    by_cases hu' : p u = u
    · exact ⟨v, (mem_sdiff.mp hv).2, fun hv' => h ⟨u, v, huv, hu', hv'⟩⟩
    exact ⟨u, (mem_sdiff.mp hu).2, hu'⟩
  simp only [S, mem_insert, mem_singleton, not_or] at hj
  have hji : p j ≠ i := fun h => hj.2.2 (by rw [← h]; simp)
  have hne := p.injective.ne hj.1
  exact ⟨i, j, Ne.symm hj.1, Or.inr (Or.inr (by simp; grind))⟩

variable {Q : Type*}

/-- Every possible displacement on the letters has a conjugate matching
sharing an edge with its image, provided the matching has at least two edges. -/
private theorem common_edge (hn : 5 ≤ Fintype.card A) {J : Perm A}
    (hJ : Function.Involutive J) (hs : 2 < J.supportFinset.card)
    {d : Q → Perm A} (hfull : ∀ t : Perm A, ∃ x, d x = t * J * t⁻¹)
    (p : Perm A) :
    ∃ x i, d x i ≠ i ∧ d x (p i) = p (d x i) := by
  obtain ⟨a, ha⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) hs)
  have ha' := mem_supportFinset_iff.mp ha
  obtain ⟨i, j, hij, hor⟩ := edge_alternative hn p
  obtain ⟨t, ht, ht'⟩ := transport_two ha'.symm hij
  obtain ⟨x, hx⟩ := hfull t
  have he : d x i = j := by rw [hx, ← ht, ← ht']; simp
  rcases hor with ⟨hpi, hpj⟩ | ⟨hpi, hpj⟩ | hdisj
  · exact ⟨x, i, he ▸ hij.symm, by rw [hpi, he, hpj]⟩
  · have he' : d x j = i := by rw [hx, ← ht, ← ht']; simp [hJ _]
    exact ⟨x, i, he ▸ hij.symm, by rw [hpi, he, he', hpj]⟩
  · have hlt : ({a, J a} : Finset A).card < J.supportFinset.card := by
      rw [card_pair ha'.symm]
      exact hs
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hb'
    have hb₀ := mem_supportFinset_iff.mp hb
    have hab : [a, J a, b, J b].Nodup := by
      have hb₁ := J.injective.ne hb'.1
      have hb₂ : J b ≠ a := fun h => hb'.2 (by rw [← h, hJ])
      simp
      grind
    obtain ⟨u, hu, hu', hv, hv'⟩ := transport_four hab hdisj
    obtain ⟨y, hy⟩ := hfull u
    have hey : d y i = j := by rw [hy, ← hu, ← hu']; simp
    have hey' : d y (p i) = p j := by rw [hy, ← hv, ← hv']; simp
    exact ⟨y, i, hey ▸ hij.symm, by rw [hey, hey']⟩

end Palomar.Matching

namespace Palomar.Loop

open Matching

variable {Q A : Type*} [Fintype A] [DecidableEq A] (L : Loop Q)

/-- An action by conjugation whose labels contain the entire conjugacy
class of a nonidentity involution cannot be a multiplication-group action. -/
theorem no_symmetric_involution_action (hn : 5 ≤ Fintype.card A)
    (d : Q → Perm A) (hd : L.Conjugates d) {J : Perm A}
    (hJ : Function.Involutive J) (hJ' : J ≠ 1)
    (hfull : ∀ t : Perm A, ∃ x, d x = t * J * t⁻¹) : False := by
  by_cases hs : 2 < J.supportFinset.card
  · let B (x : Q) (e : A × A) := d x e.1 = e.2 ∧ e.2 ≠ e.1
    obtain ⟨a, ha⟩ := hfull 1
    simp at ha
    obtain ⟨p, hp⟩ := no_common_edge (by omega) hJ
    obtain ⟨b, hb⟩ := hfull p
    refine L.no_disjoint_blocks B ?_ (a := a) (b := b) ?_
    · intro g hg
      obtain ⟨t, ht⟩ := hd g hg
      obtain ⟨x, i, hi, hi'⟩ := common_edge hn hJ hs hfull t
      exact ⟨t.prodCongr t, fun x e => by simp [B, ht x],
        x, (i, d x i), ⟨rfl, hi⟩, hi', t.injective.ne hi⟩
    · rintro ⟨i, j⟩ ⟨hij, hji⟩ ⟨hij', _⟩
      change d a i = j at hij
      change d b i = j at hij'
      rw [ha] at hij
      rw [hb] at hij'
      subst j
      exact hp i hji hij'
  · have hsmall : J.supportFinset.card * J.supportFinset.card < Fintype.card A :=
      lt_of_le_of_lt (Nat.mul_le_mul (le_of_not_gt hs) (le_of_not_gt hs)) hn
    have : IsMultiplyPretransitive (Perm A) A 2 := Perm.isMultiplyPretransitive A 2
    refine L.no_small_blocks (G := Perm A) (fun x i => d x i ≠ i) ?_ J.supportFinset
      hsmall (one_lt_card_supportFinset_of_ne_one hJ') ?_
    · intro g hg
      obtain ⟨t, ht⟩ := hd g hg
      exact ⟨t, fun x i => by simp [ht x]⟩
    · intro t
      obtain ⟨x, hx⟩ := hfull t
      exact ⟨x, fun i => by simp [hx, Perm.smul_def]⟩

/-- The alternating conjugation obstruction of §3.1. It also handles the
ordinary letter actions in degrees 5 and 6. -/
theorem no_alternating_involution_action (hn : 5 ≤ Fintype.card A)
    (d : Q → Perm A) (hd : L.Conjugates d) {J : Perm A}
    (hJ : Function.Involutive J) (hJ' : J ≠ 1)
    (hfull : ∀ t : alternatingGroup A, ∃ x, d x = (t : Perm A) * J * (t : Perm A)⁻¹) : False := by
  apply L.no_symmetric_involution_action hn d hd hJ hJ'
  intro p
  obtain ⟨t, ht⟩ := even_conjugator hJ hJ' p
  obtain ⟨x, hx⟩ := hfull t
  exact ⟨x, hx.trans ht⟩

end Palomar.Loop
