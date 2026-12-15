module

public import Palomar.FourthInduction
public import Palomar.OddDirections
public import Palomar.TransferOne
import Mathlib.Tactic.Group

/-!
# Displacement in a full diagonal action

This proves Lemma 3 of the manuscript for every finite nonabelian simple
group. The fourth-power obstruction needed here is derived directly using
Baer–Suzuki and transfer.
-/

@[expose] public section

namespace Palomar.Diagonal

open Subgroup

variable {T : Type*} [Group T] [Finite T]

/-- The square t has no other conjugate in a Sylow subgroup containing
it. Its centralizer is abelian, so the Sylow normalizer centralizes P. -/
theorem FourCoset.fusion {α : MulAut T} {t : T} (h : FourCoset α t)
    (hc : ∀ N : Subgroup T, N.Normal → N ≠ ⊥ → centralizer (N : Set T) = ⊥)
    (htwo : ∀ N : Subgroup T, N.Normal → IsPGroup 2 N → N = ⊥)
    (hne : t ≠ 1) :
    ∃ P : Sylow 2 T, t ∈ P ∧
      (∀ g : T, g * t * g⁻¹ ∈ P → g * t * g⁻¹ = t) ∧
      normalizer (P : Set T) ≤ centralizer (P : Set T) := by
  obtain ⟨hnorm, hne'⟩ := odd_directions_generate htwo t h.sq_one hne (by
    rintro g ⟨n, hn⟩
    apply h.centralize n hn
    rw [← mul_assoc, h.sq_one, one_mul]
    exact h.conjugate g)
  have heq (s : T) (hs : ∃ β : MulAut T, FourCoset β s) (n : ℕ)
      (hn : (t * s) ^ (2 ^ n : ℕ) = 1) : s = t := by
    have hcent : t * s ∈ centralizer (Subgroup.closure
        {u : T | Odd (orderOf u) ∧ t * u * t = u⁻¹} : Set T) := by
      rw [centralizer_closure]
      exact fun u hu => (h.centralize n hn (by
        rw [← mul_assoc, h.sq_one, one_mul]
        exact hs) u hu.1 hu.2).symm
    rw [hc _ hnorm hne', mem_bot] at hcent
    exact mul_left_cancel (hcent.trans h.sq_one.symm)
  -- The coset representative inverts the centralizer of its square.
  have hinv (x : T) (hx : Commute x t) : α x = x⁻¹ := by
    have hxx : α (α x) = x := by rw [h.square, ← hx.eq, mul_inv_cancel_right]
    have hp := h.splitting x
    rw [hxx] at hp
    have hs : (x * α x) * (x * α x) = 1 := by simpa only [mul_assoc] using hp
    have hq := heq (x * α x * t) ⟨_, h.twist x⟩ 1 (by
      have hc : t * (x * α x * t) = MulAut.conj t (x * α x) := by
        rw [MulAut.conj_apply, inv_eq_of_mul_eq_one_right h.sq_one, mul_assoc t]
      rw [pow_one, hc, ← map_pow, sq, hs, map_one])
    exact (inv_eq_of_mul_eq_one_right (mul_right_cancel (hq.trans (one_mul t).symm))).symm
  -- The involution has no other conjugate inside a Sylow 2-subgroup containing it.
  have ht : orderOf t = 2 := orderOf_eq_prime (by rw [sq, h.sq_one]) hne
  have hp := IsPGroup.of_card (((Nat.card_zpowers t).trans ht).trans (pow_one 2).symm)
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  have htP : t ∈ P := hP (mem_zpowers t)
  have hf (g : T) (hg : g * t * g⁻¹ ∈ P) : g * t * g⁻¹ = t := by
    obtain ⟨n, hn⟩ := P.isPGroup ⟨t * (g * t * g⁻¹), P.1.mul_mem htP hg⟩
    exact heq _ (h.conjugate g) n (congrArg Subtype.val hn)
  refine ⟨P, htP, hf, ?_⟩
  have hi (x : T) (hx : x ∈ normalizer (P : Set T)) : α x = x⁻¹ :=
    hinv x (mul_inv_eq_iff_eq_mul.mp (hf x ((hx t).mp htP)))
  intro x hx y hy
  have hy' : y ∈ normalizer (P : Set T) := P.1.le_normalizer hy
  have hh := hi (y * x) ((normalizer (P : Set T)).mul_mem hy' hx)
  rw [map_mul, hi y hy', hi x hx] at hh
  change y * x = x * y
  apply inv_injective
  rw [← hh, mul_inv_rev]

variable [IsSimpleGroup T]

/-- The squares in a putative coset of exponent four cannot include an involution. -/
theorem FourCoset.impossible {α : MulAut T} {t : T} (h : FourCoset α t)
    (hna : ¬ IsMulCommutative T) (hne : t ≠ 1) : False := by
  have hc (N : Subgroup T) (hn : N.Normal) (hne' : N ≠ ⊥) :
      centralizer (N : Set T) = ⊥ := by
    rw [(IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_left hne',
      coe_top, centralizer_univ, center_trivial hna]
  obtain ⟨P, htP, hf, hp⟩ := h.fusion hc (simple_two hna) hne
  apply transfer_one hna t h.sq_one hne P htP _ hf
  exact fun x hx y hy => hp (P.1.le_normalizer hy) x hx

/-- Exponent four is impossible throughout an automorphism coset whose
squares are inner, including the case where the first square is trivial. -/
theorem no_four_coset (hna : ¬ IsMulCommutative T) (α : MulAut T) (t : T) :
    ¬ FourCoset α t := by
  intro h
  obtain ⟨s, hs, β, hβ⟩ := h.some_square hna
  exact hβ.impossible hna hs

theorem displacement_square (hna : ¬ IsMulCommutative T) (a : T) (ψ : MulAut T)
    (hw : ∀ u, (a * ψ u * u)⁻¹ = a * ψ u * u) : False := by
  let α := MulAut.conj a * ψ
  have hh (z : T) : α (ψ z) = z := displacement_twist hna a ψ hw z
  apply no_four_coset hna α a
  constructor
  · intro z
    obtain ⟨y, rfl⟩ := ψ.surjective z
    obtain ⟨x, rfl⟩ := ψ.surjective y
    rw [hh, hh, displacement_twist hna a ψ hw]
  · intro x
    have he : x * α x * a = x * (a * ψ x * x) * x⁻¹ := by
      rw [show α x = a * ψ x * a⁻¹ from rfl]
      group
    rw [he, conj_mul, inv_eq_iff_mul_eq_one.mp (hw x), mul_one, mul_inv_cancel]

/-- Manuscript Lemma 3. Any reversing affine map in the full diagonal action
has at least one displacement of order greater than two. -/
theorem full_diagonal_displacement (hna : ¬ IsMulCommutative T) (a : T) (ψ : MulAut T) :
    ∃ y : T, 2 < orderOf (y⁻¹ * (a * ψ y⁻¹)) := by
  by_contra! h
  apply displacement_square hna a ψ
  intro u
  have hle := h u⁻¹
  rw [inv_inv] at hle
  have hpos := orderOf_pos (u * (a * ψ u))
  have hd : orderOf (u * (a * ψ u)) ∣ 2 := by
    have h' : orderOf (u * (a * ψ u)) = 1 ∨ orderOf (u * (a * ψ u)) = 2 := by omega
    rcases h' with h' | h' <;> simp [h']
  have hs := orderOf_dvd_iff_pow_eq_one.mp hd
  have he : a * ψ u * u = u⁻¹ * (u * (a * ψ u)) * (u⁻¹)⁻¹ := by group
  rw [inv_eq_iff_mul_eq_one, he, conj_mul, ← sq, hs, mul_one, mul_inv_cancel]

end Palomar.Diagonal

