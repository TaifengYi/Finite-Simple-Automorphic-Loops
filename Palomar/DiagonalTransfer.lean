module

public import Palomar.DiagonalDefects
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group

/-!
# An elementary replacement for the fourth-power input in the diagonal case

A putative translation reversing the group law will give an involution with
elementary abelian centralizer. The first part of the manuscript's Lemma 3
forces its only commuting conjugate to be itself. This makes the centralizer
a self-normalizing abelian Sylow 2-subgroup, contradicting Burnside transfer.
-/

@[expose] public section

namespace Palomar.Diagonal

open Subgroup

variable {T : Type*} [Group T] [IsSimpleGroup T]

theorem center_trivial (hna : ¬ IsMulCommutative T) : center T = ⊥ :=
  (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T)).resolve_right
    (fun h => hna (center_eq_top_iff.mp h))

theorem conj_faithful (hna : ¬ IsMulCommutative T) {a b : T}
    (h : ∀ y, a * y * a⁻¹ = b * y * b⁻¹) : a = b := by
  have hc : b⁻¹ * a ∈ center T := by
    rw [mem_center_iff]
    intro y
    calc
      _ = b⁻¹ * (b * y * b⁻¹) * a := by group
      _ = _ := by rw [← h]; group
  rw [center_trivial hna, mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

theorem conjugates_generate {y : T} (hne : y ≠ 1) :
    normalClosure ({y} : Set T) = ⊤ := by
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
  intro h
  exact hne ((normalClosure_eq_bot_iff.mp h) (Set.mem_singleton y))

theorem eq_one_of_commuting_conjugates (hna : ¬ IsMulCommutative T)
    {x y : T} (hy : y ≠ 1) (hc : ∀ t : T, Commute x (t * y * t⁻¹)) : x = 1 := by
  have hx : x ∈ centralizer (normalClosure ({y} : Set T) : Set T) := by
    rw [normalClosure, centralizer_closure]
    intro z hz
    obtain ⟨w, hw, he⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain rfl : w = y := hw
    obtain ⟨t, rfl⟩ := isConj_iff.mp he
    exact (hc t).symm
  rw [conjugates_generate hy, coe_top, centralizer_univ, center_trivial hna, mem_bot] at hx
  exact hx

/-- An involution in a finite nonabelian simple group cannot have both
an elementary abelian centralizer and no other commuting conjugate. -/
theorem commuting_conjugate [Finite T] (hna : ¬ IsMulCommutative T)
    {x : T} (hne : x ≠ 1) (hexp : ∀ y, Commute y x → y⁻¹ = y) :
    ∃ y, Commute (y * x * y⁻¹) x ∧ y * x * y⁻¹ ≠ x := by
  by_contra! h
  let C := centralizer ({x} : Set T)
  have hx : x ∈ C := mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have hN : normalizer (C : Set T) = C := by
    refine le_antisymm ?_ le_normalizer
    intro y hy
    have he := h y (mem_centralizer_singleton_iff.mp ((hy x).mp hx))
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp he)
  have hi : ∀ a : C, a⁻¹ = a :=
    fun a => Subtype.ext (hexp _ (mem_centralizer_singleton_iff.mp a.property))
  have hc : IsMulCommutative C := by
    refine ⟨⟨fun a b => ?_⟩⟩
    calc
      _ = (a * b)⁻¹ := (hi _).symm
      _ = b * a := by rw [mul_inv_rev, hi a, hi b]
  have hp : IsPGroup 2 C := by
    intro a
    exact ⟨1, by rw [pow_one, sq, ← inv_eq_iff_mul_eq_one]; exact hi a⟩
  have hind : ¬ 2 ∣ C.index := by
    obtain ⟨n, hn⟩ := hp.exists_card_eq
    have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient hn
    change (C.subgroupOf (normalizer C)).index ≡ C.index [MOD 2] at hmod
    rw [hN, subgroupOf_self, index_top] at hmod
    intro hdiv
    exact (by decide : ¬ (2 : ℕ) ∣ 1)
      (Nat.modEq_zero_iff_dvd.mp (hmod.trans hdiv.modEq_zero_nat))
  let P := hp.toSylow hind
  have hP : normalizer (P : Set T) ≤ centralizer (P : Set T) := by
    change normalizer (C : Set T) ≤ centralizer (C : Set T)
    rw [hN]
    exact le_centralizer C
  have hcomp : IsComplement' (MonoidHom.transferSylow P hP).ker C :=
    MonoidHom.ker_transferSylow_isComplement' P hP
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MonoidHom.transferSylow P hP).ker with hk | hk
  · rw [hk, isComplement'_bot_left] at hcomp
    have hm : x ∈ center T := centralizer_eq_top_iff_subset.mp hcomp (Set.mem_singleton x)
    rw [center_trivial hna, mem_bot] at hm
    exact hne hm
  · rw [hk, isComplement'_top_left] at hcomp
    rw [hcomp, mem_bot] at hx
    exact hne hx

/-- First half of Lemma 3. If every displacement is an involution or the identity,
the square of the automorphism is forced to be inner. No finiteness is needed. -/
theorem displacement_twist (hna : ¬ IsMulCommutative T) (x : T) (ψ : MulAut T)
    (hw : ∀ u, (x * ψ u * u)⁻¹ = x * ψ u * u) (v : T) :
    x * ψ (ψ v) * x⁻¹ = v := by
  let w : T → T := fun u => x * ψ u * u
  let γ : MulAut T := MulAut.conj x * (ψ * ψ)
  let h : T → T := fun t => t⁻¹ * γ t
  have hw' : ∀ u, (w u)⁻¹ = w u := hw
  have twist (u t : T) : h t * w u = w u * (h t)⁻¹ := by
    have he : h t * w u = t⁻¹ * w (ψ t * u * t⁻¹) * t := by
      change t⁻¹ * (x * ψ (ψ t) * x⁻¹) * (x * ψ u * u) =
        t⁻¹ * (x * ψ (ψ t * u * t⁻¹) * (ψ t * u * t⁻¹)) * t
      rw [map_mul, map_mul, map_inv]
      group
    calc
      _ = (h t * w u)⁻¹ := by
        rw [he, mul_inv_rev, mul_inv_rev, inv_inv, hw', mul_assoc]
      _ = _ := by rw [mul_inv_rev, hw']
  have commute (u t : T) : Commute (w u * w 1) (h t) := by
    have hr : (h t)⁻¹ * w 1 = w 1 * h t := by
      calc
        _ = (h t)⁻¹ * (w 1 * (h t)⁻¹) * h t := by group
        _ = _ := by rw [← twist]; group
    show w u * w 1 * h t = h t * (w u * w 1)
    rw [← mul_assoc (h t), twist, mul_assoc (w u) (w 1), mul_assoc (w u) (h t)⁻¹, hr]
  change γ v = v
  by_contra hv
  have hn : h v ≠ 1 := by
    intro h1
    exact hv (inv_mul_eq_one.mp h1).symm
  have hconst (u : T) : w u * w 1 = 1 := by
    apply eq_one_of_commuting_conjugates hna hn
    intro t
    have he : t * h v * t⁻¹ = h (v * t⁻¹) * (h t⁻¹)⁻¹ := by
      unfold h
      rw [map_mul]
      group
    rw [he]
    exact (commute u _).mul_right (commute u _).inv_right
  have hinv (u : T) : ψ u = u⁻¹ := by
    have he := (mul_eq_one_iff_eq_inv.mp (hconst u)).trans (hw' 1)
    unfold w at he
    rwa [map_one, mul_one, mul_one, mul_assoc, mul_eq_left, mul_eq_one_iff_eq_inv] at he
  apply hna
  refine ⟨⟨fun a b => ?_⟩⟩
  apply inv_injective
  rw [← hinv, map_mul, hinv, hinv, mul_inv_rev]

/-- A reversing translation with the stated centralizer conditions would violate
the previous transfer obstruction. -/
theorem no_reversing_translation [Finite T] (hna : ¬ IsMulCommutative T)
    {x : T} (hne : x ≠ 1) (ψ : MulAut T)
    (hfix : ∀ y, Commute y x → ψ y = y)
    (hexp : ∀ y, Commute y x → y⁻¹ = y)
    (hw : ∀ u, (x * ψ u * u)⁻¹ = x * ψ u * u) : False := by
  obtain ⟨y, hy, hne'⟩ := commuting_conjugate hna hne hexp
  have hh : ψ y * x * (ψ y)⁻¹ = y * x * y⁻¹ := by
    simpa only [map_mul, map_inv, hfix x (Commute.refl _)] using hfix _ hy
  let d := y⁻¹ * ψ y
  have hd : Commute d x := by
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      _ = y⁻¹ * (ψ y * x * (ψ y)⁻¹) * y := by unfold d; group
      _ = x := by rw [hh]; group
  have h2 : ψ (ψ y) = y := by
    have he : ψ y = y * d := (mul_inv_cancel_left y (ψ y)).symm
    calc
      _ = ψ (y * d) := congrArg ψ he
      _ = y := by rw [map_mul, hfix d hd, he, mul_assoc, inv_eq_iff_mul_eq_one.mp (hexp d hd), mul_one]
  have htw := displacement_twist hna x ψ hw y
  rw [h2] at htw
  exact hne' (mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp htw).symm)

end Palomar.Diagonal
