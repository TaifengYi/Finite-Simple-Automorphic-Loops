module

public import Palomar.SoclePower
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# A centralizer calculation in a minimal normal subgroup

A normal subgroup of a finite characteristically simple group is complemented
by its centralizer. In the nonabelian case this lets us pass from fixed
commutators to a commutator centralizing the whole minimal normal group.
-/

@[expose] public section

namespace Palomar

open Subgroup
open scoped commutatorElement

namespace MinimalNormal

variable {H : Type*} [Group H] [Finite H] {N : Subgroup H} (h : MinimalNormal N)

include h

/-- A normal subgroup of `N` and its centralizer generate `N`. -/
theorem normal_sup_centralizer (D : Subgroup N) (hD : D.Normal) :
    D ⊔ centralizer (D : Set N) = ⊤ := by
  let : Nontrivial N := (nontrivial_iff_ne_bot _).mpr h.ne_bot
  obtain ⟨M, hM⟩ := exists_minimal (G := N)
  let A (f : N ≃* N) := M.map f.toMonoidHom
  have hc : (iSup A).Characteristic := by
    refine characteristic_iff_map_le.mpr fun f => ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun g => ?_
    unfold A
    rw [Subgroup.map_map]
    exact le_iSup A (g.trans f)
  have hu : iSup A = ⊤ := by
    apply (h.characteristic_simple _ hc).resolve_left
    intro he
    exact (hM.map (MulEquiv.refl _)).ne_bot (bot_unique
      (show A (MulEquiv.refl _) ≤ ⊥ from he ▸ le_iSup A _))
  apply top_unique
  rw [← hu]
  refine iSup_le fun f => ?_
  have hf := hM.map f
  have hh : MinimalNormal (A f) := hf
  have hn := hh.normal
  rcases hh.minimal (A f ⊓ D) inferInstance inf_le_left with hd | he
  · apply le_trans _ le_sup_right
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy =>
      (commute_of_normal_of_disjoint _ _ hn hD (disjoint_iff.mpr hd) x y hx hy).symm.eq
  · exact (inf_eq_left.mp he).trans le_sup_left

end MinimalNormal

namespace Component

variable {U G : Type*} [Group U] [Group G] (f : U →* G) (t w : G)
    (h : ∀ m : U, Commute t ⁅f m, w⁆)

include h

/-- If each commutator with `w` centralizes `t`, so does each conjugate. -/
theorem commute_conjugate (m n : U) :
    Commute t (f m * ⁅f n, w⁆ * (f m)⁻¹) := by
  have hc := (h (m * n)).mul_right (h m).inv_right
  rw [map_mul, commutatorElement_mul_left_eq_conj_mul, mul_inv_cancel_right] at hc
  exact hc

/-- The entire family of commutators with `t` centralizes the entire family
of commutators with `w`. -/
theorem commute_cross (m n : U) :
    Commute ⁅f m, t⁆ ⁅f n, w⁆ := by
  have hc := (Commute.conj_iff (f m)).mpr (commute_conjugate f t w h m⁻¹ n)
  rw [map_inv, inv_inv, mul_assoc (f m)⁻¹, mul_inv_cancel_left, mul_inv_cancel_right] at hc
  rw [commutatorElement_def]
  exact hc.mul_left (h n).inv_left

/-- One may deduce a central commutator from a minimal normal subgroup and
a symmetry `τ` induced by conjugation by `t`. -/
theorem commutator_central
    (hz : center U = ⊥)
    (hs : ∀ D : Subgroup U, D.Normal → D ⊔ centralizer (D : Set U) = ⊤)
    (τ : MulAut U) (ht : ∀ n, f (τ n) = t * f n * t⁻¹)
    (hw : ∀ n, Commute t (f n) → Commute (f n) w)
    (m n : U) : Commute (f m) ⁅f n, w⁆ := by
  let S : Set G := {z | ∃ k, ⁅f k, w⁆ = z}
  let D := (centralizer S).comap f
  have din (d : U) : d ∈ D ↔ ∀ k, Commute (f d) ⁅f k, w⁆ := by
    constructor
    · intro hd k
      exact (show Commute ⁅f k, w⁆ (f d) from mem_centralizer_iff.mp hd _ ⟨k, rfl⟩).symm
    · intro hd
      apply mem_centralizer_iff.mpr
      rintro _ ⟨k, rfl⟩
      exact (hd k).symm.eq
  have dn : D.Normal := by
    constructor
    intro d hd u
    rw [din]
    intro k
    have hc := (Commute.conj_iff (f u)).mpr (((din d).mp hd (u⁻¹ * k)).mul_right
      ((din d).mp hd u⁻¹).inv_right)
    rw [map_mul, commutatorElement_mul_left_eq_conj_mul, mul_inv_cancel_right, map_inv,
      inv_inv, mul_assoc (f u)⁻¹, mul_inv_cancel_left, mul_inv_cancel_right] at hc
    rw [map_mul, map_mul, map_inv]
    exact hc
  have diff (k : U) : k * (τ k)⁻¹ ∈ D := by
    rw [din]
    intro j
    rw [map_mul, map_inv, ht, conj_inv, ← mul_assoc, ← mul_assoc, ← commutatorElement_def]
    exact commute_cross f t w h k j
  have hdc : D ⊓ centralizer (D : Set U) ≤ center U := by
    intro z hz'
    rw [mem_center_iff]
    intro x
    have hx : x ∈ D ⊔ centralizer (D : Set U) := by rw [hs D dn]; exact mem_top x
    obtain ⟨d, hd, c, hc, rfl⟩ := mem_sup_of_normal_left.mp hx
    exact ((show Commute d z from mem_centralizer_iff.mp hz'.2 _ hd).mul_left
      (show Commute z c from mem_centralizer_iff.mp hc _ hz'.1).symm).eq
  have hct {c : U} (hc : c ∈ centralizer (D : Set U)) : Commute (f c) w := by
    have htc : τ c ∈ centralizer (D : Set U) := by
      apply mem_centralizer_iff.mpr
      intro d hd
      have hd' : τ.symm d ∈ D := by
        have hm := diff (τ.symm d)
        rw [MulEquiv.apply_symm_apply] at hm
        simpa only [inv_mul_cancel_right] using D.mul_mem hm hd
      simpa using congrArg τ (mem_centralizer_iff.mp hc _ hd')
    have hc' := hdc (show c * (τ c)⁻¹ ∈ D ⊓ centralizer (D : Set U) from
      ⟨diff c, (centralizer (D : Set U)).mul_mem hc ((centralizer (D : Set U)).inv_mem htc)⟩)
    rw [hz, mem_bot, mul_inv_eq_one] at hc'
    apply hw
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← ht, ← hc']
  have hn : n ∈ D ⊔ centralizer (D : Set U) := by rw [hs D dn]; exact mem_top n
  have hm : m ∈ D ⊔ centralizer (D : Set U) := by rw [hs D dn]; exact mem_top m
  obtain ⟨d, hd, c, hc, rfl⟩ := mem_sup_of_normal_left.mp hm
  rw [map_mul]
  apply ((din d).mp hd n).mul_left
  obtain ⟨d', hd', c', hc', rfl⟩ := mem_sup_of_normal_left.mp hn
  rw [map_mul, commutatorElement_mul_left_eq_conj_mul, (hct hc').commutator_eq,
      mul_one, mul_inv_cancel, one_mul, commutatorElement_def]
  have hh : Commute (f c) (f d') :=
    (show Commute d' c from mem_centralizer_iff.mp hc _ hd').symm.map f
  exact ((hh.mul_right (hct hc)).mul_right hh.inv_right).mul_right (hct hc).inv_right

end Component

end Palomar
