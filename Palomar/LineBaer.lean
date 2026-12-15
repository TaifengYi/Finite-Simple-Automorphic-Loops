module

public import Palomar.Baer
public import Palomar.LineAction
public import Palomar.TranslationSylow
public import Palomar.Socle
import Mathlib.Tactic.Group

/-!
# Involutory translations and Baer–Suzuki

For an involutory translation, conjugation by an inverse translation introduces
a binary line involution. We compute the square of a product with a conjugate,
so a local fixed point condition gives a normal 2-subgroup by Baer–Suzuki.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:68 " ◇ " => L.diamond
local notation "P" => L.line
local notation "T" => L.left

theorem associative_of_normal_twoGroup [Finite Q] (ha : L.Automorphic) (hs : L.Simple)
    {N : Subgroup L.mlt} (hn : N.Normal) (hp : IsPGroup 2 N) (hne : N ≠ ⊥) :
    L.Associative := by
  let Z := (center N).map N.subtype
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  have hz : Z ≠ ⊥ := mt ((center N).map_eq_bot_iff_of_injective N.subtype_injective).mp
    ((center N).nontrivial_iff_ne_bot.mp hp.center_nontrivial)
  have hnz : Z.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← normalizer_eq_top_iff.mpr hn]
    exact normalizer_le_of_characteristic (show (center N).Characteristic from inferInstance)
  apply L.associative_of_commuting_normal ha hs hn hne hnz hz
  rintro a _ ha' ⟨b, hb, rfl⟩
  exact congrArg Subtype.val (mem_center_iff.mp hb ⟨a, ha'⟩)

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)
include ha ht

theorem line_commutator_of_left_sq {r s : Q} (hr : T r * T r = 1)
    (hs : T s * T s = 1) : ⁅T r, T s⁆ = P r s := by
  have h : s ⋆ r = s ◇ r := by
    rw [L.mul_diamond_squares ha ht, show s ⋆ (s ⋆ r) = r from Equiv.congr_fun hs r,
      show r ⋆ (r ⋆ s) = s from Equiv.congr_fun hr s, L.diamond_comm ha ht]
  have hi := L.line_of_left_sq ha ht hs r
  rw [h, ← L.line_move ha ht, inv_eq_of_mul_eq_one_right hr] at hi
  rw [commutatorElement_def, inv_eq_of_mul_eq_one_right hr, inv_eq_of_mul_eq_one_right hs,
    hi, L.line_comm ha ht s r, mul_assoc]
  have hc := L.commute_left_of_fixed (L.line_aut ha s r) (L.line_fixed_left ha ht hs r)
  rw [L.line_comm ha ht r s, hc.eq, ← mul_assoc, hs, _root_.one_mul]

private theorem left_product_four {r s : Q} (hr : T r * T r = 1) (hs : T s * T s = 1) :
    (T r * T s)^4 = 1 := by
  have h := L.left_commutator_sq ha ht r s
  rw [commutatorElement_def, inv_eq_of_mul_eq_one_right hr, inv_eq_of_mul_eq_one_right hs,
    mul_assoc (T r * T s), ← sq, ← pow_mul] at h
  exact h

/-- The local fixed-point condition is weaker than requiring all line
involutions through a common point to commute. -/
def LineFixed : Prop :=
  ∀ r s t : Q, T r * T r = 1 → T s * T s = 1 → P s r (P s t r) = P s t r

private theorem left_line_product_eight (hp : L.LineFixed) {r s : Q}
    (hr : T r * T r = 1) (hs : T s * T s = 1) (t : Q) :
    (T r * (T s * P s t))^8 = 1 := by
  let v := P s t
  let u := v r
  have hv : L.IsAut v := L.line_aut ha s t
  have hu : T u * T u = 1 := L.left_sq_conj hv hr
  have hvs : v s = s := L.line_fixed_left ha ht hs t
  have hvv : v * v = 1 := by rw [← sq]; exact L.line_sq ha ht s t
  have hpu : P s u r = r := by
    have h := hp u s t hu hs
    rwa [show P s t u = r from L.line_involutive ha ht s t r] at h
  have hpr : P s u u = u := by
    rw [L.line_comm ha ht]; exact L.line_fixed_left ha ht hu s
  have heq : (T r * (T s * P s t))^2 = T r * T u * P s u := by
    have h1 : v * T r * v = T u := by
      simpa only [inv_eq_of_mul_eq_one_right hvv] using hv.conj_left r
    have h2 : T u * P s u = T s * T u * T s := by
      rw [L.line_comm ha ht, ← L.line_commutator_of_left_sq ha ht hu hs,
        commutatorElement_def, inv_eq_of_mul_eq_one_right hu,
        inv_eq_of_mul_eq_one_right hs, ← mul_assoc, ← mul_assoc, ← mul_assoc, hu,
        _root_.one_mul]
    change (T r * (T s * v))^2 = _
    rw [sq, mul_assoc (T r) (T u), h2, ← h1]
    have h3 := L.commute_left_of_fixed hv hvs
    simp only [mul_assoc, h3.eq]
  have hc : Commute (T r * T u) (P s u) :=
    (L.commute_left_of_fixed (L.line_aut ha _ _) hpu).symm.mul_left
      (L.commute_left_of_fixed (L.line_aut ha _ _) hpr).symm
  rw [show 8 = 2 * 4 by decide, pow_mul, heq, hc.mul_pow,
    L.left_product_four ha ht hr hu, show 4 = 2 * 2 by decide, pow_mul,
    L.line_sq ha ht, one_pow, _root_.one_mul]

theorem left_conj_product_eight (hp : L.LineFixed) {r : Q}
    (hr : T r * T r = 1) {g : Perm Q} (hg : g ∈ L.mlt) :
    (T r * (g * T r * g⁻¹))^8 = 1 := by
  let y := g L.e
  let h := T y * g
  have hi : L.IsAut h :=
    ha _ (L.mlt.mul_mem (L.left_mem _) hg) (ht y)
  have hh : g = (T y)⁻¹ * h := (inv_mul_cancel_left _ _).symm
  have heq : g * T r * g⁻¹ = (T y)⁻¹ * T (h r) * T y := by
    rw [← hi.conj_left, hh]
    group
  have hs := L.left_sq_conj hi hr
  rw [heq, L.line_of_left_sq ha ht hs]
  exact L.left_line_product_eight ha ht hp hr hs _

/-- A single nontrivial involutory translation suffices, subject to the
local condition on pairs of involutory translations. -/
theorem associative_of_involutive_translation [Finite Q] (hs : L.Simple) {x : Q}
    (hx : x ≠ L.e) (hxx : T x * T x = 1) (hp : L.LineFixed) : L.Associative := by
  let u : L.mlt := ⟨T x, L.left_mem _⟩
  obtain ⟨N, hn, hN, hu⟩ := baer_two u (Subtype.ext hxx)
    (fun g => Subtype.ext (L.left_conj_product_eight ha ht hp hxx g.property))
  apply L.associative_of_normal_twoGroup ha hs hn hN
  intro h
  rw [h, mem_bot] at hu
  have he : T x = 1 := congrArg Subtype.val hu
  exact hx (by simpa using Equiv.congr_fun he L.e)

/-- This reduction has only the local line identity as a remaining input. -/
theorem associative_of_lineFixed [Finite Q] (hs : L.Simple) (hp : L.LineFixed) :
    L.Associative := by
  cases subsingleton_or_nontrivial Q with
  | inl h => exact fun _ _ _ => h.elim _ _
  | inr h =>
    obtain ⟨x,hx,hxx⟩ := L.exists_involutive_translation ha ht
    exact L.associative_of_involutive_translation ha ht hs hx hxx hp

end Palomar.Loop
