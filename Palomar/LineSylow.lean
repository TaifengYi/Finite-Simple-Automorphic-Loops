module

public import Palomar.LineBaer

/-!
# Sylow fixed points and involutory translations

The family of line involutions through a Sylow fixed point is stable under
that Sylow subgroup. If its members commute, their subgroup has exponent
dividing two and is contained in that Sylow subgroup.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup

variable {Q : Type*} (L : Loop Q)

local notation "P" => L.line
local notation "T" => L.left

def LineCommute : Prop := ∀ x y z : Q, Commute (P x y) (P x z)

private theorem commuting_set_twoGroup {G : Type*} [Group G] (s : Set G)
    (h : s.Pairwise Commute) (hs : ∀ g ∈ s, g^2 = 1) : IsPGroup 2 (closure s) := by
  have := isMulCommutative_closure h
  rintro ⟨x,hx⟩
  refine ⟨1, Subtype.ext ?_⟩
  change x ^ (2^1) = 1
  rw [pow_one]
  induction hx using closure_induction with
  | mem a ha => exact hs a ha
  | one => exact one_pow _
  | mul a b ha hb ih ik =>
    have hc : Commute a b :=
      congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : closure s) ⟨b,hb⟩)
    rw [hc.mul_pow, ih, ik, _root_.one_mul]
  | inv a ha ih => rw [inv_pow, ih, inv_one]

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)
include ha ht

theorem lineFixed_of_lineCommute (hc : L.LineCommute) : L.LineFixed := by
  intro r s t hr _
  have h := Equiv.congr_fun (hc s r t).eq r
  rw [Perm.mul_apply, Perm.mul_apply, L.line_comm ha ht s r, L.line_fixed_left ha ht hr] at h
  rw [L.line_comm ha ht s r]
  exact h

theorem left_sq_of_sylow_fixed (R : Sylow 2 L.inn) {x : Q}
    (hf : ∀ g ∈ R, g.val x = x) (hc : ∀ y z : Q, Commute (P x y) (P x z)) :
    T x * T x = 1 := by
  let f : Q → L.inn := fun y => ⟨P x y, L.mem_inn.mpr ⟨L.line_mem _ _, L.line_base _ _⟩⟩
  let s := Set.range f
  have hp : IsPGroup 2 (closure s) := by
    apply commuting_set_twoGroup
    · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ _
      exact Subtype.ext (hc y z).eq
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (L.line_sq ha ht x y)
  have hm : R.toSubgroup ≤ normalizer s := by
    have hi (g : L.inn) (hg : g ∈ R) (t : L.inn) (ht' : t ∈ s) : g * t * g⁻¹ ∈ s := by
      obtain ⟨y, rfl⟩ := ht'
      refine ⟨g.val y, Subtype.ext ?_⟩
      change P x (g.val y) = g.val * P x y * g.val⁻¹
      rw [L.line_conj ha ht g.property, hf _ hg]
    intro g hg t
    refine ⟨hi g hg t, fun h => ?_⟩
    simpa only [_root_.inv_inv, inv_mul_cancel_left, ← mul_assoc, inv_mul_cancel,
      _root_.one_mul, inv_mul_cancel_right] using hi g⁻¹ (R.inv_mem hg) _ h
  have hl : closure s ≤ R.toSubgroup := sup_eq_left.mp
    (R.maximal_isPGroup.eq_of_ge (R.isPGroup.to_sup_of_normal_right' hp
      (hm.trans (normalizer_le_normalizer_closure s))) le_sup_left)
  ext y
  exact (L.line_fixed_left_iff ha ht x y).mp
    (hf (f y) (hl (subset_closure (show f y ∈ s from ⟨y, rfl⟩))))

theorem associative_of_lineCommute [Finite Q] (hs : L.Simple) (hc : L.LineCommute) :
    L.Associative := by
  cases subsingleton_or_nontrivial Q with
  | inl h => exact fun _ _ _ => h.elim _ _
  | inr h =>
    let R : Sylow 2 L.inn := Classical.choice inferInstance
    obtain ⟨x, hx, hf⟩ := L.exists_sylow_fixed ha ht R
    exact L.associative_of_involutive_translation ha ht hs hx
      (L.left_sq_of_sylow_fixed ha ht R hf (hc x)) (L.lineFixed_of_lineCommute ha ht hc)

end Palomar.Loop
