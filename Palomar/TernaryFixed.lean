module

public import Palomar.TernaryLie
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# A common kernel for the alternating operators

First restrict to the common kernel of the central commutators. On this
subgroup the operators commute. Each step uses the elementary fact that a
finite commuting family of square-zero maps on a nonzero subgroup has a
nonzero common kernel.
-/

@[expose] public section

namespace Palomar.Ternary.Laws

variable {V : Type*} [AddCommGroup V]

private theorem common_kernel {I : Type*} [Finite I] (A : I → AddMonoid.End V)
    (W : V → Prop) (hw : ∃ x, x ≠ 0 ∧ W x)
    (hkeep : ∀ i x, W x → W (A i x))
    (hsq : ∀ i, A i * A i = 0)
    (hcomm : ∀ i j x, W x → A i (A j x) = A j (A i x)) :
    ∃ x, x ≠ 0 ∧ W x ∧ ∀ i, A i x = 0 := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ x, x ≠ 0 ∧ W x ∧ ∀ i ∈ s, A i x = 0 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hw'⟩ := hw
    exact ⟨x,hx,hw',by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hw',hkill⟩ := ih
    by_cases hi : A i x = 0
    · exact ⟨x,hx,hw',by simpa [hi] using hkill⟩
    refine ⟨A i x, hi, hkeep i x hw', ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← mul_apply, hsq, AddMonoid.End.zero_apply]
    · rw [hcomm j i x hw', hkill _ hj, map_zero]

variable {M : Set V} {D : V → V → AddMonoid.End V} (h : Laws M D)

local notation "d" => delta D
local notation "F" => four D

include h

theorem delta_square {a : V} (ha : a ∈ M) (b : V) : d a b * d a b = 0 := by
  rw [delta, add_mul, mul_add, mul_add, h.left_left ha, h.zero_comp a ha, h.right_left ha,
    h.right_right ha, add_zero, add_zero]

theorem four_square (a b : V) {c e : V} (hc : c ∈ M) (he : e ∈ M) :
    F a b c e * F a b c e = 0 := by
  have hcomm := (h.four_central a b c e e (d a b c)).eq
  rw [h.four_expand, delta_comm (d a b c) e, delta_comm (d a b e) c,
    add_mul, mul_add, h.delta_square he, zero_add, zero_add] at hcomm
  rw [h.four_expand, delta_comm (d a b c) e, delta_comm (d a b e) c,
    add_mul, mul_add, mul_add, h.delta_square he, h.delta_square hc, zero_add, add_zero,
    hcomm, h.two_end]

theorem four_commute (a b c e f g i j : V) : Commute (F a b c e) (F f g i j) :=
  ((h.four_central a b c e f g).mul_right (h.four_central a b c e i j)).add_right
    ((h.four_central a b c e i j).mul_right (h.four_central a b c e f g))

private theorem extend_fixed {x : V} (hx : ∀ a ∈ M, ∀ b ∈ M, d a b x = 0) (a b : V) :
    d a b x = 0 := by
  refine h.span_induction (fun u => d a u x = 0) ?_ ?_ ?_ b
  · intro v hv
    rw [delta_comm]
    refine h.span_induction (fun u => d v u x = 0) ?_ ?_ ?_ a
    · exact hx v hv
    · rw [h.delta_zero, AddMonoid.End.zero_apply]
    · intro u w hu hw
      rw [h.delta_add, add_apply, hu, hw, add_zero]
  · rw [h.delta_zero, AddMonoid.End.zero_apply]
  · intro u w hu hw
    rw [h.delta_add, add_apply, hu, hw, add_zero]

/-- There is a nonzero vector annihilated by all alternating operators. -/
theorem exists_fixed [Finite V] [Nontrivial V] :
    ∃ x : V, x ≠ 0 ∧ ∀ a b : V, D a b x + D b a x = 0 := by
  classical
  let := Fintype.ofFinite V
  let I := ↥M × ↥M
  let A (i : I) := d i.1.val i.2.val
  let B (p : I × I) := bracket (A p.1) (A p.2)
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  obtain ⟨v,hv,_,hB⟩ := common_kernel B (fun _ => True) ⟨u,hu,trivial⟩
    (fun _ _ _ => trivial)
    (fun p => h.four_square _ _ p.2.1.property p.2.2.property)
    (fun p q x _ => by
      rw [← mul_apply, ← mul_apply]
      exact DFunLike.congr_fun (h.four_commute _ _ _ _ _ _ _ _).eq x)
  let W (x : V) := ∀ p, B p x = 0
  have hkeep (i : I) (x : V) (hx : W x) : W (A i x) := by
    intro p
    have hc : Commute (B p) (A i) := h.four_central _ _ _ _ _ _
    rw [← mul_apply, hc.eq, mul_apply, hx, map_zero]
  have hcomm (i j : I) (x : V) (hx : W x) : A i (A j x) = A j (A i x) := by
    have he : A i (A j x) + A j (A i x) = 0 := hx (i,j)
    exact add_right_cancel (he.trans (h.two _).symm)
  obtain ⟨x,hx,_,hk⟩ := common_kernel A W ⟨v,hv,hB⟩ hkeep
    (fun i => h.delta_square i.1.property _) hcomm
  exact ⟨x,hx,h.extend_fixed (x := x) (fun a ha b hb => hk (⟨a,ha⟩,⟨b,hb⟩))⟩

end Palomar.Ternary.Laws
