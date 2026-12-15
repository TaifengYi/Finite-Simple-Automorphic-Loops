module

public import Palomar.BlocksPrime

/-!
# Extending an auxiliary action to all automorphisms

Suppose elements of a fixed order each fix a unique letter, each
letter occurs, and two such elements at the same letter commute.
Then commutation characterizes equality of fixed letters. An arbitrary
automorphism preserves this characterization and so acts on the letters.
-/

@[expose] public section

open MulAction

namespace Palomar.Loop.OrbitData

variable {K A : Type*} [Group K] [MulAction K A] {p : ℕ}

structure IntrinsicAction (K A : Type*) [Group K] [MulAction K A] (p : ℕ) : Prop where
  realizes : ∀ i : A, ∃ k : K, orderOf k = p ∧ k • i = i
  unique : ∀ k : K, orderOf k = p → ∃! i : A, k • i = i
  commute : ∀ (i : A) (k l : K), orderOf k = p → orderOf l = p →
    k • i = i → l • i = i → Commute k l

namespace IntrinsicAction

variable (h : IntrinsicAction K A p)

include h

theorem exists_image (a : MulAut K) (i : A) :
    ∃! y : A, ∀ k : K, orderOf k = p → k • i = i → a k • y = y := by
  obtain ⟨l, hl, hli⟩ := h.realizes i
  obtain ⟨y, hy, hu⟩ := h.unique (a l) ((a.orderOf_eq l).trans hl)
  refine ⟨y, ?_, fun z hz => hu _ (hz _ hl hli)⟩
  intro k hk hki
  have he := (h.commute i l k hl hk hli hki).map a
  apply hu
  rw [← mul_smul, he.eq, mul_smul, hy]

noncomputable def image (a : MulAut K) (i : A) : A :=
  (h.exists_image a i).choose

theorem image_fixed (a : MulAut K) (i : A) {k : K}
    (hk : orderOf k = p) (hi : k • i = i) : a k • h.image a i = h.image a i :=
  (h.exists_image a i).choose_spec.1 k hk hi

theorem image_eq (a : MulAut K) (i y : A)
    (hy : ∀ k : K, orderOf k = p → k • i = i → a k • y = y) : h.image a i = y :=
  ((h.exists_image a i).choose_spec.2 y hy).symm

@[instance_reducible] noncomputable def action : MulAction (MulAut K) A where
  smul := h.image
  one_smul i := h.image_eq 1 i i (fun _ _ he => he)
  mul_smul a b i := h.image_eq (a * b) i _ (fun k hk hi =>
    h.image_fixed a _ ((b.orderOf_eq k).trans hk) (h.image_fixed b i hk hi))

theorem compatible : let _ := h.action; Compatible K A := by
  intro _ k i
  apply h.image_eq
  intro l _ hl
  rw [MulAut.conj_apply, mul_smul, inv_smul_smul, mul_smul, hl]

end IntrinsicAction

end Palomar.Loop.OrbitData
