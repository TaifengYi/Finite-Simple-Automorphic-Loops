module

public import Palomar.Hom
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The inner automorphism group as the unique minimal normal subgroup

The crucial observation is valid even for subgroups of the automorphism
group normalized by all inner automorphisms. We transport it to actions
on a conjugacy class below, without identifying the groups by notation.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {K : Type*} [Group K]

theorem conjugate_inner (a : MulAut K) (k : K) :
    a * MulAut.conj k * a⁻¹ = MulAut.conj (a k) := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

section Simple
variable [IsSimpleGroup K]

/-- A nonabelian simple group embeds in its automorphism group. -/
theorem inner_injective (hn : ¬ IsMulCommutative K) :
    Function.Injective (MulAut.conj : K →* MulAut K) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rcases Subgroup.Normal.eq_bot_or_eq_top (MulAut.conj : K →* MulAut K).ker with h | h
  · exact h
  · exfalso
    apply hn
    rw [isMulCommutative_iff]
    intro a b
    have h' : MulAut.conj a = 1 := MonoidHom.mem_ker.mp ((Subgroup.eq_top_iff' _).mp h a)
    exact mul_inv_eq_iff_eq_mul.mp (show a * b * a⁻¹ = b by
      rw [← MulAut.conj_apply, h', MulAut.one_apply])

theorem centralizes_inner_trivial (hn : ¬ IsMulCommutative K) {a : MulAut K}
    (hc : ∀ k, a * MulAut.conj k * a⁻¹ = MulAut.conj k) : a = 1 := by
  ext k
  exact inner_injective hn ((conjugate_inner a k).symm.trans (hc k))

theorem inner_orbit_nontrivial (hn : ¬ IsMulCommutative K) {j : MulAut K}
    (hj : j ≠ 1) : ∃ k, MulAut.conj k * j * (MulAut.conj k)⁻¹ ≠ j := by
  by_contra! h
  exact hj (centralizes_inner_trivial hn fun k =>
    mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp (h k)).symm)

/-- A nontrivial subgroup normalized by the inner automorphisms contains them. -/
theorem contains_inner (hn : ¬ IsMulCommutative K)
    (U : Subgroup (MulAut K)) (hne : ∃ a ∈ U, a ≠ 1)
    (hnorm : ∀ k : K, ∀ a ∈ U, MulAut.conj k * a * (MulAut.conj k)⁻¹ ∈ U) :
    ∀ k : K, MulAut.conj k ∈ U := by
  let N := U.comap MulAut.conj
  have : N.Normal := by
    constructor
    intro n h k
    change MulAut.conj (k * n * k⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv]
    exact hnorm k _ h
  rcases Subgroup.Normal.eq_bot_or_eq_top N with h | h
  · obtain ⟨a, ha, hne⟩ := hne
    exfalso
    apply hne
    apply centralizes_inner_trivial hn
    intro k
    have hmem : a k * k⁻¹ ∈ N := by
      change MulAut.conj (a k * k⁻¹) ∈ U
      rw [map_mul, map_inv, ← conjugate_inner, mul_assoc, mul_assoc, ← mul_assoc (MulAut.conj k)]
      exact U.mul_mem ha (hnorm k _ (U.inv_mem ha))
    have hk : a k * k⁻¹ = 1 := (Subgroup.eq_bot_iff_forall _).mp h _ hmem
    rw [conjugate_inner, mul_inv_eq_one.mp hk]
  · exact (Subgroup.eq_top_iff' N).mp h

end Simple

variable {Q : Type*} {L : Loop Q} {d : Q → MulAut K}

/-- The permutation `g` has the given action on the labels. -/
def Induces (d : Q → MulAut K) (a : MulAut K) (g : Perm Q) : Prop :=
  ∀ x, d (g x) = a * d x * a⁻¹

namespace Induces

variable {a b : MulAut K} {g h : Perm Q}

theorem one (d : Q → MulAut K) : Induces d 1 1 := by
  intro x
  simp

theorem mul (hg : Induces d a g) (hh : Induces d b h) : Induces d (a * b) (g * h) := by
  intro x
  rw [Perm.mul_apply, hg, hh, mul_inv_rev]
  simp only [mul_assoc]

theorem inv (hg : Induces d a g) : Induces d a⁻¹ g⁻¹ := by
  intro x
  have he := hg (g⁻¹ x)
  rw [Perm.inv_def, Equiv.apply_symm_apply] at he
  rw [he]
  simp [mul_assoc, Perm.inv_def]

theorem conj (hg : Induces d a g) (hh : Induces d b h) :
    Induces d (a * b * a⁻¹) (g * h * g⁻¹) := (hg.mul hh).mul hg.inv

theorem unique (hi : Function.Injective d) (hg : Induces d a g) (hh : Induces d a h) :
    g = h := Perm.ext fun x => hi ((hg x).trans (hh x).symm)

theorem ne_one (hi : Function.Injective d) (hg : Induces d a g) (hne : g ≠ 1) : a ≠ 1 := by
  rintro rfl
  exact hne (hg.unique hi (one _))

end Induces

/-- The subgroup of all lifts of elements of `B` to automorphisms of `K`. -/
def lifts (d : Q → MulAut K) (B : Subgroup (Perm Q)) : Subgroup (MulAut K) where
  carrier := {a | ∃ g ∈ B, Induces d a g}
  one_mem' := ⟨1, B.one_mem, Induces.one _⟩
  mul_mem' := by
    rintro a b ⟨g, hg, hga⟩ ⟨h, hh, hhb⟩
    exact ⟨_, B.mul_mem hg hh, hga.mul hhb⟩
  inv_mem' := by
    rintro a ⟨g, hg, hga⟩
    exact ⟨_, B.inv_mem hg, hga.inv⟩

theorem lifts_closed (B : Subgroup (Perm Q)) {a : MulAut K} {g : Perm Q}
    (hg : Induces d a g) (hN : ∀ p ∈ B, g * p * g⁻¹ ∈ B) :
    ∀ b ∈ lifts d B, a * b * a⁻¹ ∈ lifts d B := by
  rintro b ⟨p, hp, hpb⟩
  exact ⟨_, hN _ hp, hg.conj hpb⟩

namespace Loop

theorem IsAut.conj_left {a : Perm Q} (ha : L.IsAut a) (x : Q) :
    a * L.left x * a⁻¹ = L.left (a x) := by
  ext y
  rw [Perm.mul_apply, Perm.mul_apply, left_apply, left_apply, ha, Perm.inv_def, Equiv.apply_symm_apply]

theorem IsAut.conj_right {a : Perm Q} (ha : L.IsAut a) (x : Q) :
    a * L.right x * a⁻¹ = L.right (a x) := by
  ext y
  rw [Perm.mul_apply, Perm.mul_apply, right_apply, right_apply, ha, Perm.inv_def, Equiv.apply_symm_apply]

theorem IsAut.conj_mem {a : Perm Q} (ha : L.IsAut a) {p : Perm Q} (hp : p ∈ L.mlt) :
    a * p * a⁻¹ ∈ L.mlt := by
  change (MulAut.conj a) p ∈ L.mlt
  refine L.mlt_induction (P := fun p => (MulAut.conj a) p ∈ L.mlt) ?_ ?_ ?_ ?_ ?_ hp
  · intro x
    rw [MulAut.conj_apply, ha.conj_left]
    exact L.left_mem _
  · intro x
    rw [MulAut.conj_apply, ha.conj_right]
    exact L.right_mem _
  · rw [map_one]; exact L.mlt.one_mem
  · intro g h hg hh
    rw [map_mul]; exact L.mlt.mul_mem hg hh
  · intro g hg
    rw [map_inv]; exact L.mlt.inv_mem hg

theorem AffineMap.conj_mem {g : Perm Q} (hg : L.AffineMap g) {p : Perm Q}
    (hp : p ∈ L.mlt) : g * p * g⁻¹ ∈ L.mlt := by
  obtain ⟨a, ha, hga⟩ := hg
  have h : g = L.left (g L.e) * a := Perm.ext hga
  rw [h, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc a, ← mul_assoc (a * p)]
  exact L.mlt.mul_mem (L.left_mem _) (L.mlt.mul_mem (ha.conj_mem hp) (L.mlt.inv_mem (L.left_mem _)))

end Loop

end Palomar
