module

public import Palomar.Labels
public import Mathlib.GroupTheory.PGroup

/-!
# Inner mappings and products of commuting inversion labels

The point stabilizer of a simple automorphic loop has very small fixed sets
for its normal subgroups. We also record how a pair of loop involutions supplies
two commuting permutations, one centralized by inversion and one inverted by it.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup

variable {Q : Type*} (L : Loop Q)

/-- Inner mapping group of a loop. -/
noncomputable def inn : Subgroup (Perm Q) :=
  L.mlt ⊓ MulAction.stabilizer (Perm Q) L.e

@[simp] theorem mem_inn {g : Perm Q} : g ∈ L.inn ↔ g ∈ L.mlt ∧ g L.e = L.e := Iff.rfl

theorem inn_le_mlt : L.inn ≤ L.mlt := inf_le_left

theorem inn_fix {g : Perm Q} (hg : g ∈ L.inn) : g L.e = L.e := (L.mem_inn.mp hg).2

/-- Primitivity, stated without the need to assume that the containing
subgroup lies in the multiplication group. -/
theorem inn_maximal (hs : L.Simple) {K : Subgroup (Perm Q)} (hk : L.inn ≤ K) :
    L.mlt ⊓ K ≤ L.inn ∨ L.mlt ≤ K := by
  have step (p q : Perm Q) (hp : p ∈ L.mlt) (hq : q ∈ L.mlt)
      (h : p L.e = q L.e) : p⁻¹ * q ∈ K := by
    apply hk
    exact L.mem_inn.mpr ⟨L.mlt.mul_mem (L.mlt.inv_mem hp) hq, Perm.inv_eq_iff_eq.mpr h.symm⟩
  let r (x y : Q) := (L.left x)⁻¹ * L.left y ∈ K
  have re : Equivalence r := by
    unfold r
    refine ⟨by intro x; rw [inv_mul_cancel]; exact K.one_mem, ?_, ?_⟩
    · intro x y h
      simpa only [mul_inv_rev, _root_.inv_inv] using K.inv_mem h
    · intro x y z h k
      simpa only [mul_assoc, mul_inv_cancel_left] using K.mul_mem h k
  have ri : L.Invariant r := by
    intro g hg x y h
    have hx := step _ _ (L.left_mem (g x)) (L.mlt.mul_mem hg (L.left_mem x)) (by simp)
    have hy := step _ _ (L.mlt.mul_mem hg (L.left_mem y)) (L.left_mem (g y)) (by simp)
    change (L.left x)⁻¹ * L.left y ∈ K at h
    change (L.left (g x))⁻¹ * L.left (g y) ∈ K
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using
      K.mul_mem hx (K.mul_mem h hy)
  rcases hs r re ri with h | h
  · left
    intro g hg
    have k := step _ _ hg.1 (L.left_mem (g L.e)) (by simp)
    have hg' : L.left (g L.e) ∈ K := by
      simpa only [mul_inv_cancel_left] using K.mul_mem hg.2 k
    exact L.mem_inn.mpr ⟨hg.1, h (x := g L.e) (y := L.e) (by
      simpa only [r, left_e, _root_.mul_one] using K.inv_mem hg')⟩
  · right
    intro g hg
    have k := step _ _ (L.left_mem (g L.e)) hg (by simp)
    have hg' : L.left (g L.e) ∈ K := by
      simpa only [r, left_e, inv_one, _root_.one_mul] using h L.e (g L.e)
    simpa only [mul_inv_cancel_left] using K.mul_mem hg' k

/-- A nontrivial subgroup of the stabilizer normalized by it cannot also be
normalized by a transporter moving the identity. -/
theorem inn_normalizer (hs : L.Simple) {N : Subgroup (Perm Q)}
    (hn : N ≤ L.inn) (hne : N ≠ ⊥) (hN : L.inn ≤ normalizer (N : Set (Perm Q))) :
    L.mlt ⊓ normalizer (N : Set (Perm Q)) ≤ L.inn := by
  rcases L.inn_maximal hs hN with h | h
  · exact h
  · exfalso
    apply hne
    refine bot_unique fun n hn' => mem_bot.mpr (Perm.ext fun x => ?_)
    have he := L.inn_fix (hn (((h (L.mlt.inv_mem (L.left_mem x))) n).mp hn'))
    rw [Perm.mul_apply, _root_.inv_inv, Perm.mul_apply, Perm.inv_eq_iff_eq] at he
    simpa only [left_apply, L.mul_one, Perm.one_apply] using he

/-- The common fixed set of a nontrivial normal subgroup of the inner
mapping group consists just of the identity. -/
theorem inn_normal_fixed (ha : L.Automorphic) (hs : L.Simple) {N : Subgroup (Perm Q)}
    (hn : N ≤ L.inn) (hne : N ≠ ⊥) (hN : L.inn ≤ normalizer (N : Set (Perm Q)))
    {x : Q} (hx : x ∈ fixed N) : x = L.e := by
  have hc := (L.fixed_translations ha (hn.trans L.inn_le_mlt)
    (fun _ hm => L.inn_fix (hn hm)) hx).1
  simpa using L.inn_fix (L.inn_normalizer hs hn hne hN
    (show L.left x ∈ L.mlt ⊓ normalizer (N : Set (Perm Q)) from
      ⟨hc.1, centralizer_le_normalizer _ hc.2⟩))

/-- In even degree the inner mapping group has trivial 2-core. -/
theorem inn_normal_twoGroup [Finite Q] (ha : L.Automorphic) (hs : L.Simple)
    (heven : Even (Nat.card Q)) {N : Subgroup (Perm Q)}
    (hn : N ≤ L.inn) (hN : L.inn ≤ normalizer (N : Set (Perm Q))) (hp : IsPGroup 2 N) :
    N = ⊥ := by
  by_contra hne
  have he : L.e ∈ MulAction.fixedPoints N Q := fun n => L.inn_fix (hn n.2)
  obtain ⟨x, hx, hne'⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q
    (even_iff_two_dvd.mp heven) he
  exact hne' (L.inn_normal_fixed ha hs hn hne hN (x := x) (fun n h => hx ⟨n, h⟩)).symm

theorem exists_fixed_inversion [Finite Q] (ha : L.Automorphic)
    (heven : Even (Nat.card Q)) : ∃ a, L.inv a = a ∧ a ≠ L.e := by
  let J := L.inversion ha
  have hp : IsPGroup 2 (zpowers J) := by
    intro g
    refine ⟨1, Subtype.ext ?_⟩
    change g.val ^ (2 ^ 1 : ℕ) = 1
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp g.property
    rw [← hi, pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, sq, show J * J = 1 from L.inversion_mul_self ha, one_zpow]
  have he : L.e ∈ MulAction.fixedPoints (zpowers J) Q := by
    intro g
    exact (zpowers_le.mpr (show J ∈ MulAction.stabilizer (Perm Q) L.e from L.inv_e)) g.2
  obtain ⟨a, h, hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q
    (even_iff_two_dvd.mp heven) he
  exact ⟨a, h ⟨J, mem_zpowers J⟩, Ne.symm hn⟩

variable (ha : L.Automorphic)

/-- The product of a label and the base label. -/
noncomputable def coreStep (x : Q) : Perm Q := L.label ha x * L.inversion ha

@[simp] theorem coreStep_e : L.coreStep ha L.e = 1 := by simp [coreStep]

theorem coreStep_inverted (x : Q) :
    L.inversion ha * L.coreStep ha x * (L.inversion ha)⁻¹ = (L.coreStep ha x)⁻¹ := by
  simp only [coreStep, mul_inv_rev, inversion_inv, label_inv, mul_assoc, inversion_mul_self,
    _root_.mul_one]

theorem coreStep_equivariant {g : Perm Q} (hg : g ∈ L.inn) (x : Q) :
    L.coreStep ha (g x) = g * L.coreStep ha x * g⁻¹ := by
  have h := L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)
  rw [coreStep, L.label_equivariant ha (L.inn_le_mlt hg), coreStep, mul_assoc, h.inv_left.eq]
  simp only [mul_assoc]

theorem coreStep_mem (x : Q) : L.coreStep ha x ∈ L.mlt := by
  have hm := L.inversion_conj_mem ha (L.mlt.inv_mem (L.left_mem x))
  rw [L.inversion_inv ha] at hm
  simpa only [coreStep, label, mul_assoc] using L.mlt.mul_mem (L.left_mem x) hm

theorem coreStep_mem_inn {a : Q} (hf : L.inv a = a) : L.coreStep ha a ∈ L.inn := by
  refine L.mem_inn.mpr ⟨L.coreStep_mem ha _, ?_⟩
  have hf' : L.mul a a = L.e := by simpa only [hf] using L.mul_inv a
  rw [coreStep, label, Perm.mul_apply, inversion_apply, L.inv_e]
  change L.mul a (L.inv (L.inv a)) = L.e
  rw [L.inv_inv ha, hf']

theorem coreStep_ne_one (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    {a : Q} (hne : a ≠ L.e) : L.coreStep ha a ≠ 1 := by
  intro h
  apply hne
  apply L.label_injective ha hs hj
  rw [label_e]
  exact mul_eq_one_iff_eq_inv.mp h

theorem coreStep_mul_self {a : Q} (hf : L.inv a = a) :
    L.coreStep ha a * L.coreStep ha a = 1 := by
  have h := L.commute_inversion ha (L.coreStep_mem ha a)
    (L.inn_fix (L.coreStep_mem_inn ha hf))
  have h' := h.symm.mul_inv_cancel
  rw [L.coreStep_inverted ha] at h'
  exact (congrArg (· * L.coreStep ha a) h'.symm).trans (inv_mul_cancel _)

/-- Two loop involutions give a product of labels fixing the loop product. -/
theorem labels_fix_product {a b : Q} (hf : L.inv a = a) (hg : L.inv b = b) :
    (L.label ha b * L.label ha a) (L.mul a b) = L.mul a b := by
  have h₁ : L.label ha a (L.mul a b) = L.mul a b := by
    have eq : (L.left a)⁻¹ (L.mul a b) = b := Perm.inv_eq_iff_eq.mpr rfl
    rw [label, Perm.mul_apply, eq, Perm.mul_apply, inversion_apply, hg, left_apply]
  have h₂ := L.label_transport ha (L.right b) (L.right_mem b)
  rw [right_apply, L.one_mul] at h₂
  have eq : (L.right b)⁻¹ (L.mul a b) = a := Perm.inv_eq_iff_eq.mpr rfl
  rw [Perm.mul_apply, h₁, h₂, Perm.mul_apply, eq, Perm.mul_apply, inversion_apply, hf,
      right_apply]

/-- For a loop involution `a` and an inner mapping `n`, let `v` be the
commutator of `n` with the base-label product. Then `v` commutes with its
conjugate by the left translation. Inversion fixes `v` and inverts this conjugate. -/
theorem involution_step {a : Q} (hf : L.inv a = a) {n : Perm Q} (hn : n ∈ L.inn) :
    let t := L.coreStep ha a
    let v := n * t * n⁻¹ * t⁻¹
    let w := L.left a * v * (L.left a)⁻¹
    Commute v w ∧ L.inversion ha * w * (L.inversion ha)⁻¹ = w⁻¹ := by
  let t := L.coreStep ha a
  let v := n * t * n⁻¹ * t⁻¹
  have hv : v ∈ L.inn := by
    have ht := L.coreStep_mem_inn ha hf
    exact L.inn.mul_mem (L.inn.mul_mem (L.inn.mul_mem hn ht) (L.inn.inv_mem hn))
      (L.inn.inv_mem ht)
  have heq : v = L.label ha (n a) * L.label ha a := by
    change n * L.coreStep ha a * n⁻¹ * (L.coreStep ha a)⁻¹ = _
    rw [← L.coreStep_equivariant ha hn]
    simp only [coreStep, mul_inv_rev, label_inv, mul_assoc, mul_inv_cancel_left]
  have hb : L.inv (n a) = n a := by
    have h := Equiv.congr_fun
      (L.commute_inversion ha (L.inn_le_mlt hn) (L.inn_fix hn)).eq a
    rw [Perm.mul_apply, Perm.mul_apply, inversion_apply, inversion_apply, hf] at h
    exact h.symm
  have hy : v (L.mul a (n a)) = L.mul a (n a) := by
    rw [heq]
    exact L.labels_fix_product ha hf hb
  have hw : L.left a * v * (L.left a)⁻¹ = L.coreStep ha (L.mul a (n a)) := by
    have h₁ := L.label_equivariant ha (L.left_mem a) (n a)
    have h₂ := L.label_equivariant ha (L.left_mem a) a
    have hf' : L.mul a a = L.e := by simpa only [hf] using L.mul_inv a
    rw [left_apply, hf', label_e] at h₂
    rw [left_apply] at h₁
    rw [heq, coreStep, h₁, h₂]
    simp only [mul_assoc, inv_mul_cancel_left]
  change Commute v (L.left a * v * (L.left a)⁻¹) ∧ _
  rw [hw]
  refine ⟨?_, L.coreStep_inverted ha _⟩
  have hc := L.coreStep_equivariant ha hv (L.mul a (n a))
  rw [hy] at hc
  exact mul_inv_eq_iff_eq_mul.mp hc.symm

end Palomar.Loop
