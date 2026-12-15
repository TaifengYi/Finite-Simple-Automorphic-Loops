module

public import Palomar.Labels
public import Mathlib.GroupTheory.PGroup

/-!
# Involutions and parity

A loop involution exists in even order. In the converse direction,
a nonidentity solution of `a * a = e` pairs off the factorizations
of `a` by `(u,v) ↦ (v⁻¹,u⁻¹)`.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {Q : Type*}

theorem two_group_of_square_one (f : Perm Q) (hf : f * f = 1) :
    IsPGroup 2 (Subgroup.zpowers f) := by
  rintro ⟨g, hg⟩
  refine ⟨1, Subtype.ext ?_⟩
  rw [pow_one, Subgroup.coe_pow, pow_two, Subgroup.coe_one]
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  change f ^ n * f ^ n = 1
  rw [← (Commute.refl f).mul_zpow, hf, one_zpow]

theorem even_of_free_involution [Finite Q] (f : Q → Q)
    (hi : Function.Involutive f) (hf : ∀ x, f x ≠ x) : Even (Nat.card Q) := by
  let g : Perm Q := ⟨f, f, hi, hi⟩
  have hg := two_group_of_square_one g (Perm.ext hi)
  rw [even_iff_two_dvd]
  by_contra hn
  obtain ⟨x, hx⟩ := hg.nonempty_fixed_point_of_prime_not_dvd_card Q hn
  exact hf x (hx ⟨g, Subgroup.mem_zpowers g⟩)

namespace Loop

variable (L : Loop Q) (ha : L.Automorphic)

include ha in
theorem even_of_involution [Finite Q] {a : Q} (hn : a ≠ L.e) (hs : L.mul a a = L.e) :
    Even (Nat.card Q) := by
  let f (x : Q) := L.inv ((L.left x)⁻¹ a)
  have h (x) : L.mul x ((L.left x)⁻¹ a) = a := (L.left x).apply_symm_apply a
  refine even_of_free_involution f ?_ ?_
  · intro x
    have h' : (L.left (f x))⁻¹ a = L.inv x := by
      rw [Perm.inv_eq_iff_eq, left_apply]
      exact (L.inv_eq_of_mul_eq hs).symm.trans
        ((congrArg L.inv (h x)).symm.trans (L.aaip ha x _))
    exact (congrArg L.inv h').trans (L.inv_inv ha x)
  · intro x hx
    have h' : (L.left x)⁻¹ a = L.inv x :=
      (L.inv_inv ha _).symm.trans (congrArg L.inv hx)
    exact hn ((h x).symm.trans ((congrArg (L.mul x) h').trans (L.mul_inv _)))

include ha in
theorem involution_of_even [Finite Q] (he : Even (Nat.card Q)) :
    ∃ a, a ≠ L.e ∧ L.mul a a = L.e := by
  have h := two_group_of_square_one (L.inversion ha) (L.inversion_mul_self ha)
  have hf : L.e ∈ MulAction.fixedPoints (Subgroup.zpowers (L.inversion ha)) Q := by
    rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact Perm.zpow_apply_eq_self_of_apply_eq_self
      (show L.inversion ha L.e = L.e from L.inv_e) k
  obtain ⟨a, ha', hne⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    Q (even_iff_two_dvd.mp he) hf
  have hx : L.inv a = a := ha' ⟨_, Subgroup.mem_zpowers (L.inversion ha)⟩
  exact ⟨a, hne.symm, by simpa only [hx] using L.mul_inv a⟩

include ha in
theorem even_iff_involution [Finite Q] :
    Even (Nat.card Q) ↔ ∃ a, a ≠ L.e ∧ L.mul a a = L.e :=
  ⟨L.involution_of_even ha, by rintro ⟨_, hn, h⟩; exact L.even_of_involution ha hn h⟩

/-- Nonidentity involutions of a simple loop with nontrivial inversion cannot
commute with every loop element. -/
theorem not_commutative_of_involution (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    {a : Q} (hne : a ≠ L.e) (hsq : L.mul a a = L.e) : ¬ L.Commutative := by
  intro hc
  have h : Commute (L.left a) (L.inversion ha) := by
    rw [Commute, SemiconjBy]
    symm
    apply mul_inv_eq_iff_eq_mul.mp
    rw [L.inversion_conj_left, L.inv_eq_of_mul_eq hsq]
    exact Perm.ext fun x => hc x a
  exact hne ((L.mul_one a).symm.trans ((L.commute_inversion_iff ha hs hj (L.left_mem a)).mp h))

/-- The commuting-involutions test (4). It supplies a single derangement for
which every ordered pair of labels is simultaneously conjugate to the base pair. -/
theorem commuting_test [Finite Q] (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    (he : Even (Nat.card Q)) :
    ∃ a, a ≠ L.e ∧ L.mul a a = L.e ∧
      ∃ g ∈ L.mlt, ∀ x, g x ≠ x ∧ L.label ha (g x) ≠ L.label ha x ∧
        Commute (L.label ha x) (L.label ha (g x)) ∧
        ∃ r ∈ L.mlt, L.label ha x = r * L.inversion ha * r⁻¹ ∧
          L.label ha (g x) = r * L.label ha a * r⁻¹ := by
  obtain ⟨a, hn, hsq⟩ := L.involution_of_even ha he
  have hc : Commute (L.inversion ha) (L.label ha a) :=
    mul_inv_eq_iff_eq_mul.mp ((L.label_inversion ha a).symm.trans
      (congrArg _ (L.inv_eq_of_mul_eq hsq)))
  refine ⟨a, hn, hsq, L.left a, L.left_mem a, fun x => ?_⟩
  have hr : L.label ha x = L.right x * L.inversion ha * (L.right x)⁻¹ := by
    simpa using L.label_transport ha (L.right x) (L.right_mem x)
  have hr' : L.label ha (L.left a x) = L.right x * L.label ha a * (L.right x)⁻¹ :=
    L.label_equivariant ha (L.right_mem x) a
  have hne : L.left a x ≠ x :=
    fun hx => hn (L.right_cancel (z := x) (hx.trans (L.one_mul x).symm))
  refine ⟨hne, (L.label_injective ha hs hj).ne hne, ?_, _, L.right_mem x, hr, hr'⟩
  rw [hr, hr']
  exact hc.map (MulAut.conj (L.right x)).toMonoidHom

end Loop
end Palomar
