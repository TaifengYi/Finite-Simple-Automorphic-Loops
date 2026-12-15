module

public import Palomar.BlocksPSL2

/-!
# The four-letter action in §5.1

For the nonsimple group PSL₂(3) the coordinate-loop argument needs
the square-one condition explicitly. The transpositions fail the
fixed-set divisibility test. The fixed-point-free involutions would
give a loop of odd order with nontrivial loop involutions.
-/

@[expose] public section

open Equiv MulAction Matrix
open scoped MatrixGroups Pointwise

namespace Palomar.Loop.OrbitData

variable {Q K A : Type*} [Group K] {L : Loop Q} {j : MulAut K}
  {d : Q → MulAut K} {P : MulAut K → Prop} [Fintype A]

private theorem fourth (hn : Fintype.card A = 4) {a b c u v : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) : u = v := by
  let s : Set A := {a,b,c}
  have hs : sᶜ.ncard = 1 := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, hn]
    unfold s
    rw [Set.ncard_insert_of_notMem (by simp [hab,hac]), Set.ncard_pair hbc]
  have hu : u ∈ sᶜ := by simp [s, hua,hub,huc]
  have hv : v ∈ sᶜ := by simp [s, hva,hvb,hvc]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hs
  rw [hx, Set.mem_singleton_iff] at hu hv
  exact hu.trans hv.symm

private theorem same_partner (hn : Fintype.card A = 4) {s t : Perm A}
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hs' : ∀ i, s i ≠ i) (ht' : ∀ i, t i ≠ i)
    {i : A} (he : s i = t i) : s = t := by
  ext x
  by_cases hx : x = i
  · exact hx.symm ▸ he
  by_cases hx' : x = s i
  · rw [hx', hs, he, ht]
  have hx'' : x ≠ t i := fun h => hx' (h.trans he.symm)
  exact fourth hn (hs' i).symm (Ne.symm hx) (Ne.symm hx')
    (fun h => hx' ((hs x).symm.trans (congrArg s h)))
    (fun h => hx (s.injective h)) (hs' x)
    (fun h => hx'' ((ht x).symm.trans (congrArg t h)))
    (fun h => hx (t.injective (h.trans he))) (ht' x)

private theorem four_commute (hn : Fintype.card A = 4) {s t : Perm A}
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hs' : ∀ i, s i ≠ i) (ht' : ∀ i, t i ≠ i) : Commute s t := by
  change s*t = t*s
  ext i
  change s (t i) = t (s i)
  by_cases he : s i = t i
  · rw [← he, hs, he, ht]
  exact fourth hn (hs' i).symm (ht' i).symm he
    (fun h => he ((congrArg s h).symm.trans (hs _)))
    (fun h => ht' _ (s.injective h)) (hs' _)
    (fun h => he ((ht _).symm.trans (congrArg t h)))
    (ht' _) (fun h => hs' _ (t.injective h))

variable [Fintype K] [MulAction K A] [MulAction (MulAut K) A]
  [IsMultiplyPretransitive K A 2] [FaithfulSMul K A]

theorem no_four_action (h : L.OrbitData j d P) (hc : Compatible K A)
    (hn : Fintype.card A = 4) (hj : j ≠ 1) (hj2 : j * j = 1) : False := by
  have := hc.faithful
  have hpos : 0 < Fintype.card A := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  have hle := h.fixed_le_one hc (by rw [hn]; exact Nat.prime_three.isPrimePow) hj
  have hev : 2 ∣ (fixedBy A j).ncard := even_fixed_of_square (by omega : 2 ∣ Fintype.card A)
    ((toPermHom (MulAut K) A) j) (by rw [← map_mul, hj2, map_one])
  have hfree (u : A) : j • u ≠ u := fun he =>
    (Set.ncard_ne_zero_of_mem (show u ∈ fixedBy A j from he)) (by omega)
  let ρ := toPermHom (MulAut K) A
  have hd (x : Q) : Function.Involutive (ρ (d x)) ∧ ∀ u, ρ (d x) u ≠ u := by
    obtain ⟨k, hk⟩ := h.label_transitive x
    rw [← hk]
    constructor
    · have he : ρ (MulAut.conj k * j * (MulAut.conj k)⁻¹) *
          ρ (MulAut.conj k * j * (MulAut.conj k)⁻¹) = 1 := by
        rw [← map_mul, ← MulAut.conj_apply, ← map_mul, hj2, map_one, map_one]
      exact fun u => Equiv.congr_fun he u
    · intro u
      obtain ⟨v, rfl⟩ := MulAction.surjective (MulAut.conj k) u
      change (MulAut.conj k * j * (MulAut.conj k)⁻¹) • (MulAut.conj k • v) ≠ MulAut.conj k • v
      rw [mul_smul, inv_smul_smul, mul_smul]
      exact (MulAction.injective _).ne (hfree v)
  let T := ({i} : Set A)ᶜ
  let f (x : Q) : T := ⟨ρ (d x) i, (hd x).2 i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply h.injective
      apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
      have he' : ρ (d x) i = ρ (d y) i := congrArg Subtype.val he
      exact Equiv.congr_fun
        (same_partner hn (hd x).1 (hd y).1 (hd x).2 (hd y).2 he')
    · rintro ⟨a, ha⟩
      obtain ⟨k, hi, ha'⟩ := is_two_pretransitive_iff.mp
        (inferInstance : IsMultiplyPretransitive K A 2) (hfree i).symm
          (show i ≠ a from Ne.symm ha)
      obtain ⟨x, hx⟩ := h.class_point k
      refine ⟨x, Subtype.ext ?_⟩
      change d x • i = a
      rw [hx, mul_smul, ← map_inv, hc, inv_smul_eq_iff.mpr hi.symm, mul_smul, hc, ha']
  have hcard := Nat.card_eq_of_bijective f hf
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card (α := A), hn] at hcard
  have : Finite Q := Finite.of_injective f hf.injective
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne L.e
  have hcomm := four_commute hn (hd L.e).1 (hd x).1 (hd L.e).2 (hd x).2
  rw [h.base] at hcomm
  have he : L.inv x = x := by
    apply h.injective
    apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
    have hρ : ρ (d (L.inv x)) = ρ (d x) := by
      rw [h.inverse x _ (L.mul_inv x), map_mul, map_mul, map_inv,
        mul_inv_eq_iff_eq_mul.mpr hcomm.eq]
    exact Equiv.congr_fun hρ
  have h2 := L.even_of_involution h.automorphic hx (by simpa only [he] using L.mul_inv x)
  rw [hcard] at h2
  contradiction

omit [Fintype K] in
open scoped Palomar.Projective in
theorem not_psl2_three {F : Type*} [Field F] [Finite F]
    (h : L.OrbitData j d P) (hj : j ≠ 1) (hj2 : j * j = 1)
    (e : K ≃* PSL(2,F)) (hn : Nat.card F = 3) : False := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite PSL(2,F)
  let := Fintype.ofFinite (Projective.Line F)
  let := (Projective.intrinsic F).action
  refine (h.changeGroup e).no_four_action (Projective.intrinsic F).compatible ?_
    (fun he => hj ((MulAut.congr e).injective (he.trans (map_one _).symm))) ?_
  · rw [← Nat.card_eq_fintype_card, Projective.line_card, ← Nat.card_eq_fintype_card, hn]
  · rw [← map_mul, hj2, map_one]

omit [Fintype K] in
/-- Local descent also supplies the square-one condition, so every
projective-line factor of field order at least three is excluded. -/
theorem not_psl2_section {F : Type*} [Field F] [Finite F]
    (h : L.OrbitData j d P) (hj : j ≠ 1) (hj2 : j * j = 1)
    (e : K ≃* PSL(2,F)) (hn : 3 ≤ Nat.card F) : False := by
  by_cases he : Nat.card F = 3
  · exact h.not_psl2_three hj hj2 e he
  · exact h.not_psl2 hj e (by omega)

end Palomar.Loop.OrbitData
