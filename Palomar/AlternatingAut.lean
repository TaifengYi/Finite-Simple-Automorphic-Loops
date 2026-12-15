module

public import Palomar.AlternatingCycles
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic.Ring

/-!
# Automorphisms of alternating groups in degree five or at least seven

The proof locates a point stabilizer by counting the incidences of its
three-cycles with their moved letters. Transitivity of its image under an
automorphism would imply that the degree divides six. A faithful action
on a nontrivial orbit then leaves precisely one point
fixed, and those fixed points determine the desired permutation.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction Finset

namespace Palomar.Alternating

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem not_dvd_three (m : ℕ) (hm : m = 4 ∨ 6 ≤ m) : ¬ (m + 1) ∣ m.descFactorial 3 := by
  intro h
  rcases hm with rfl | hm
  · exact (by decide : ¬ (4 + 1) ∣ Nat.descFactorial 4 3) h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
  have hd : (m + 1) ∣ 6 := by
    rw [Nat.dvd_add_iff_right h]
    refine ⟨t ^ 2 + 2 * t + 3, ?_⟩
    subst m
    simp [Nat.descFactorial_succ, Nat.add_assoc]
    ring
  have := Nat.le_of_dvd (by decide : 0 < 6) hd
  omega

/-- The images of the three-cycles have `m (m-1) (m-2)` incidences with
their moved letters. This total cannot be uniform on `m+1` letters. -/
private theorem not_transitive (hm : Fintype.card B = 4 ∨ 6 ≤ Fintype.card B)
    (hn : Fintype.card A = Fintype.card B + 1)
    (f : alternatingGroup B →* Perm A)
    (hf : ∀ g : alternatingGroup B, (g : Perm B).IsThreeCycle → (f g).IsThreeCycle) :
    ¬ IsPretransitive f.range A := by
  classical
  intro ht
  let T := {g : Perm B // g.IsThreeCycle}
  let i (g : T) : alternatingGroup B := ⟨g.1, g.2.mem_alternatingGroup⟩
  let w (a : A) (g : T) : ℕ := if f (i g) a ≠ a then 1 else 0
  have hrow (g : T) : ∑ a : A, w a g = 3 := by
    simpa only [w, Finset.sum_boole, Equiv.Perm.supportFinset, Nat.cast_id] using (hf (i g) g.2).card_supportFinset
  have hcol (a b : A) : ∑ g : T, w a g = ∑ g : T, w b g := by
    obtain ⟨⟨_, h, rfl⟩, rfl⟩ := ht.exists_smul_eq a b
    let c (g : T) : T := ⟨(h : Perm B) * g.1 * (h : Perm B)⁻¹,
      show (_ : Perm B).cycleType = {3} from cycleType_conj.trans g.2.cycleType⟩
    have hc : Function.Injective c := by
      intro g g' hgg'
      have he := congrArg Subtype.val hgg'
      exact Subtype.ext (mul_left_cancel (mul_right_cancel he))
    let e := Equiv.ofBijective c hc.bijective_of_finite
    apply Fintype.sum_equiv e
    intro g
    have he : i (e g) = h * i g * h⁻¹ := rfl
    change w a g = w (f h a) (e g)
    simp [w, he]
  have hsum : Fintype.card A ∣ Fintype.card T * 3 := by
    have hpos : 0 < Fintype.card A := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨∑ g : T, w a g, ?_⟩
    calc
      _ = ∑ g : T, ∑ b : A, w b g := by simp [hrow]
      _ = ∑ b : A, ∑ g : T, w b g := Finset.sum_comm
      _ = _ := by simp_rw [fun b => hcol b a]; simp
  have hcount : Fintype.card T * 3 = (Fintype.card B).descFactorial 3 := by
    unfold T
    rw [Fintype.card_subtype, Nat.descFactorial_eq_factorial_mul_choose]
    have he : (univ.filter (fun g : Perm B => g.IsThreeCycle)) =
        (univ.filter (fun g : Perm B => g.cycleType = {3})) := by
      apply Finset.filter_congr
      intro g _
      rfl
    rw [he, card_of_cycleType_singleton (by decide : 2 ≤ 3) (by omega)]
    rw [show Nat.factorial (3 - 1) = 2 by decide, show Nat.factorial 3 = 6 by decide]
    ring
  rw [hcount, hn] at hsum
  exact not_dvd_three _ hm hsum

private theorem three_le_orbit (f : alternatingGroup B →* Perm A)
    (hf : ∀ g : alternatingGroup B, (g : Perm B).IsThreeCycle → (f g).IsThreeCycle)
    (a : A) (g : f.range) (hg : g • a ≠ a) : 3 ≤ (orbit f.range a).ncard := by
  obtain ⟨k, hk, hka⟩ : ∃ k : alternatingGroup B, (k : Perm B).IsThreeCycle ∧ f k a ≠ a := by
    by_contra! h
    have ht : (⊤ : Subgroup (alternatingGroup B)) ≤ (stabilizer (Perm A) a).comap f := by
      rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
      exact fun k hk => h k hk
    obtain ⟨_, k, rfl⟩ := g
    exact hg (ht (show k ∈ (⊤ : Subgroup (alternatingGroup B)) from trivial))
  have h3 := hf k hk
  rw [← h3.card_supportFinset, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  rw [h3.supportFinset_eq_iff_mem_supportFinset.mpr (mem_supportFinset_iff.mpr hka)]
  let t : f.range := ⟨f k, k, rfl⟩
  simp only [Set.subset_def, Finset.mem_coe, mem_insert, mem_singleton]
  rintro x (rfl | rfl | rfl)
  · exact mem_orbit_self _
  · exact mem_orbit a t
  · exact mem_orbit a (t * t)

/-- A nontrivial orbit carries a faithful action of the alternating group,
and therefore has at least `m` letters. -/
private theorem large_orbit (hm : Fintype.card B = 4 ∨ 6 ≤ Fintype.card B)
    (hn : Fintype.card A = Fintype.card B + 1)
    (f : alternatingGroup B →* Perm A) (hf : Function.Injective f)
    (hcycles : ∀ g : alternatingGroup B, (g : Perm B).IsThreeCycle → (f g).IsThreeCycle) :
    ∃ a : A, Fintype.card B ≤ (orbit f.range a).ncard ∧
      ∃ g : f.range, g • a ≠ a := by
  have hm' : 4 ≤ Nat.card B := by rw [Nat.card_eq_fintype_card]; omega
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e := MonoidHom.ofInjective hf
  have : Nontrivial (alternatingGroup B) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have hc := two_mul_nat_card_alternatingGroup (α := B)
    rw [Nat.card_perm] at hc
    have h4 : 24 ≤ (Nat.card B).factorial := Nat.factorial_le hm'
    omega
  have : Nontrivial f.range := e.toEquiv.symm.nontrivial
  obtain ⟨g, hg⟩ := exists_ne (1 : f.range)
  obtain ⟨a, ha⟩ : ∃ a : A, g • a ≠ a := by
    by_contra! h
    exact hg (Subtype.ext (Perm.ext h))
  refine ⟨a, ?_, g, ha⟩
  let act := toPermHom f.range (orbit f.range a)
  have hinj : Function.Injective act := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hm with hm | hm
    · -- For B of size four, the complement of the orbit has at most two letters.
      have ho := three_le_orbit f hcycles a g ha
      have hc := Set.ncard_add_ncard_compl (orbit f.range a)
      rw [Nat.card_eq_fintype_card] at hc
      apply (Subgroup.eq_bot_iff_forall _).mpr
      intro k hk
      apply Subtype.ext
      ext b
      by_cases hb : b ∈ orbit f.range a
      · have hfix := DFunLike.congr_fun ((act.mem_ker).mp hk) (⟨b, hb⟩ : orbit f.range a)
        exact congrArg Subtype.val hfix
      · by_contra hmove
        have hob := three_le_orbit f hcycles b k hmove
        have hsub : orbit f.range b ⊆ (orbit f.range a)ᶜ := by
          intro x hx hxa
          exact hb (orbit_eq_iff.mp ((orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hxa)))
        have := Set.ncard_le_ncard hsub
        omega
    · have : IsSimpleGroup (alternatingGroup B) :=
        alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; omega)
      have : IsSimpleGroup f.range := e.symm.isSimpleGroup
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal act.ker with h | h
      · exact h
      · have he : act g = 1 := (act.mem_ker).mp (by rw [h]; trivial)
        have hfix := DFunLike.congr_fun he (⟨a, mem_orbit_self a⟩ : orbit f.range a)
        exact False.elim (ha (congrArg Subtype.val hfix))
  have hc : (Nat.card B).factorial ≤ 2 * (orbit f.range a).ncard.factorial := by
    rw [← Nat.card_perm, ← two_mul_nat_card_alternatingGroup, Nat.card_congr e.toEquiv,
      ← Nat.card_coe_set_eq, ← Nat.card_perm]
    exact Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective act hinj)
  rw [← Nat.card_eq_fintype_card]
  by_contra! hlt
  have hb : 2 * (orbit f.range a).ncard.factorial < (Nat.card B).factorial := by
    calc
      _ ≤ 2 * (Nat.card B - 1).factorial :=
        Nat.mul_le_mul_left 2 (Nat.factorial_le (by omega))
      _ < Nat.card B * (Nat.card B - 1).factorial :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
      _ = _ := Nat.mul_factorial_pred (by omega)
  exact hb.not_ge hc


/-- Among actions of the alternating group on one more point, any
faithful action taking three-cycles to three-cycles has a unique fixed point. -/
theorem unique_fixed_point (hm : Fintype.card B = 4 ∨ 6 ≤ Fintype.card B)
    (hn : Fintype.card A = Fintype.card B + 1)
    (f : alternatingGroup B →* Perm A) (hinj : Function.Injective f)
    (hf : ∀ g : alternatingGroup B, (g : Perm B).IsThreeCycle → (f g).IsThreeCycle) :
    ∃! b : A, ∀ g : alternatingGroup B, f g b = b := by
  obtain ⟨a, ha, h, hh⟩ := large_orbit hm hn f hinj hf
  have hnot : orbit f.range a ≠ Set.univ := fun e =>
    not_transitive hm hn f hf ((isPretransitive_iff_orbit_eq_univ a).mpr e)
  obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr hnot
  have hsing : (orbit f.range a)ᶜ.Subsingleton := by
    rw [← Set.ncard_le_one_iff_subsingleton]
    have hc := Set.ncard_add_ncard_compl (orbit f.range a)
    rw [Nat.card_eq_fintype_card] at hc
    omega
  refine ⟨b, ?_, ?_⟩
  · intro g
    apply hsing _ hb
    intro he
    obtain ⟨z, hz⟩ := mem_orbit_iff.mp he
    apply hb
    let k : f.range := ⟨f g, g, rfl⟩
    refine mem_orbit_iff.mpr ⟨k⁻¹ * z, ?_⟩
    rw [mul_smul, hz]
    exact inv_smul_smul k b
  · intro c hc
    apply hsing _ hb
    intro he
    have hc' : ∀ g : f.range, g • c = c := by
      rintro ⟨_, g, rfl⟩
      exact hc g
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp he
    have hac : a = c := by rw [← hc' g⁻¹, ← hg, inv_smul_smul]
    exact hh (by rw [hac, hc'])

/-- The image of the stabilizer of `a` under an automorphism has a unique
fixed letter. This is the letter to which `a` must be sent. -/
theorem unique_stabilizer_image (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A)
    (φ : MulAut (alternatingGroup A)) (a : A) :
    ∃! b : A, ∀ g : alternatingGroup A, (g : Perm A) a = a → (φ g : Perm A) b = b := by
  let s : Finset A := univ.erase a
  have hs : Fintype.card s = Fintype.card A - 1 := by
    simp [s]
  let f : alternatingGroup s →* Perm A :=
    (alternatingGroup A).subtype.comp (φ.toMonoidHom.comp (alternatingGroup.ofSubtype s))
  have hinj : Function.Injective f :=
    (alternatingGroup A).subtype_injective.comp
      (φ.injective.comp alternatingGroup.ofSubtype_injective)
  have hf (g : alternatingGroup s) (hg : (g : Perm s).IsThreeCycle) :
      (f g).IsThreeCycle := by
    apply map_three_cycle hn φ (x := alternatingGroup.ofSubtype s g)
    rw [alternatingGroup.coe_ofSubtype, IsThreeCycle, cycleType_ofSubtype]
    exact hg
  have hmem (g : alternatingGroup A) :
      g ∈ (alternatingGroup.ofSubtype s).range ↔ (g : Perm A) a = a := by
    rw [alternatingGroup.mem_range_ofSubtype_iff]
    simp [s, Finset.subset_iff]
    grind
  obtain ⟨b, hb, hu⟩ := unique_fixed_point (by omega) (by omega) f hinj hf
  refine ⟨b, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, rfl⟩ := (hmem g).mpr hg
    exact hb x
  · intro c hc
    apply hu
    intro g
    exact hc _ ((hmem _).mp ⟨g, rfl⟩)


/-- The action by conjugation of permutations on the alternating group is
bijective onto its automorphism group for degree five or at least seven. -/
theorem conjugation_bijective (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A) :
    Function.Bijective (MulAut.conjNormal (H := alternatingGroup A)) := by
  constructor
  · intro p q he
    ext a
    apply (unique_stabilizer_image hn (MulAut.conjNormal p) a).unique
    · intro g hg
      simp [MulAut.conjNormal_apply, hg]
    · rw [he]
      intro g hg
      simp [MulAut.conjNormal_apply, hg]
  · intro φ
    let σ (a : A) := Classical.choose (unique_stabilizer_image hn φ a).exists
    have hσ (a : A) : ∀ g : alternatingGroup A, (g : Perm A) a = a → (φ g : Perm A) (σ a) = σ a :=
      Classical.choose_spec (unique_stabilizer_image hn φ a).exists
    have heq (g : alternatingGroup A) (a : A) :
        σ ((g : Perm A) a) = (φ g : Perm A) (σ a) := by
      apply (unique_stabilizer_image hn φ ((g : Perm A) a)).unique (hσ _)
      intro h hh
      have hfix : (↑(g⁻¹ * h * g) : Perm A) a = a := by simp [hh]
      have hf := hσ a (g⁻¹ * h * g) hfix
      simpa using congrArg (φ g : Perm A) hf
    have honto : Function.Surjective σ := by
      have : IsPretransitive (alternatingGroup A) A :=
        alternatingGroup.isPretransitive_of_three_le_card A (by rw [Nat.card_eq_fintype_card]; omega)
      intro a
      obtain ⟨g, hg⟩ := exists_smul_eq (alternatingGroup A) (σ a) a
      refine ⟨(φ.symm g : Perm A) a, ?_⟩
      rw [heq, φ.apply_symm_apply]
      exact hg
    let p : Perm A := Equiv.ofBijective σ honto.bijective_of_finite
    refine ⟨p, ?_⟩
    ext g a
    obtain ⟨b, rfl⟩ := p.surjective a
    simp [MulAut.conjNormal_apply]
    exact heq g b

/-- The classical isomorphism `Sym(A) ≃ Aut(Alt(A))` for five or at least seven letters. -/
noncomputable def conjugation (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A) :
    Perm A ≃* MulAut (alternatingGroup A) :=
  MulEquiv.ofBijective _ (conjugation_bijective hn)

@[simp] theorem conjugation_apply (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A)
    (p : Perm A) (x : alternatingGroup A) :
    ↑(conjugation hn p x) = p * (x : Perm A) * p⁻¹ := rfl

@[simp] theorem conjugation_inner (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A) (x : alternatingGroup A) :
    conjugation hn (x : Perm A) = MulAut.conj x := rfl

@[simp] theorem conjugation_symm_inner (hn : Fintype.card A = 5 ∨ 7 ≤ Fintype.card A) (x : alternatingGroup A) :
    (conjugation hn).symm (MulAut.conj x) = (x : Perm A) :=
  (conjugation hn).symm_apply_apply x

end Palomar.Alternating
