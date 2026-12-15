module

public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Coordinates on the projective line

We use Mathlib's projective special linear group and its faithful action
on one-dimensional subspaces. The affine chart identifies the stabilizer
of infinity with the maps of square slope.
-/

@[expose] public section

open Matrix MulAction Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

namespace Palomar.Projective

noncomputable section

abbrev Line (F : Type*) [Field F] := ℙ F (Fin 2 → F)

variable {F : Type*} [Field F]

local notation "K" => PSL(2, F)
local notation "A" => Line F
local notation "GL₂" => GL (Fin 2) F

def infinity : A := Projectivization.mk F ![1,0] (by
  intro h
  exact one_ne_zero (congrFun h 0))

def pt (x : F) : A := Projectivization.mk F ![x,1] (by
  intro h
  exact one_ne_zero (congrFun h 1))

theorem pt_ne (x : F) : pt x ≠ infinity := by
  intro he
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp he
  have h := congrFun hc 1
  simp at h

theorem pt_injective : Function.Injective (pt : F → A) := by
  intro x y he
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp he
  have h := congrFun hc 1
  simp at h
  simpa [h] using (congrFun hc 0).symm

theorem cases_line (a : A) : a = infinity ∨ ∃ x : F, a = pt x := by
  induction a using Projectivization.ind with
  | _ v hv =>
    by_cases h : v 1 = 0
    · left
      apply (mk_eq_mk_iff' F _ _ _ _).mpr
      refine ⟨v 0, funext (Fin.forall_fin_two.mpr ?_)⟩
      simp [h]
    right
    refine ⟨v 0 / v 1, (mk_eq_mk_iff' F _ _ _ _).mpr ⟨v 1, ?_⟩⟩
    exact funext (Fin.forall_fin_two.mpr (by simp [mul_div_cancel₀ _ h]))

theorem exists_pt {a : A} (ha : a ≠ infinity) : ∃ x : F, a = pt x :=
  (cases_line a).resolve_left ha

def optionEquiv : Option F ≃ A := by
  let f : Option F → A := (Option.elim · infinity pt)
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (pt_ne _ h.symm)
    · exact False.elim (pt_ne _ h)
    · exact congrArg some (pt_injective h)
  · intro a
    rcases cases_line a with rfl | ⟨x, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some x, rfl⟩

scoped instance lineFinite [Finite F] : Finite (Line F) :=
  Finite.of_surjective optionEquiv optionEquiv.surjective

theorem line_card [Fintype F] : Nat.card A = Fintype.card F + 1 := by
  rw [← Nat.card_congr (optionEquiv (F := F)), Nat.card_eq_fintype_card, Fintype.card_option]

scoped instance two_transitive : IsMultiplyPretransitive K A 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g, hg, hg'⟩ := is_two_pretransitive_iff.mp
    (inferInstance : IsMultiplyPretransitive SL(2,F) A 2) hab hcd
  exact ⟨(g : K), hg, hg'⟩

theorem gl_eq_of_scalar {g h : GL₂} {c : F} (he : g.val = c • h.val) (a : A) :
    g • a = h • a := by
  induction a using Projectivization.ind with
  | _ v hv =>
    rw [smul_mk, smul_mk, mk_eq_mk_iff']
    refine ⟨c, ?_⟩
    change c • h.val *ᵥ v = g.val *ᵥ v
    rw [he, smul_mulVec]

theorem gl_commute {g h : GL₂} {c : F} (he : g.val * h.val = c • (h.val * g.val)) (a : A) :
    g • h • a = h • g • a := by
  rw [← mul_smul, ← mul_smul]
  exact gl_eq_of_scalar (c := c) he a

theorem realize (g : GL₂) (hs : IsSquare g.val.det) :
    ∃ k : K, ∀ a : A, k • a = g • a := by
  obtain ⟨c, hc⟩ := hs
  have hne : c ≠ 0 := by
    intro he
    exact g.det_ne_zero (by rw [hc, he, zero_mul])
  let k : SL(2,F) := ⟨c⁻¹ • g.val, by
    rw [det_smul, Fintype.card_fin, hc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hne)]⟩
  exact ⟨(k : K), fun a => gl_eq_of_scalar (g := k.toGL) (h := g) (c := c⁻¹) rfl a⟩

def matrix (a b c d : F) (h : a * d - b * c ≠ 0) : GL₂ :=
  GeneralLinearGroup.mkOfDetNeZero !![a,b;c,d] (by rw [det_fin_two_of]; exact h)

@[simp] theorem matrix_val (a b c d : F) (h : a * d - b * c ≠ 0) :
    (matrix a b c d h).val = !![a,b;c,d] := rfl

theorem matrix_pt {a b c d x y : F} {h : a * d - b * c ≠ 0}
    (he : (c * x + d) * y = a * x + b) : matrix a b c d h • pt x = pt y := by
  unfold pt
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨c * x + d, ?_⟩
  change (c * x + d) • ![y,1] = !![a,b;c,d] *ᵥ ![x,1]
  exact funext (Fin.forall_fin_two.mpr (by simp [mulVec, dotProduct, Fin.sum_univ_two, he]))

theorem matrix_infty {a b c d y : F} {h : a * d - b * c ≠ 0}
    (he : c * y = a) : matrix a b c d h • infinity = pt y := by
  unfold pt infinity
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  change c • ![y,1] = !![a,b;c,d] *ᵥ ![1,0]
  exact funext (Fin.forall_fin_two.mpr (by simp [mulVec, dotProduct, Fin.sum_univ_two, he]))

theorem matrix_zero {a b c : F} {h : a * 0 - b * c ≠ 0} :
    matrix a b c 0 h • pt (0 : F) = infinity := by
  unfold pt infinity
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨b, ?_⟩
  change b • ![1,0] = !![a,b;c,0] *ᵥ ![0,1]
  exact funext (Fin.forall_fin_two.mpr (by simp [mulVec, dotProduct, Fin.sum_univ_two]))

theorem affine (u b : F) (hu : u ≠ 0) :
    ∃ g : K, g • infinity = (infinity : A) ∧ ∀ x : F, g • pt x = pt (u ^ 2 * x + b) := by
  let M := matrix (u^2) b 0 1 (by simpa using pow_ne_zero 2 hu)
  obtain ⟨g, hg⟩ := realize M (by simp [M, det_fin_two_of, IsSquare.sq])
  refine ⟨g, ?_, fun x => by rw [hg]; exact matrix_pt (by simp)⟩
  rw [hg]
  unfold infinity
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨u^2, ?_⟩
  change (u^2) • ![1,0] = !![u^2,b;0,1] *ᵥ ![1,0]
  exact funext (Fin.forall_fin_two.mpr (by simp [mulVec, dotProduct, Fin.sum_univ_two]))

theorem stabilizer_affine {g : K} (hg : g • infinity = (infinity : A)) :
    ∃ u b : F, u ≠ 0 ∧ ∀ x : F, g • pt x = pt (u ^ 2 * x + b) := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective g
  rw [ProjectiveSpecialLinearGroup.smul_proj_mk] at hg
  unfold infinity at hg
  rw [smul_mk, mk_eq_mk_iff'] at hg
  obtain ⟨c, hc⟩ := hg
  change c • ![1,0] = k.val *ᵥ ![1,0] at hc
  have hz : k.val 1 0 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 1).symm
  have hd := k.property
  rw [det_fin_two, hz, mul_zero, sub_zero] at hd
  have hne : k.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  refine ⟨k.val 0 0, k.val 0 0 * k.val 0 1, hne, ?_⟩
  intro x
  rw [ProjectiveSpecialLinearGroup.smul_proj_mk]
  unfold pt
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨k.val 1 1, ?_⟩
  change k.val 1 1 • ![k.val 0 0 ^ 2 * x + k.val 0 0 * k.val 0 1,1] = k.val *ᵥ ![x,1]
  refine funext (Fin.forall_fin_two.mpr ?_)
  simp [mulVec, dotProduct, Fin.sum_univ_two, hz]
  calc
    _ = (k.val 0 0 * k.val 1 1) * (k.val 0 0 * x + k.val 0 1) := by ring
    _ = _ := by rw [hd, one_mul]

end

end Palomar.Projective
