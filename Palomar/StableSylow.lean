module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Order.Preorder.Finite

/-!
# Sylow subgroups stable under a fixed-point-free automorphism

The function sending x to x⁻¹ α(x) permutes every stable subgroup.
Sylow conjugacy then gives a unique stable Sylow subgroup. To see that
it contains every stable p-subgroup, take a maximal stable p-subgroup
and apply the existence assertion in its normalizer.
-/

@[expose] public section

namespace Palomar.Diagonal

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] (α : MulAut G) (hf : ∀ x, α x = x → x = 1)

include hf in
omit [Finite G] in
private theorem difference_injective : Function.Injective (fun x : G => x⁻¹ * α x) := by
  intro x y h
  change x⁻¹ * α x = y⁻¹ * α y at h
  apply mul_inv_eq_one.mp
  apply hf
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ← h, mul_inv_cancel_left]

omit [Finite G] in
private theorem transport_conjugate {p : ℕ} (P : Sylow p G) (g : G) :
    α • (g • P) = α g • (α • P) := by
  rw [Sylow.smul_def, Sylow.smul_def (g := α g), ← mul_smul, ← mul_smul]
  have he : α * MulAut.conj g = MulAut.conj (α g) * α := by
    ext x
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply,
      map_mul, map_mul, map_inv]
  rw [he]

variable (p : ℕ) [Fact (Nat.Prime p)]

include hf in
private theorem fixed_sylow_exists : ∃ P : Sylow p G, α • P = P := by
  let Q : Sylow p G := Classical.choice inferInstance
  obtain ⟨y,hy⟩ := MulAction.exists_smul_eq G (α • Q) Q
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (difference_injective α hf) y
  change x⁻¹ * α x = y at hx
  rw [← hx, mul_smul, inv_smul_eq_iff] at hy
  exact ⟨x • Q, (transport_conjugate α Q x).trans hy⟩

private def stableRestriction (N : Subgroup G) (hN : N.map α.toMonoidHom = N) :
    MulAut N := (α.subgroupMap N).trans (MulEquiv.subgroupCongr hN)

include hf in
omit [Finite G] in
private theorem stableRestriction_fixed (N : Subgroup G) (hN : N.map α.toMonoidHom = N)
    (x : N) (h : stableRestriction α N hN x = x) : x = 1 :=
  Subtype.ext (hf x (congrArg Subtype.val h))

include hf in
private theorem fixed_sylow_unique (P Q : Sylow p G) (hP : α • P = P) (hQ : α • Q = Q) :
    Q = P := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P Q
  let N := normalizer (P : Set G)
  have hm : g⁻¹ * α g ∈ N := by
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    rw [mul_smul, inv_smul_eq_iff, hg]
    rw [← hg, transport_conjugate, hP] at hQ
    exact hQ.trans hg
  have hN : N.map α.toMonoidHom = N := by
    have he : P.toSubgroup.map α.toMonoidHom = P.toSubgroup :=
      congrArg Sylow.toSubgroup hP
    change (normalizer (P.toSubgroup : Set G)).map _ = _
    rw [map_equiv_normalizer_eq, he]
    rfl
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective
    (difference_injective _ (stableRestriction_fixed α hf N hN)) (⟨_,hm⟩ : N)
  have hxg : x.val = g := difference_injective α hf (congrArg Subtype.val hx)
  have hgN : g ∈ N := hxg ▸ x.property
  exact hg.symm.trans (Sylow.smul_eq_iff_mem_normalizer.mpr hgN)

private theorem stable_map_eq (U : Subgroup G) (hu : ∀ x : G, x ∈ U → α x ∈ U) :
    U.map α.toMonoidHom = U := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (Subgroup.card_map_of_injective α.injective).ge
  rintro _ ⟨x,hx,rfl⟩
  exact hu x hx

include hf in
/-- Every stable p-subgroup lies in the unique Sylow p-subgroup preserved
by the automorphism. No assumption on the order of the automorphism is used. -/
theorem stable_sylow : ∃ P : Sylow p G, ∀ U : Subgroup G, IsPGroup p U →
    (∀ x : G, x ∈ U → α x ∈ U) → U ≤ P := by
  obtain ⟨P,hP⟩ := fixed_sylow_exists α hf p
  refine ⟨P, ?_⟩
  intro U hpU hU
  let S := {Q : Subgroup G | IsPGroup p Q ∧ ∀ x : G, x ∈ Q → α x ∈ Q}
  obtain ⟨Q,hUQ,hmax⟩ := S.toFinite.exists_le_maximal (show U ∈ S from ⟨hpU,hU⟩)
  have hpQ : IsPGroup p Q := hmax.prop.1
  have hQ : Q.map α.toMonoidHom = Q := stable_map_eq α Q hmax.prop.2
  let N := normalizer (Q : Set G)
  have hN : N.map α.toMonoidHom = N := by
    unfold N
    rw [map_equiv_normalizer_eq, hQ]
  -- In the normalizer every Sylow subgroup contains Q.
  let β := stableRestriction α N hN
  obtain ⟨V,hV⟩ := fixed_sylow_exists β (stableRestriction_fixed α hf N hN) p
  have hn : (Q.subgroupOf N).Normal := normal_in_normalizer
  have hQN : IsPGroup p (Q.subgroupOf N) := hpQ.comap_subtype
  have hsub : Q.subgroupOf N ≤ V := hQN.le_sylow_of_normal V
  let R := V.toSubgroup.map N.subtype
  have hQR : Q ≤ R :=
    (map_subgroupOf_eq_of_le (show Q ≤ N from le_normalizer)).ge.trans (map_mono hsub)
  have hR : R ∈ S := by
    refine ⟨V.isPGroup.map N.subtype, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hv : β x ∈ β • V := ⟨x,hx,rfl⟩
    rw [hV] at hv
    exact ⟨β x,hv,rfl⟩
  have hRQ : R ≤ Q := hmax.le_of_ge hR hQR
  have he : Q.subgroupOf N = V.toSubgroup := by
    refine le_antisymm hsub ?_
    intro x hx
    exact hRQ (show N.subtype x ∈ R from ⟨x,hx,rfl⟩)
  -- The index in the normalizer is congruent to the ambient index modulo p.
  obtain ⟨n,hn'⟩ := hpQ.exists_card_eq
  have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient hn'
  change (Q.subgroupOf N).index ≡ Q.index [MOD p] at hmod
  rw [he] at hmod
  have hind : ¬p ∣ Q.index := fun hd =>
    V.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (hmod.trans hd.modEq_zero_nat))
  let P' := hpQ.toSylow hind
  have hP' : α • P' = P' := Sylow.ext hQ
  rw [← fixed_sylow_unique α hf p P P' hP hP']
  exact hUQ

end Palomar.Diagonal
