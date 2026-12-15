module

public import Palomar.BlocksShearConjugate

/-!
# Intrinsic recognition of projective transvections

In the defining characteristic, the union of the centers of Sylow
subgroups is precisely the set of transvections, including the identity.
For a Sylow subgroup fixing a nonzero vector, all transvections in that
direction belong to it by maximality. Its center therefore consists of
transvections. Conjugacy and the nontrivial center theorem give the converse.
-/

@[expose] public section

open Module MulAction Subgroup

namespace Palomar.Shear

def SylowCentral {G : Type*} [Group G] (p : ℕ) (x : G) : Prop :=
  ∃ P : Sylow p G, x ∈ P ∧ ∀ y ∈ P, Commute x y

theorem SylowCentral.map {G H : Type*} [Group G] [Group H] [Finite G]
    {p : ℕ} [Fact (Nat.Prime p)] {x : G} (h : SylowCentral p x) {f : G →* H}
    (hf : Function.Surjective f) : SylowCentral p (f x) := by
  obtain ⟨P, hx, hc⟩ := h
  refine ⟨P.mapSurjective hf, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hc y hy).map f

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

local notation "S" => SpecialLinearGroup F V
local notation "PS" => PSL F V
local notation "p" => ringChar F

noncomputable def proj : S →* PS := QuotientGroup.mk' _

theorem proj_surjective : Function.Surjective (proj (F := F) (V := V)) :=
  QuotientGroup.mk'_surjective _

def IsProjectiveTransvection (x : PS) : Prop :=
  ∃ y : S, proj y = x ∧ IsTransvection y

variable [Finite F] [Module.Finite F V] [Nontrivial V]

scoped instance finiteSL (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Module.Finite F V] : Finite (SpecialLinearGroup F V) := by
  let := Module.finite_of_finite F (M := V)
  exact Finite.of_injective (fun x : SpecialLinearGroup F V => (fun v : V => x • v))
    (fun _ _ he => ext (congrFun he))

theorem sylow_vector (P : Sylow p S) : ∃ u : V, u ≠ 0 ∧ ∀ g ∈ P, g • u = u := by
  let := Fintype.ofFinite F
  let := Module.finite_of_finite F (M := V)
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F _⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hd : p ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hn]
    exact (dvd_pow_self _ n.ne_zero).trans (dvd_pow_self _ finrank_pos.ne')
  have hzero : (0 : V) ∈ fixedPoints (P : Subgroup S) V :=
    mem_fixedPoints.mpr (fun x => smul_zero (x.val : S))
  obtain ⟨u, hu, hu'⟩ := P.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hzero
  exact ⟨u, hu'.symm, fun g hg => mem_fixedPoints.mp hu (⟨g, hg⟩ : (P : Subgroup S))⟩

theorem sylow_trans {x : S} (hx : SylowCentral p x) : IsTransvection x := by
  obtain ⟨P, hx, hc⟩ := hx
  obtain ⟨u, hu, hfix⟩ := sylow_vector P
  exact trans_of_centralizing hu (hfix x hx) fun z hz => hc z (centerGroup_le_sylow hfix hz)

theorem trans_sylow {x : S} (hx : IsTransvection x) : SylowCentral p x := by
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F _⟩
  obtain ⟨u, f, hfu, rfl⟩ := hx
  obtain ⟨P, hp⟩ := (centerGroup_p F u).exists_le_sylow
  have ht : trans hfu ∈ P := hp (show trans hfu ∈ centerGroup F u from ⟨f,hfu,rfl⟩)
  by_cases h : trans hfu = 1
  · exact ⟨P, ht, fun _ _ => by rw [h]; exact Commute.one_left _⟩
  have : Nontrivial (P : Subgroup S) :=
    ⟨⟨⟨trans hfu, ht⟩, 1, fun he => h (congrArg Subtype.val he)⟩⟩
  have := P.isPGroup.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center (P : Subgroup S))
  have hne : (z.val : S) ≠ 1 := fun he => hz (Subtype.ext (Subtype.ext he))
  have hcen : SylowCentral p (z.val : S) := by
    refine ⟨P, z.val.2, ?_⟩
    intro y hy
    exact congrArg Subtype.val (mem_center_iff.mp z.2 (⟨y,hy⟩ : (P : Subgroup S))).symm
  obtain ⟨v, g, hgv, he⟩ := sylow_trans hcen
  rw [he] at hcen hne
  rw [trans_eq_one, not_or] at h
  rw [ne_eq, trans_eq_one, not_or] at hne
  obtain ⟨e, he'⟩ := trans_congr hne.1 h.1 hne.2 h.2 hgv hfu
  let a := SpecialLinearGroup.congr_linearEquiv e
  rw [← he']
  exact hcen.map (f := a.toMonoidHom) a.surjective

theorem proj_inj_sylow (P : Sylow p S) :
    Set.InjOn proj (P : Set S) := by
  obtain ⟨u, hu, hfix⟩ := sylow_vector P
  intro x hx y hy he
  have hm : x⁻¹ * y ∈ center S := QuotientGroup.eq.mp he
  obtain ⟨r, _, hr⟩ := SpecialLinearGroup.mem_center_iff.mp hm
  have hscalar (v : V) : (x⁻¹ * y) • v = r • v := LinearMap.congr_fun hr v
  have h1 : r = 1 := smul_left_injective F hu
    (by change r • u = (1 : F) • u; rw [← hscalar, mul_smul, hfix y hy, inv_smul_eq_iff.mpr (hfix x hx).symm, one_smul])
  exact inv_mul_eq_one.mp (ext fun v => by rw [hscalar, h1, one_smul, one_smul])

theorem projective_iff {x : PS} :
    IsProjectiveTransvection x ↔ SylowCentral p x := by
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F _⟩
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact (trans_sylow hy).map proj_surjective
  · rintro ⟨P, hx, hc⟩
    obtain ⟨T, rfl⟩ := Sylow.mapSurjective_surjective (proj_surjective (F := F) (V := V)) p P
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, rfl, sylow_trans ⟨T, hy, ?_⟩⟩
    intro z hz
    apply proj_inj_sylow T (mul_mem hy hz) (mul_mem hz hy)
    rw [map_mul, map_mul]
    exact (hc (proj z) ⟨z,hz,rfl⟩).eq

theorem IsProjectiveTransvection.aut {x : PS} (hx : IsProjectiveTransvection x)
    (a : MulAut PS) : IsProjectiveTransvection (a x) := by
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F _⟩
  exact projective_iff.mpr ((projective_iff.mp hx).map (f := a.toMonoidHom) a.surjective)

end Palomar.Shear
