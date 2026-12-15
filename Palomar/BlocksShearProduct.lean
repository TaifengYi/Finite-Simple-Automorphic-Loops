module

public import Palomar.BlocksShearIntrinsic
public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Recovering incidence from products of projective transvections

Two nonidentity transvections commute and have transvection product
precisely when they have the same center or the same axis. The criterion
is intrinsic to the projective group.
-/

@[expose] public section

open Module MulAction Subgroup Projectivization
open scoped LinearAlgebra.Projectivization

namespace Palomar.Shear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {u v : V} {f g : Dual F V}

local notation "S" => SpecialLinearGroup F V
local notation "PS" => PSL F V
local notation "p" => ringChar F

section

variable [Finite F] [Module.Finite F V] [Nontrivial V]

theorem proj_inj_p {x y : S} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (he : proj x = proj y) : x = y := by
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F _⟩
  let z := x⁻¹ * y
  have hcen : z ∈ center S := QuotientGroup.eq.mp he
  have hc : Commute x z := mem_center_iff.mp hcen x
  have hz : z ^ p = 1 := by
    have h := hc.mul_pow p
    rw [show x*z = y from mul_inv_cancel_left _ _, hx, hy, one_mul] at h
    exact h.symm
  apply inv_mul_eq_one.mp
  by_contra hne
  have hpg : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, orderOf_eq_prime hz hne, pow_one])
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have hproj : proj z = proj (1 : S) := by
    unfold z
    rw [map_mul, map_inv, he, inv_mul_cancel, map_one]
  exact hne (proj_inj_sylow P (hP (mem_zpowers _)) (one_mem _) hproj)

theorem proj_commute {x y : S} (hy : y ^ p = 1) (hc : Commute (proj x) (proj y)) :
    Commute x y := by
  change x*y = y*x
  apply mul_inv_eq_iff_eq_mul.mp
  apply proj_inj_p _ hy
  · rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul.mpr hc.eq]
  · rw [← MulAut.conj_apply, ← map_pow, hy, map_one]

theorem proj_trans_ne (hu : u ≠ 0) (hf : f ≠ 0) (h : f u = 0) :
    proj (trans h) ≠ 1 := by
  intro he
  have he' := proj_inj_p (trans_pow_char h) (one_pow p) (he.trans (map_one proj).symm)
  exact (not_or.mpr ⟨hu, hf⟩) ((trans_eq_one h).mp he')

end

theorem trans_mul_common_axis (hu : f u = 0) (hv : f v = 0) :
    trans hu * trans hv = trans (show f (u+v) = 0 by simp [hu, hv]) := by
  apply ext
  intro x
  rw [mul_smul, trans_smul, trans_smul, trans_smul, map_add, map_smul, hv,
    smul_zero, add_zero, smul_add, add_assoc, add_comm (f x • v)]

theorem independent_vector (hg : g ≠ 0) (hne : ¬ ∃ c : F, c • g = f) :
    ∃ x : V, f x = 1 ∧ g x = 0 := by
  obtain ⟨b, hb⟩ := LinearMap.surjective_of_ne_zero hg 1
  have h : f - f b • g ≠ 0 := fun he => hne ⟨f b, (sub_eq_zero.mp he).symm⟩
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_ne_zero h 1
  refine ⟨a - g a • b, ?_, by simp [hb]⟩
  simpa [mul_comm] using ha

theorem same_point_of_common {w : V} (hu : u ≠ 0) (hv : v ≠ 0) {a b : F}
    (he : a • w = u) (he' : b • w = v) :
    Projectivization.mk F u hu = Projectivization.mk F v hv := by
  have hb : b ≠ 0 := fun h => hv (by rw [← he', h, zero_smul])
  exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨a/b, by rw [← he', smul_smul, div_mul_cancel₀ _ hb, he]⟩

theorem common_of_product (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f u = 0) (h' : g v = 0) (hc : Commute (trans h) (trans h'))
    (ht : IsTransvection (trans h * trans h')) :
    Projectivization.mk F u hu = Projectivization.mk F v hv ∨
      Projectivization.mk F f hf = Projectivization.mk F g hg := by
  by_cases he : Projectivization.mk F f hf = Projectivization.mk F g hg
  · exact Or.inr he
  left
  obtain ⟨x, hfx, hgx⟩ := independent_vector hg (mt (mk_eq_mk_iff' F f g hf hg).mpr he)
  obtain ⟨y, hgy, hfy⟩ := independent_vector hf (mt (mk_eq_mk_iff' F g f hg hf).mpr (Ne.symm he))
  obtain ⟨w, l, hl, he'⟩ := ht
  have h1 : l x • w = u := by
    have hxx := congrArg (fun z : S => z • x) he'.symm
    rw [mul_smul, trans_smul h', hgx, zero_smul, add_zero, trans_smul h, hfx,
      one_smul, trans_smul hl] at hxx
    exact add_left_cancel hxx
  have h2 : l y • w = v := by
    have hyy := congrArg (fun z : S => z • y) (he'.symm.trans hc.eq)
    rw [mul_smul, trans_smul h, hfy, zero_smul, add_zero, trans_smul h', hgy,
      one_smul, trans_smul hl] at hyy
    exact add_left_cancel hyy
  exact same_point_of_common hu hv h1 h2

theorem product_common (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f u = 0) (h' : g v = 0)
    (he : Projectivization.mk F u hu = Projectivization.mk F v hv ∨
      Projectivization.mk F f hf = Projectivization.mk F g hg) :
    Commute (trans h) (trans h') ∧ IsTransvection (trans h * trans h') := by
  rcases he with he | he
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp he
    have hl : (c • f) v = 0 := by rw [LinearMap.smul_apply, ← map_smul f, hc, h]
    have heq : trans h = trans hl := ext fun x => by
      rw [trans_smul, trans_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_smul, hc]
    rw [heq]
    refine ⟨?_, ⟨v, c • f + g, by simp [hl,h'], trans_add hl h'⟩⟩
    change trans hl * trans h' = trans h' * trans hl
    rw [trans_add, trans_add]
    exact ext fun x => by rw [trans_smul, trans_smul, add_comm g]
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp he
    have hl : g (c • u) = 0 := by rw [map_smul, ← LinearMap.smul_apply, hc, h]
    have heq : trans h = trans hl := ext fun x => by
      rw [trans_smul, trans_smul, ← hc, LinearMap.smul_apply, smul_eq_mul, mul_comm, smul_smul]
    rw [heq]
    refine ⟨?_, ⟨c • u + v, g, by simp [hl,h'], trans_mul_common_axis hl h'⟩⟩
    change trans hl * trans h' = trans h' * trans hl
    rw [trans_mul_common_axis, trans_mul_common_axis]
    exact ext fun x => by rw [trans_smul, trans_smul, add_comm v]

theorem projective_product [Finite F] [Module.Finite F V] [Nontrivial V]
    (hu : u ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (h : f u = 0) (h' : g v = 0) :
    (Commute (proj (trans h)) (proj (trans h')) ∧
      IsProjectiveTransvection (proj (trans h) * proj (trans h'))) ↔
    Projectivization.mk F u hu = Projectivization.mk F v hv ∨
      Projectivization.mk F f hf = Projectivization.mk F g hg := by
  constructor
  · rintro ⟨hc, z, hz, w, l, hl, rfl⟩
    have hc' := proj_commute (trans_pow_char h') hc
    have hp : (trans h * trans h')^p = 1 := by
      rw [hc'.mul_pow, trans_pow_char, trans_pow_char, mul_one]
    rw [← map_mul] at hz
    have he := proj_inj_p (trans_pow_char hl) hp hz
    exact common_of_product hu hv hf hg h h' hc' ⟨w, l, hl, he.symm⟩
  · intro he
    obtain ⟨hc, ht⟩ := product_common hu hv hf hg h h' he
    exact ⟨hc.map proj, ⟨_, map_mul _ _ _, ht⟩⟩

end Palomar.Shear
