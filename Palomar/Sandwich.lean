module

public import Palomar.LineAction
import Mathlib.Tactic.Group

/-!
# Involutory translations and their conjugates by squares

Suppose `u = L_x` has square one, and put `t = L_y`. The consecutive
conjugates of `u` by powers of `t` commute since their product is a line
involution. We prove that conjugates two steps apart also commute, using
the commutator of the translations at `y ⋆ x` and `y ⋆ (t² x)`.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

section Group

variable {G : Type*} [Group G]

private theorem drop_common_right {a b c : G} (ha : Commute c a) (hb : Commute c b) :
    ⁅a * c, b * c⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc c b, hb.eq, mul_assoc b, mul_inv_cancel_left,
    ← mul_assoc c, ← mul_assoc, ha.inv_right.eq]
  group

private theorem square_of_triple {u v z : G}
    (hu : u * u = 1) (hv : v * v = 1) (hz : z * z = 1)
    (huv : Commute u v) (h : Commute (v * u) z) : (u * z * v)⁻¹ = u * z * v := by
  rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_right hu,
    inv_eq_of_mul_eq_one_right hv, inv_eq_of_mul_eq_one_right hz]
  have k := h.eq
  rw [huv.symm.eq] at k
  change v * (z * u) = _
  calc
    _ = v * z * u := (mul_assoc _ _ _).symm
    _ = v * (z * (u * v)) * v := by simp only [mul_assoc, hv, _root_.mul_one]
    _ = v * (u * v * z) * v := by rw [k]
    _ = _ := by rw [huv.eq]; simp only [← mul_assoc, hv, _root_.one_mul]

private theorem two_apart {t u : G}
    (hu : u * u = 1)
    (h1 : Commute u ((MulAut.conj t⁻¹) u))
    (h2 : Commute (u * ((MulAut.conj t⁻¹) u)) ((MulAut.conj t) ((MulAut.conj t) u)))
    (h3 : ⁅t * u, t * ((MulAut.conj t) ((MulAut.conj t) u))⁆ ^ 2 = 1) :
    Commute u ((MulAut.conj t) ((MulAut.conj t) u)) := by
  let f := MulAut.conj t
  let v := f u
  let w := f v
  let z := f w
  have hv : v * v = 1 := by rw [show v = f u from rfl, ← map_mul, hu, map_one]
  have hw : w * w = 1 := by rw [show w = f v from rfl, ← map_mul, hv, map_one]
  have hz : z * z = 1 := by rw [show z = f w from rfl, ← map_mul, hw, map_one]
  have hf : f ((MulAut.conj t⁻¹) u) = u := by
    simp only [f, MulAut.conj_apply, _root_.inv_inv, mul_assoc, mul_inv_cancel,
      _root_.mul_one, mul_inv_cancel_left]
  have huv : Commute u v := by
    simpa only [hf] using h1.symm.map f
  have hvw : Commute v w := huv.map f
  have hwz : Commute w z := hvw.map f
  have hvuz : Commute (v * u) z := by
    simpa only [map_mul, hf] using h2.map f
  have he : (MulAut.conj t⁻¹) ⁅t * u, t * w⁆ = u * z * v * w := by
    change _ = u * f w * f u * w
    rw [MulAut.conj_apply, commutatorElement_def, mul_inv_rev, mul_inv_rev,
      inv_eq_of_mul_eq_one_right hu, inv_eq_of_mul_eq_one_right hw]
    simp only [f, MulAut.conj_apply]
    group
  have hs : (u * z * v * w) ^ 2 = 1 := by
    rw [← he, ← map_pow, h3, map_one]
  rw [sq, ← eq_inv_iff_mul_eq_one, mul_inv_rev, square_of_triple hu hv hz huv hvuz,
    inv_eq_of_mul_eq_one_right hw] at hs
  change u * w = w * u
  apply mul_right_cancel (b := z * v)
  rw [mul_assoc u w, ← mul_assoc w, hwz.eq, mul_assoc z, ← hvw.eq]
  simpa only [mul_assoc] using hs

end Group

variable {Q : Type*} (L : Loop Q)

local infixl:70 " ⋆ " => L.mul
local infixl:68 " ◇ " => L.diamond
local notation "P" => L.line
local notation "T" => L.left
local notation "A" => L.leftInner

theorem leftInner_fixes_second {x : Q} (hx : T x * T x = 1) (y : Q) (hc : L.Commutative)
    (ht : ∀ x : Q, L.mul x x = L.e) : A y x x = x := by
  rw [leftInner_apply, L.ldiv_eq_iff, ht, L.mul_one, hc (y ⋆ x) x, hc y x]
  exact (show x ⋆ (x ⋆ y) = y from Equiv.congr_fun hx y).symm

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

include ha ht

theorem line_of_left_sq' {x : Q} (hx : T x * T x = 1) (y : Q) :
    (T y)⁻¹ * T x * T y = T x * P x y := by
  have hi : P x y ∈ L.inn := L.mem_inn.mpr ⟨L.line_mem x y, L.line_base x y⟩
  have h := L.line_conj ha ht hi x (x ◇ y)
  rw [L.line_diamond ha ht, L.line_fixed_left ha ht hx, ← L.line_move ha ht,
    mul_inv_cancel_right] at h
  rw [L.line_of_left_sq ha ht hx, ← h]

theorem line_fixes_square_image {x : Q} (hx : T x * T x = 1) (y : Q) :
    P x y (y ⋆ (y ⋆ x)) = y ⋆ (y ⋆ x) := by
  have h : P x y (x ⋆ y) = x ◇ y := by
    rw [← L.line_diamond ha ht x y, L.line_involutive ha ht]
  have h1 : P x y y = x ◇ (x ⋆ y) := by
    rw [← L.line_diamond ha ht, L.map_diamond (L.line_aut ha _ _),
      L.line_fixed_left ha ht hx, L.diamond_involutive ha ht]
  have h2 : y ⋆ (y ⋆ x) = y ◇ (x ⋆ y) := by
    rw [L.mul_diamond_squares ha ht x y, show x ⋆ (x ⋆ y) = y from Equiv.congr_fun hx y,
      L.diamond_involutive ha ht]
  rw [h2, L.map_diamond (L.line_aut ha _ _), h, h1,
    L.diamond_comm ha ht x (x ⋆ y), L.diamond_assoc ha ht]
  simp only [L.diamond_involutive ha ht, L.diamond_comm ha ht (x ⋆ y) y]

omit ha ht in
theorem leftInner_conj_by_aut {g : Perm Q} (hg : L.IsAut g) (x y : Q) :
    g * A x y * g⁻¹ = A (g x) (g y) := by
  rw [leftInner, ← MulAut.conj_apply, map_mul, map_mul, map_inv]
  simp only [MulAut.conj_apply, hg.conj_left, hg x y, leftInner]

omit ha in
theorem square_base (y : Q) : (T y * T y) L.e = L.e := by simp [ht]

theorem square_isAut (y : Q) : L.IsAut (T y * T y) :=
  ha _ (L.mlt.mul_mem (L.left_mem _) (L.left_mem _)) (L.square_base ht y)

omit ha ht in
theorem left_prod_inner_inv (x y : Q) : T x * T y * (A x y)⁻¹ = T (x ⋆ y) := by
  rw [leftInner, mul_inv_rev, _root_.inv_inv, ← mul_assoc, mul_inv_cancel, _root_.one_mul]

theorem left_commute_square_image {x : Q} (hx : T x * T x = 1) (y : Q) :
    Commute (T x) (T (y ⋆ (y ⋆ x))) := by
  let z := y ⋆ (y ⋆ x)
  let t := T y
  let u := T x
  let B := A y x
  have hB : L.IsAut B := L.leftInner_aut ha y x
  have hBt : Commute B t :=
    L.commute_left_of_fixed hB (L.leftInner_fixes ha y x)
  have hBu : Commute B u := L.commute_left_of_fixed hB
    (L.leftInner_fixes_second hx y (L.commutative_of_exponent_two ha ht) ht)
  have hBz : Commute B (T z) := L.commute_left_of_fixed hB (by
    change B (t (t x)) = t (t x)
    rw [← Perm.mul_apply t t, ← Perm.mul_apply, (hBt.mul_right hBt).eq, Perm.mul_apply,
      Perm.mul_apply]
    exact congrArg (fun a => t (t a)) (L.leftInner_fixes_second hx y
      (L.commutative_of_exponent_two ha ht) ht))
  have hty : (t * t) y = y := by
    change y ⋆ (y ⋆ y) = y
    rw [ht, L.mul_one]
  have hA : B = A y z := by
    have h := L.leftInner_conj_by_aut (L.square_isAut ha ht y) y x
    rw [hty, (hBt.mul_right hBt).symm.mul_inv_cancel] at h
    exact h
  have hz : T z = MulAut.conj t (MulAut.conj t u) := by
    change T ((t * t) x) = _
    rw [← (L.square_isAut ha ht y).conj_left, MulAut.conj_apply, MulAut.conj_apply]
    simp only [t, u, mul_inv_rev, mul_assoc]
  have hp : MulAut.conj t⁻¹ u = u * P x y := by
    rw [MulAut.conj_apply, _root_.inv_inv]
    exact L.line_of_left_sq' ha ht hx y
  have hu : Commute u (P x y) :=
    (L.commute_left_of_fixed (L.line_aut ha _ _) (L.line_fixed_left ha ht hx y)).symm
  change Commute u (T z)
  rw [hz]
  apply two_apart hx
  · rw [hp]
    exact (Commute.refl u).mul_right hu
  · rw [hp, ← mul_assoc, hx, _root_.one_mul, ← hz]
    exact L.commute_left_of_fixed (L.line_aut ha _ _) (L.line_fixes_square_image ha ht hx y)
  · rw [← hz, ← drop_common_right (hBt.mul_right hBu).inv_left
      (hBt.mul_right hBz).inv_left]
    have h : t * u * B⁻¹ = T (y ⋆ x) := L.left_prod_inner_inv y x
    rw [h, hA, L.left_prod_inner_inv]
    exact L.left_commutator_sq ha ht _ _

omit ha ht in
/-- A common fixed point for the inner mappings with fixed first argument
is the same as commutation of the corresponding left translations. -/
theorem leftInner_fixes_of_commute {a z : Q} (h : Commute (T a) (T z)) (y : Q)
    (hc : L.Commutative) : A a y z = z := by
  rw [leftInner_apply, L.ldiv_eq_iff, hc y z, hc (a ⋆ y) z]
  exact Equiv.congr_fun h.eq y

theorem leftInner_fixes_square_image {x : Q} (hx : T x * T x = 1) (y z : Q) :
    A x z (y ⋆ (y ⋆ x)) = y ⋆ (y ⋆ x) :=
  L.leftInner_fixes_of_commute (L.left_commute_square_image ha ht hx y) z
    (L.commutative_of_exponent_two ha ht)

end Palomar.Loop
