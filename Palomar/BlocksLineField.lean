module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Two-variable norms over a finite field

A binary diagonal quadratic form with nonzero coefficients represents
every field element. Applied over the fixed subfield of a nontrivial
involution, this gives the norm rescaling in §3.2 in characteristic
two as well.
-/

@[expose] public section

namespace Palomar.Projective

variable {F : Type*} [Field F] [Finite F]

private theorem square_count (F : Type*) [Field F] [Finite F] :
    Nat.card F < 2 * (Set.range fun x : F => x^2).ncard := by
  classical
  let S := Set.range fun x : F => x^2
  choose r hr using fun s : S => show ∃ x : F, x^2 = s.val from s.property
  let f (t : S × Bool) : Option F :=
    if t.2 then some (r t.1) else if r t.1 = 0 then none else some (-r t.1)
  have hf : Function.Surjective f := by
    rintro (_ | x)
    · let s : S := ⟨0^2, 0, rfl⟩
      have he : r s = 0 := sq_eq_zero_iff.mp ((hr s).trans (by simp [s]))
      exact ⟨(s, false), by simp [f, he]⟩
    · let s : S := ⟨x^2, x, rfl⟩
      by_cases h : r s = x
      · exact ⟨(s, true), by simp [f, h]⟩
      have he : r s = -x := (sq_eq_sq_iff_eq_or_eq_neg.mp (hr s)).resolve_left h
      have hx : x ≠ 0 := fun e => h (by rw [he, e, neg_zero])
      exact ⟨(s, false), by simp [f, he, hx]⟩
  have h := Nat.card_le_card_of_surjective f hf
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card (α := Option F), Fintype.card_option, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_coe_set_eq] at h
  change Nat.card F < 2 * S.ncard
  omega

theorem binary_form (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : F, a * x^2 + b * y^2 = c := by
  let S := Set.range fun x : F => x^2
  let T := (fun x => a * x) '' S
  let U := (fun y => c - b * y) '' S
  have ht : T.ncard = S.ncard := Set.ncard_image_of_injective S
    (fun _ _ h => mul_left_cancel₀ ha h)
  have hu : U.ncard = S.ncard := Set.ncard_image_of_injective S
    (fun _ _ h => mul_left_cancel₀ hb (sub_right_injective h))
  have hi : 0 < (T ∩ U).ncard := by
    have hs := Set.ncard_inter_add_ncard_union T U
    have hle := Set.ncard_le_card (T ∪ U)
    have hlt : Nat.card F < 2 * S.ncard := square_count F
    omega
  obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, ⟨_, ⟨y, rfl⟩, he⟩⟩ :=
    (Set.ncard_pos (T ∩ U).toFinite).mp hi
  exact ⟨x, y, eq_sub_iff_add_eq.mp he.symm⟩

theorem norm_exists (σ : F →+* F) (hσ : Function.Involutive σ)
    {z : F} (hz : σ z ≠ z) {t : F} (ht : σ t = t) :
    ∃ x : F, x * σ x = t := by
  let E := σ.eqLocusField (RingHom.id F)
  let d := z - σ z
  have hd : d ≠ 0 := sub_ne_zero.mpr hz.symm
  have hd' : σ d = -d := by rw [show d = z - σ z from rfl, map_sub, hσ z, neg_sub]
  let b : E := ⟨-(d^2), show σ (-(d^2)) = -(d^2) by rw [map_neg, map_pow, hd', neg_sq]⟩
  have hb : b ≠ 0 := fun he => (neg_ne_zero.mpr (pow_ne_zero 2 hd)) (congrArg Subtype.val he)
  obtain ⟨u, v, huv⟩ := binary_form 1 b (⟨t, ht⟩ : E) one_ne_zero hb
  have hu : σ (u : F) = u := u.2
  have hv : σ (v : F) = v := v.2
  refine ⟨(u : F) + v * d, ?_⟩
  rw [map_add, map_mul, hu, hv, hd']
  calc
    _ = 1 * (u : F)^2 + (-(d^2)) * (v : F)^2 := by ring
    _ = _ := congrArg Subtype.val huv

omit [Finite F] in
theorem nonsquare_mul [Fintype F] {x y : F} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  classical
  have hx' : x ≠ 0 := fun h => hx (h.symm ▸ IsSquare.zero)
  have hy' : y ≠ 0 := fun h => hy (h.symm ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hx' hy'), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  decide

end Palomar.Projective
