module

public import Palomar.InnerEven
public import Palomar.InnerPolar
public import Palomar.FixedCosets
import Mathlib.Tactic.Group

/-!
# The difference of a shift has odd order

The key point is that if the difference has even order, its half turn is
again an involution label product. Baer–Suzuki yields a nontrivial odd
rotation at that point. The square commutation identity forces the original
label product to centralize this rotation. The equality of the two sets of
inverted elements then makes it invert the rotation as well.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup

namespace Rotation

variable {G : Type*} [Group G]

theorem odd_commutes_of_square {a u : G} (ho : Odd (orderOf u)) (h : Commute a (u^2)) :
    Commute a u := by
  obtain ⟨j,hj⟩ := ho.exists_bit1
  have he : (u^2)^(j+1) = u := by
    rw [← pow_mul, show 2*(j+1)=orderOf u+1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  exact he ▸ h.pow_right (j+1)

/-- Odd rotations at v centralize t if t commutes with v and v centralizes
all the square displacements at t. -/
theorem commute_from_square {t v s u : G} (ht : t*t=1) (_hv : v*v=1) (hs : s*s=1)
    (hc : Commute t v) (hq : Commute v ((s*t)^2)) (he : u = s * v)
    (ho : Odd (orderOf u)) : Commute t u := by
  have h₁ : Commute v (s*t*s) := by
    have h := hq.mul_right hc.symm
    rwa [sq, mul_assoc (s*t), mul_assoc s t t, ht, mul_one] at h
  have h₂ : Commute t (s*v*s) := by
    simpa only [inv_eq_of_mul_eq_one_right hs, mul_assoc, hs, one_mul, mul_one,
      ← mul_assoc s s] using h₁.symm.conj s
  apply odd_commutes_of_square ho
  rw [he, sq, ← mul_assoc]
  exact h₂.mul_right hc

/-- Conjugate elements in a finite group which invert nested sets of odd
elements invert the very same odd elements. -/
theorem inverted_reverse [Finite G] {t r : G}
    (hc : IsConj t r)
    (hs : ∀ u : G, Odd (orderOf u) → t * u * t⁻¹ = u⁻¹ → r * u * r⁻¹ = u⁻¹)
    {u : G} (ho : Odd (orderOf u)) (hr : r * u * r⁻¹ = u⁻¹) :
    t * u * t⁻¹ = u⁻¹ := by
  classical
  let W (x : G) := {u : G | Odd (orderOf u) ∧ x * u * x⁻¹ = u⁻¹}
  have hsub : W t ⊆ W r := fun w hw => ⟨hw.1, hs w hw.1 hw.2⟩
  have hcard : Nat.card (W t) = Nat.card (W r) := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    let e := MulAut.conj g
    refine Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro x
    change (Odd (orderOf x) ∧ t*x*t⁻¹=x⁻¹) ↔
      (Odd (orderOf (e x)) ∧ e t * e x * (e t)⁻¹ = (e x)⁻¹)
    rw [MulEquiv.orderOf_eq, ← map_inv, ← map_mul, ← map_mul, ← map_inv, e.injective.eq_iff]
  have h : W r ⊆ W t := by
    let i : W t → W r := Set.inclusion hsub
    have hi : Function.Injective i := Set.inclusion_injective hsub
    intro x hx
    obtain ⟨y, he⟩ := (hi.bijective_of_nat_card_le hcard.symm.le).2 ⟨x,hx⟩
    have hy : y.val = x := congrArg Subtype.val he
    rw [← hy]
    exact y.property
  exact (h (show u ∈ W r from ⟨ho,hr⟩)).2

theorem dihedral_conj {t k : G} (_ht : t*t=1) (hi : t*k*t⁻¹ = k⁻¹)
    (hc : IsConj t (t*k)) (n : ℕ) : IsConj t (t * k^n) := by
  have step (i : ℕ) (h : IsConj t (t*k^i)) : IsConj t (t*k^(i+2)) := by
    apply h.trans
    refine isConj_iff.mpr ⟨k⁻¹, ?_⟩
    rw [inv_inv, ← mul_assoc, ← mul_inv_eq_iff_eq_mul.mp hi, mul_assoc t,
      ← pow_succ', mul_assoc t, ← pow_succ]
  induction n using Nat.twoStepInduction with
  | zero => simpa using IsConj.refl t
  | one => simpa using hc
  | more i h _ => exact step i h

/-- An even-order element would give an involution v commuting with t and
centralizing all odd rotations inverted by t. The additional hypothesis
provides a witness that such an involution cannot exist. -/
theorem odd_of_rotation_test [Finite G] {t k : G} (ht : t*t=1)
    (hki : t*k*t⁻¹ = k⁻¹) (hconj : IsConj t (t*k))
    (hcentral : ∀ u, Odd (orderOf u) → t*u*t⁻¹=u⁻¹ → Commute k u)
    (hw : ∀ n : ℕ, k^n*k^n=1 → k^n ≠ 1 → Commute t (k^n) →
      IsConj t (t*k^n) →
        ∃ w, Odd (orderOf w) ∧ w ≠ 1 ∧ k^n*w*(k^n)⁻¹=w⁻¹ ∧ Commute t w) :
    Odd (orderOf k) := by
  by_contra h
  let n := orderOf k / 2
  let v := k ^ n
  have ho : orderOf v = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne'
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))
  have hv : v*v=1 := by rw [← sq, ← ho, pow_orderOf_eq_one]
  have hn : v ≠ 1 := by
    intro hv1
    rw [hv1, orderOf_one] at ho
    contradiction
  have hc : Commute t v := by
    apply mul_inv_eq_iff_eq_mul.mp
    change (MulAut.conj t) (k^n) = _
    rw [map_pow, show MulAut.conj t k = k⁻¹ from hki, inv_pow]
    exact inv_eq_of_mul_eq_one_right hv
  have ht' : IsConj t (t*v) := dihedral_conj ht hki hconj n
  obtain ⟨w, how, hne, hwi, hwc⟩ := hw n hv hn hc ht'
  have hi : (t*v)*w*(t*v)⁻¹ = w⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc v, ← mul_assoc (v * _), hwi, ← mul_assoc]
    exact hwc.inv_right.mul_inv_cancel
  have hw' : t*w*t⁻¹=w⁻¹ := by
    apply inverted_reverse ht' _ how hi
    intro u hu hu'
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc v, ← mul_assoc (v * _),
      ((hcentral u hu hu').pow_left n).mul_inv_cancel, ← mul_assoc, hu']
  exact hne (odd_square_one how ((eq_inv_iff_mul_eq_one).mp
    (hwc.mul_inv_cancel.symm.trans hw')))

end Rotation

namespace Loop

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)

/-- The product of two commuting involution steps is an involution step. -/
theorem step_mul_step {a b : Q} (ha' : L.inv a = a) (hb : L.inv b = b)
    (hi : Function.Injective (L.coreStep ha))
    (h : Commute (L.coreStep ha a) (L.coreStep ha b)) :
    ∃ d, L.inv d = d ∧ L.coreStep ha d = L.coreStep ha a * L.coreStep ha b := by
  have hf : L.coreStep ha a b = b :=
    hi ((L.coreStep_equivariant ha (L.coreStep_mem_inn ha ha') b).trans h.mul_inv_cancel)
  have hd : L.coreStep ha (L.mul a b) = L.coreStep ha a * L.coreStep ha b := by
    rw [L.coreStep_left ha, (L.commute_step_of_fixed ha ha' hf).mul_inv_cancel, h.eq]
  refine ⟨L.mul a b, hi ?_, hd⟩
  rw [L.coreStep_inverse ha, hd, mul_inv_rev,
    inv_eq_of_mul_eq_one_right (L.coreStep_mul_self ha hb),
    inv_eq_of_mul_eq_one_right (L.coreStep_mul_self ha ha'), h.eq]

theorem inner_conjugate_point {a : Q} (hf : L.inv a = a) {t : Perm Q}
    (h : ∃ g ∈ L.inn, g * L.coreStep ha a * g⁻¹ = t) :
    ∃ b, L.inv b = b ∧ L.coreStep ha b = t := by
  obtain ⟨g, hg, rfl⟩ := h
  have hj := (L.commute_inversion ha (L.inn_le_mlt hg) (L.inn_fix hg)).symm
  exact ⟨g a, (Equiv.congr_fun hj.eq a).trans (congrArg g hf), L.coreStep_equivariant ha hg a⟩

variable {c : Q} (hc : L.inv c = c)

include hc in
theorem shift_commute_odd (hi : Function.Injective (L.coreStep ha)) {u : Perm Q}
    (hu : u ∈ L.inn) (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (ho : Odd (orderOf u)) (z : Q) :
    let t := L.coreStep ha c
    let g := L.shiftInner c z
    Commute (t * g⁻¹ * t * g) u := by
  let t := L.coreStep ha c
  let g := L.shiftInner c z
  have h : t * (g * u * g⁻¹) * t⁻¹ = (g * u * g⁻¹)⁻¹ := L.shift_inverted ha hc hu ht ho hi z
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    _ = t * (g⁻¹ * (t * (g * u * g⁻¹) * t⁻¹) * g) * t⁻¹ := by
      change t * g⁻¹ * t * g * u * (t * g⁻¹ * t * g)⁻¹ = _
      group
    _ = _ := by rw [h, show g⁻¹ * (g * u * g⁻¹)⁻¹ * g = u⁻¹ by group,
        ← conj_inv, ht, _root_.inv_inv]

include hc in
/-- A square-commuting shift difference has odd order. -/
theorem shift_difference_odd [Finite Q] (hs : L.Simple) (he : Even (Nat.card Q))
    (hnc : ¬L.Commutative) (z : Q) :
    let t := L.coreStep ha c
    let g := L.shiftInner c z
    Odd (orderOf (t * g⁻¹ * t * g)) := by
  let t := L.innerStep ha hc
  let g : L.inn := ⟨L.shiftInner c z, L.shiftInner_mem c z⟩
  let k := t * g⁻¹ * t * g
  have hi := L.coreStep_injective ha hs (L.inversion_ne_one ha hnc)
  have ht : t*t=1 := L.innerStep_sq ha hc
  have hti : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  change Odd (orderOf k.val)
  rw [Subgroup.orderOf_coe]
  apply Rotation.odd_of_rotation_test (t:=t) ht
  · dsimp only [k]
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, _root_.inv_inv, hti]
    simp only [← mul_assoc, ht, _root_.one_mul]
  · refine isConj_iff.mpr ⟨g⁻¹, ?_⟩
    dsimp only [k]
    rw [_root_.inv_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, ht, _root_.one_mul]
  · intro u ho hu
    have hu' : t.val * u.val * t.val⁻¹ = u.val⁻¹ := congrArg Subtype.val hu
    exact Subtype.ext (L.shift_commute_odd ha hc hi u.property hu'
      (by rwa [Subgroup.orderOf_coe]) z).eq
  intro n hv hn hv' hconj
  let v := k^n
  obtain ⟨f, hf⟩ := isConj_iff.mp hconj
  obtain ⟨b, hb, hbt⟩ := L.inner_conjugate_point ha hc (t:=(t*v).val)
    ⟨f.val, f.property, congrArg Subtype.val hf⟩
  have hcb : Commute (L.coreStep ha c) (L.coreStep ha b) := by
    rw [hbt]
    exact congrArg Subtype.val ((Commute.refl t).mul_right hv').eq
  obtain ⟨a, ha', ha''⟩ := L.step_mul_step ha hc hb hi hcb
  have hav : L.coreStep ha a = v.val := by
    rw [ha'', hbt]
    exact congrArg Subtype.val (show t * (t*v) = v by rw [← mul_assoc, ht, _root_.one_mul])
  have hne : a ≠ L.e := by
    intro h
    apply hn
    rw [h, L.coreStep_e ha] at hav
    exact Subtype.ext hav.symm
  obtain ⟨w, hw, hp, ho, hwi⟩ := L.exists_odd_rotation ha hs he hnc ha' hne
  obtain ⟨s,hf',hw',-⟩ := L.odd_inner_pair ha ha' hw hwi ho
  refine ⟨⟨w,hw⟩, by rwa [← Subgroup.orderOf_coe], ?_, ?_, ?_⟩
  · intro h
    have : w = 1 := congrArg Subtype.val h
    rw [this, orderOf_one] at hp
    exact Nat.not_prime_one hp
  · rw [hav] at hwi
    exact Subtype.ext hwi
  · rw [hav] at hw'
    exact Subtype.ext (Rotation.commute_from_square (L.coreStep_mul_self ha hc)
      (congrArg Subtype.val hv) (L.coreStep_mul_self ha hf')
      (congrArg Subtype.val hv'.eq)
      ((L.shift_difference_commutes ha hc hf' z).pow_left n) hw' ho).eq

end Loop
end Palomar
