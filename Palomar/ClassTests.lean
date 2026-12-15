module

public import Palomar.CharacterProduct
public import Palomar.Isolated

/-!
# Power and product tests for an action on an involution class

The acting group may be any faithful overgroup of the multiplication group
which acts on the labels by conjugation. In particular this includes the
extension by inversion used in §4.1.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Character

variable {Q B : Type*} [Group B]

/-- A realization as a class of involutions in a group containing the
multiplication group. -/
structure ClassAction (L : Loop Q) (ρ : B →* Perm Q) (d : Q → B) : Prop where
  aut : L.Automorphic
  faithful : Function.Injective ρ
  contains : L.mlt ≤ ρ.range
  inj : Function.Injective d
  two : d L.e * d L.e = 1
  equivariant : ∀ a x, d (ρ a x) = a * d x * a⁻¹

namespace ClassAction

variable {L : Loop Q} {ρ : B →* Perm Q} {d : Q → B} (A : L.ClassAction ρ d)

include A

theorem range_iff (z : B) : z ∈ Set.range d ↔ IsConj (d L.e) z := by
  rw [isConj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := A.contains (L.left_mem x)
    exact ⟨a, by rw [← A.equivariant, ha, left_apply, L.mul_one]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, A.equivariant a _⟩

theorem fixed_iff (a : B) (x : Q) : ρ a x = x ↔ Commute a (d x) := by
  rw [← A.inj.eq_iff, A.equivariant, mul_inv_eq_iff_eq_mul]
  rfl

omit A in
private theorem fixes_powers {g : Perm Q} {x : Q} (hx : g x = x) :
    x ∈ fixed (Subgroup.zpowers g) := by
  rintro _ h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  exact Perm.zpow_apply_eq_self_of_apply_eq_self hx n

/-- All products with a fixed group element are conjugate as the commuting
label varies. A conjugator can be found in the centralizer. -/
theorem fixed_products {a x y : B} (ha : ρ a ∈ L.mlt)
    (hx : IsConj (d L.e) x) (hy : IsConj (d L.e) y)
    (hc : Commute a x) (hc' : Commute a y) :
    ∃ c : B, ρ c ∈ L.mlt ∧ Commute a c ∧ c * x * c⁻¹ = y ∧ c * (x * a) * c⁻¹ = y * a := by
  obtain ⟨u, rfl⟩ := (A.range_iff x).mpr hx
  obtain ⟨v, rfl⟩ := (A.range_iff y).mpr hy
  obtain ⟨g, hg, he⟩ := L.fixed_transitive A.aut (Subgroup.zpowers_le.mpr ha)
    (fixes_powers ((A.fixed_iff _ _).mpr hc)) (fixes_powers ((A.fixed_iff _ _).mpr hc'))
  obtain ⟨c, rfl⟩ := A.contains hg.1
  have hcomm : Commute a c := by
    apply show ρ (a * c) = ρ (c * a) → Commute a c from fun h => A.faithful h
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hg.2 _ (Subgroup.mem_zpowers _)
  have he' : c * d u * c⁻¹ = d v := by rw [← A.equivariant, he]
  refine ⟨c, hg.1, hcomm, he', ?_⟩
  rw [← MulAut.conj_apply, map_mul, MulAut.conj_apply, MulAut.conj_apply, he',
    hcomm.symm.mul_inv_cancel]

omit A in
private theorem recover {z : B} {m : ℕ} (ho : Odd m) (hz : z ^ (2*m) = 1) :
    z ^ m * (z ^ 2) ^ ((m+1)/2) = z := by
  obtain ⟨k, rfl⟩ := ho
  rw [← pow_mul, ← pow_add, show 2*k+1+2*((2*k+1+1)/2) = 2*(2*k+1)+1 by omega,
    pow_succ, hz, _root_.one_mul]

/-- The power test, allowing the two squares to be conjugate. The order
may divide 2m. The first square must act in the multiplication group. -/
theorem power_test {m : ℕ} (ho : Odd m) {z w : B}
    (hz : z ^ (2*m) = 1) (hw : w ^ (2*m) = 1)
    (hsq : IsConj (z ^ 2) (w ^ 2)) (hm : ρ (z ^ 2) ∈ L.mlt)
    (hz' : IsConj (d L.e) (z ^ m)) (hw' : IsConj (d L.e) (w ^ m)) : IsConj z w := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hsq.symm
  let v := MulAut.conj c w
  have hv : v ^ (2*m) = 1 := by rw [show v = MulAut.conj c w from rfl, ← map_pow, hw, map_one]
  have hvc : IsConj w v := isConj_iff.mpr ⟨c, rfl⟩
  have he : v ^ 2 = z ^ 2 := by
    change (MulAut.conj c w) ^ 2 = z ^ 2
    rw [← map_pow]
    exact hc
  let a := (z ^ 2) ^ ((m+1)/2)
  have ha : ρ a ∈ L.mlt := by
    rw [show a = (z ^ 2) ^ ((m+1)/2) from rfl, map_pow]
    exact L.mlt.pow_mem hm _
  have hc₁ : Commute a (z ^ m) := ((Commute.refl z).pow_left 2).pow_pow _ _
  have hc₂ : Commute a (v ^ m) := by
    unfold a
    rw [← he]
    exact ((Commute.refl v).pow_left 2).pow_pow _ _
  obtain ⟨g, _, _, _, hg⟩ := A.fixed_products ha hz' (hw'.trans (hvc.pow m)) hc₁ hc₂
  have hz'' : z ^ m * a = z := recover ho hz
  have hv'' : v ^ m * a = v := by unfold a; rw [← he]; exact recover ho hv
  rw [hz'', hv''] at hg
  exact (isConj_iff.mpr ⟨g, hg⟩).trans hvc.symm

omit A in
private theorem square_conj {x y : B} (hx : x * x = 1) (hy : IsConj x y) : y * y = 1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hy
  rw [← MulAut.conj_apply, ← map_mul, hx, map_one]

private theorem pair {b a : B} [Finite B] (hb : b * b = 1) (ha : a * a = 1)
    (h : 0 < pairCount (d L.e) b a) :
    ∃ x, IsConj (d L.e) x ∧ Commute a x ∧ IsConj b (x * a) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (pairCount_pos_iff _ _ _).mp h
  have hxx := square_conj A.two hx
  have hyy := square_conj hb hy
  have he : x * (x * y) = y := by rw [← mul_assoc, hxx, _root_.one_mul]
  refine ⟨x, hx, ?_, by rwa [he]⟩
  show x * y * x = x * (x * y)
  rw [he]
  exact mul_right_cancel (b := y) (by rw [mul_assoc (x * y), ha, hyy])

/-- Only one involution class can have a positive product count with the
class of the identity label at a given involution in the multiplication group. -/
theorem product_test [Finite B] {a b c : B}
    (hm : ρ a ∈ L.mlt) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (h : 0 < pairCount (d L.e) b a) (h' : 0 < pairCount (d L.e) c a) : IsConj b c := by
  obtain ⟨x, hx, hc₁, h₁⟩ := A.pair hb ha h
  obtain ⟨y, hy, hc₂, h₂⟩ := A.pair hc ha h'
  obtain ⟨g, _, _, _, hg⟩ := A.fixed_products hm hx hy hc₁ hc₂
  exact h₁.trans ((isConj_iff.mpr ⟨g, hg⟩).trans h₂.symm)

end ClassAction

/-- Canonical realization in the group of permutations preserving the labels. -/
theorem classAction_of_labels (L : Loop Q) (ha : L.Automorphic) (hs : L.Simple)
    (hj : L.inversion ha ≠ 1) (B : Subgroup (Perm Q)) (hL : L.mlt ≤ B)
    (hJ : L.inversion ha ∈ B) (hB : B ≤ L.labelGroup ha) :
    ∃ d : Q → B, L.ClassAction B.subtype d ∧ ∀ x, (d x).val = L.label ha x := by
  have hmem (x : Q) : L.label ha x ∈ B :=
    B.mul_mem (B.mul_mem (hL (L.left_mem _)) hJ) (B.inv_mem (hL (L.left_mem _)))
  let d := fun x => (⟨L.label ha x, hmem x⟩ : B)
  refine ⟨d, ⟨ha, Subtype.val_injective, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact fun g hg => ⟨⟨g, hL hg⟩, rfl⟩
  · exact fun _ _ h => L.label_injective ha hs hj (congrArg Subtype.val h)
  · apply Subtype.ext
    change L.label ha L.e * L.label ha L.e = 1
    rw [L.label_e, L.inversion_mul_self]
  · exact fun a x => Subtype.ext (hB a.property x)

end Palomar.Loop
