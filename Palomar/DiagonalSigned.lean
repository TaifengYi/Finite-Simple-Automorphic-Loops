module

public import Palomar.DiagonalTransfer
import Mathlib.Tactic.Group

/-!
# Recovering associativity in the two-factor diagonal action

On the underlying set of a finite nonabelian simple group, assume that the loop
inversion is group inversion, that conjugations are loop automorphisms and that
translations are group-affine maps possibly followed by inversion. These
conditions imply associativity, by transfer and the two defects calculation.
-/

@[expose] public section

namespace Palomar.Diagonal

variable {T : Type*} [Group T]

/-- The two forms of equation (3), normalized to have value `x` at `1`. -/
def SignedAffine (x : T) (g : T → T) : Prop :=
  ∃ ψ : MulAut T, (∀ y, g y = x * ψ y) ∨ (∀ y, g y = x * ψ (y⁻¹))

/-- Equivariance of a binary operation for the usual group conjugations. -/
def Equivariant (f : T → T → T) : Prop :=
  ∀ t x y, f (t * x * t⁻¹) (t * y * t⁻¹) = t * f x y * t⁻¹

variable [IsSimpleGroup T]

/-- A signed affine map commuting with conjugation by an element centralizing
the offset has automorphism part fixing that element. -/
theorem fixes_centralizer (hna : ¬ IsMulCommutative T)
    {x t : T} {g : T → T} {ψ : MulAut T}
    (hg : (∀ y, g y = x * ψ y) ∨ (∀ y, g y = x * ψ (y⁻¹)))
    (he : ∀ y, g (t * y * t⁻¹) = t * g y * t⁻¹)
    (ht : Commute t x) : ψ t = t := by
  apply conj_faithful hna
  intro z
  obtain ⟨y, rfl⟩ := ψ.surjective z
  have h : x * ψ (t * y * t⁻¹) = t * (x * ψ y) * t⁻¹ := by
    rcases hg with hg | hg
    · simpa only [hg] using he y
    · simpa only [hg, mul_inv_rev, inv_inv, mul_assoc] using he y⁻¹
  rw [map_mul, map_mul, map_inv, ← mul_assoc t x, ht.eq] at h
  apply mul_left_cancel (a := x)
  simpa only [mul_assoc] using h

/-- On a commuting pair a signed affine row can only give the ordinary
group product or the product with the argument inverted. -/
theorem commuting_value (hna : ¬ IsMulCommutative T) {f : T → T → T}
    (he : Equivariant f) {x y : T} (hs : SignedAffine x (f x)) (hy : Commute y x) :
    f x y = x * y ∨ f x y = x * y⁻¹ := by
  obtain ⟨ψ, hψ⟩ := hs
  have h := fixes_centralizer hna hψ
    (fun u => by simpa only [mul_inv_eq_iff_eq_mul.mpr hy.eq] using he y x u) hy
  rcases hψ with hψ | hψ
  · exact Or.inl (by rw [hψ, h])
  · exact Or.inr (by rw [hψ, map_inv, h])

/-- No row can reverse the group law. If it did, its value at the inverse
would make its offset an involution. Commuting columns then force the
centralizer to have exponent two. The transfer obstruction applies. -/
theorem rows_affine [Finite T] (hna : ¬ IsMulCommutative T) {f : T → T → T}
    (he : Equivariant f) (h1 : ∀ y, f 1 y = y) (hinv : ∀ x, f x x⁻¹ = 1)
    (hl : ∀ x, SignedAffine x (f x)) (hr : ∀ x, SignedAffine x (flip f x))
    (x u v : T) : f x (u * v) = f x u * x⁻¹ * f x v := by
  by_cases hne : x = 1
  · simp [hne, h1]
  obtain ⟨ψ, hψ⟩ := hl x
  rcases hψ with hψ | hψ
  · simp [hψ, map_mul, mul_assoc]
  exfalso
  have hfix (y : T) (hy : Commute y x) : ψ y = y :=
    fixes_centralizer hna (Or.inr hψ)
      (fun z => by simpa only [mul_inv_eq_iff_eq_mul.mpr hy.eq] using he y x z) hy
  have hx : x⁻¹ = x := by
    apply inv_eq_iff_mul_eq_one.mpr
    simpa only [hψ, inv_inv, hfix x (Commute.refl _)] using hinv x
  have hexp (y : T) (hy : Commute y x) : y⁻¹ = y := by
    have hc := commuting_value hna (f := flip f) (fun t a b => he t b a) (hr y) hy.symm
    change f x y = y * x ∨ f x y = y * x⁻¹ at hc
    rw [hx, or_self, hψ, map_inv, hfix y hy, hy.eq, mul_right_inj] at hc
    exact hc
  apply no_reversing_translation hna hne ψ hfix hexp
  intro t
  obtain ⟨ρ, hρ⟩ := hr t⁻¹
  have ht : ρ x = t * (x * ψ t) := by
    have h : x * ψ t = t⁻¹ * ρ x := by
      rw [← show f x t⁻¹ = x * ψ t by rw [hψ, inv_inv]]
      rcases hρ with h | h
      · exact h x
      · simpa only [flip, hx] using h x
    rw [h, mul_inv_cancel_left]
  have heq : x * ψ t * t = t⁻¹ * ρ x * t := by rw [ht]; group
  have hi : (ρ x)⁻¹ = ρ x := by rw [← map_inv, hx]
  rw [heq, mul_inv_rev, mul_inv_rev, inv_inv, hi, mul_assoc]

/-- With a nonabelian simple reference group, an operation satisfying the
two affine identities is the group multiplication or its opposite. -/
theorem biaffine_simple_group (hna : ¬ IsMulCommutative T) (f : T → T → T)
    (hl : ∀ a u v, f a (u * v) = f a u * a⁻¹ * f a v)
    (hr : ∀ a b u, f (a * b) u = f a u * u⁻¹ * f b u) :
    (∀ a b, f a b = a * b) ∨ (∀ a b, f a b = b * a) := by
  have := defects_normal f hl
  have := defects_normal (flip f) (fun a b c => hr b c a)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (defects f) with h | h
  · exact Or.inl (mul_of_defects_bot _ h)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (defects (flip f)) with h' | h'
  · exact Or.inr fun a b => mul_of_defects_bot _ h' b a
  have hc := defects_commute f hl hr
  rw [h, h'] at hc
  exact (hna ⟨⟨fun a b => hc (Subgroup.mem_top b) a (Subgroup.mem_top a)⟩⟩).elim

/-- Associativity in the diagonal model, without Bors's fourth-power result,
the odd-order theorem, or a small-degree search. -/
theorem signed_products [Finite T] (hna : ¬ IsMulCommutative T) (f : T → T → T)
    (he : Equivariant f) (hone : ∀ x, f 1 x = x) (hmul : ∀ x, f x 1 = x)
    (hinv : ∀ x, f x x⁻¹ = 1)
    (hl : ∀ x, SignedAffine x (f x)) (hr : ∀ x, SignedAffine x (flip f x)) :
    (∀ a b, f a b = a * b) ∨ (∀ a b, f a b = b * a) := by
  apply biaffine_simple_group hna f (rows_affine hna he hone hinv hl hr)
  have hi : ∀ x, flip f x x⁻¹ = 1 := by
    intro x
    simpa only [flip, inv_inv] using hinv x⁻¹
  exact fun a b u => rows_affine hna (f := flip f) (fun t x y => he t y x) hmul hi hr hl u a b

end Palomar.Diagonal
