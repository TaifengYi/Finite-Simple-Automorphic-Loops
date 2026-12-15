module

public import Palomar.OddRotation
public import Palomar.DiagonalDelta
public import Palomar.DiagonalPower

/-!
# Fixed subloops and odd-order displacements

Let an inner mapping of odd prime order be inverted by the label product of
an involution. Its fixed subloop has order divisible by that prime. Moreover
a single fixed-point-free permutation of that order preserves each of its
left translates, including their intersections and differences.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup

section
variable {G : Type*} [Group G]

theorem odd_square_one {u : G} (ho : Odd (orderOf u)) (he : u * u = 1) : u = 1 := by
  obtain ⟨k, hk⟩ := ho.exists_bit1
  have h := pow_orderOf_eq_one u
  rwa [hk, pow_succ, pow_mul, sq, he, one_pow, one_mul] at h

/-- An automorphism fixing one cyclic factor and inverting the other
separates the factors in odd order. -/
theorem pair_order_dvd {a b : G} (hc : Commute a b) (ho : Odd (orderOf b))
    (φ : MulAut G) (ha : φ a = a) (hb : φ b = b⁻¹)
    (N : Subgroup G) (h₁ : a ∈ N) (h₂ : b ∈ N) :
    orderOf a * orderOf b ∣ Nat.card N := by
  let f : zpowers a × zpowers b →* G := {
    toFun := fun p => p.1.val * p.2.val
    map_one' := one_mul _
    map_mul' := by
      rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨z,hz⟩,⟨w,hw⟩⟩
      change x * z * (y * w) = x * y * (z * w)
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hz
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
      rw [mul_assoc, (hc.zpow_zpow i j).left_comm, mul_assoc] }
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    rw [eq_bot_iff_forall]
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ he
    change x * y = 1 at he
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
    have hp := congrArg φ he
    rw [map_mul, map_zpow, map_zpow, ha, hb, map_one, inv_zpow] at hp
    have he' := mul_inv_eq_one.mp hp
    have htwo : b ^ j * b ^ j = 1 := he' ▸ he
    have heq : b ^ j = 1 := odd_square_one
      (ho.of_dvd_nat (orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, one_zpow]))) htwo
    exact Prod.ext (Subtype.ext (he'.trans heq)) (Subtype.ext heq)
  have hle : f.range ≤ N := by
    rintro _ ⟨p, rfl⟩
    exact N.mul_mem (zpowers_le.mpr h₁ p.1.property) (zpowers_le.mpr h₂ p.2.property)
  have h := card_dvd_of_le hle
  rwa [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_prod,
    Nat.card_zpowers, Nat.card_zpowers] at h

end

variable {Q : Type*}

/-- The cardinality of any preserved set is a multiple of the prime. -/
theorem dvd_preserved [Finite Q] (s : Perm Q) {p : ℕ} (hp : p.Prime)
    (ho : s ^ p = 1) (hf : ∀ x, s x ≠ x) (A : Set Q) (ha : ∀ x, s x ∈ A ↔ x ∈ A) :
    p ∣ Nat.card A := by
  let t := s.subtypePerm (p := fun x => x ∈ A) ha
  have ht : t ^ p = 1 := by
    ext x
    rw [show t = _ from rfl, Perm.subtypePerm_pow, Perm.subtypePerm_apply]
    exact Equiv.congr_fun ho x.val
  have h : IsPGroup p (zpowers t) := by
    rintro ⟨g,hg⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    refine ⟨1, Subtype.ext ?_⟩
    change (t ^ k) ^ (p ^ 1 : ℕ) = 1
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]
  have : Fact p.Prime := ⟨hp⟩
  by_contra hn
  obtain ⟨x, hx⟩ := h.nonempty_fixed_point_of_prime_not_dvd_card A hn
  exact hf x.val (congrArg Subtype.val (hx ⟨t, mem_zpowers t⟩))

namespace Loop

variable (L : Loop Q) (ha : L.Automorphic)

/-- The left translate of the fixed subloop of a single inner mapping. -/
def fixedCoset (u : Perm Q) (z : Q) : Set Q := {x | u ((L.left z)⁻¹ x) = (L.left z)⁻¹ x}

theorem preserves_fixedCoset {s u : Perm Q} {z : Q}
    (h : Commute ((L.left z)⁻¹ * s * L.left z) u) (x : Q) :
    s x ∈ L.fixedCoset u z ↔ x ∈ L.fixedCoset u z := by
  obtain ⟨y, rfl⟩ := (L.left z).surjective x
  let g := (L.left z)⁻¹ * s * L.left z
  have he : u (g y) = g (u y) := Equiv.congr_fun h.symm.eq y
  show u (g y) = g y ↔ u ((L.left z)⁻¹ (L.left z y)) = (L.left z)⁻¹ (L.left z y)
  rw [he, g.injective.eq_iff]
  simp only [Perm.inv_def, Equiv.symm_apply_apply]

variable (hs : L.Simple) (hj : L.inversion ha ≠ 1)
    {c : Q} (hc : L.inv c = c)
    {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹)
    (hp : (orderOf u).Prime) (ho : Odd (orderOf u))

include ha hs hj hc hu ht hp ho

/-- A simultaneous derangement of all left translates of a fixed subloop. -/
theorem fixedCoset_action :
    let X := L.left c * u * (L.left c)⁻¹
    let s := u * X
    s ^ orderOf u = 1 ∧ (∀ x, s x ≠ x) ∧
      (∀ z x, s x ∈ L.fixedCoset u z ↔ x ∈ L.fixedCoset u z) := by
  let X := L.left c * u * (L.left c)⁻¹
  let s := u * X
  obtain ⟨b, _, _, he, h⟩ := L.odd_inner_pair ha hc hu ht ho
  have hi : L.inversion ha * X * (L.inversion ha)⁻¹ = X⁻¹ := by
    unfold X
    rw [he, L.coreStep_inverted ha]
  have hne : u c ≠ c := by
    intro hf
    have hfix : Commute (L.coreStep ha c) u :=
      congrArg Subtype.val ((L.commute_innerStep_iff ha hs hj hc ⟨u, hu⟩).mpr hf).eq
    rw [hfix.mul_inv_cancel] at ht
    exact hp.ne_one (orderOf_eq_one_iff.mpr (odd_square_one ho (mul_eq_one_iff_eq_inv.mpr ht)))
  refine ⟨?_, ?_, fun z => L.preserves_fixedCoset
    (L.right_displacement_centralizes ha hc hu ht ho (L.coreStep_injective ha hs hj) z).1⟩
  · rw [h.mul_pow, pow_orderOf_eq_one, _root_.one_mul, ← MulAut.conj_apply,
      ← map_pow, pow_orderOf_eq_one, map_one]
  · intro x
    obtain ⟨z, rfl⟩ := (L.right c).surjective x
    have h' := L.right_orbit ha hc hu (X := X) rfl hi h 1
    rw [pow_one, pow_one] at h'
    have ht' := Equiv.congr_fun h' z
    exact fun hx => hne (L.left_cancel (ht'.trans hx))

theorem fixedCoset_intersection [Finite Q] (z w : Q) :
    orderOf u ∣ Nat.card (L.fixedCoset u z ∩ L.fixedCoset u w : Set Q) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.fixedCoset_action ha hs hj hc hu ht hp ho
  exact dvd_preserved _ hp h₁ h₂ _ fun x => and_congr (h₃ z x) (h₃ w x)

theorem fixedCoset_order [Finite Q] :
    orderOf u ∣ Nat.card {x : Q // u x = x} := by
  simpa only [Set.inter_self, fixedCoset, L.left_e, inv_one, Perm.one_apply] using! L.fixedCoset_intersection ha hs hj hc hu ht hp ho L.e L.e

theorem rotation_dvd_order [Finite Q] : orderOf u ∣ Nat.card Q := by
  obtain ⟨h₁, h₂, _⟩ := L.fixedCoset_action ha hs hj hc hu ht hp ho
  simpa using dvd_preserved _ hp h₁ h₂ Set.univ (fun _ => Iff.rfl)

end Loop
end Palomar
