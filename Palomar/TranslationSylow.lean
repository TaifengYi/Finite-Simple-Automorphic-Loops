module

public import Palomar.LineAction
import Mathlib.Tactic.Group

/-!
# A Sylow fixed point has involutory left translation

For every `x` the map `y ↦ P(x,y)(x)` has equal-sized fibers. Its image
therefore has size a power of two. When `x` is fixed by a Sylow 2-subgroup
of the inner mapping group, a second fixed point in this image would form
an ordered pair with odd orbit size whose entries could be swapped. This
forces the image to consist of `x` alone.
-/

@[expose] public section

namespace Palomar

open Equiv Subgroup MulAction

/-- No permutation of a finite group can interchange two distinct points
both fixed by a Sylow 2-subgroup. -/
theorem no_swap_sylow_fixed {G Q : Type*} [Group G] [MulAction G Q] [Finite G]
    (R : Sylow 2 G) {x y : Q} (hx : ∀ g ∈ R, g • x = x) (hy : ∀ g ∈ R, g • y = y)
    {s : G} (hs : s • x = y) (ht : s • y = x) : x = y := by
  by_contra hne
  let O := orbit G (x,y)
  have : Finite (↥O) := by
    exact Finite.Set.finite_range (fun g : G => g • (x,y))
  have hO (u : O) : u.val.swap ∈ O := by
    obtain ⟨a, h⟩ := mem_orbit_iff.mp u.property
    apply mem_orbit_iff.mpr
    refine ⟨a * s, ?_⟩
    rw [← h, mul_smul]
    change (a • s • x, a • s • y) = (a • y, a • x)
    rw [hs, ht]
  let f (u : O) : O := ⟨u.val.swap, hO u⟩
  have he : Even (Nat.card O) := by
    apply even_of_free_involution f
    · exact fun u => Subtype.ext (Prod.swap_swap _)
    intro u h
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp u.property
    have h' : u.val.swap = u.val := congrArg Subtype.val h
    rw [← ha] at h'
    exact hne (MulAction.injective a (congrArg Prod.snd h'))
  have hle : R.toSubgroup ≤ stabilizer G (x,y) :=
    fun g hg => mem_stabilizer_iff.mpr (Prod.ext (hx g hg) (hy g hg))
  apply R.not_dvd_index
  refine dvd_trans ?_ (index_dvd_of_le hle)
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G (x,y))]
  exact even_iff_two_dvd.mp he

namespace Loop

variable {Q : Type*} (L : Loop Q)

local notation "P" => L.line
local notation "T" => L.left
local infixl:70 " ⋆ " => L.mul
local infixl:70 " ╲ " => L.ldiv
local infixl:68 " ◇ " => L.diamond

/-- The values obtained by applying the line involutions through `x` to `x`. -/
noncomputable def lineValue (x y : Q) : Q := P x y x

variable (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)
include ha ht

theorem lineValue_eq (x y : Q) : L.lineValue x y = (x ⋆ y) ╲ y := by
  rw [lineValue, L.line_apply_left ha ht, L.diamond_comm ha ht, diamond,
    L.mul_ldiv, L.commutative_of_exponent_two ha ht y x]

/-- The left translation followed by a line involution is a conjugate
of that same translation. -/
theorem left_line_conjugate (x y : Q) :
    ∃ g : Perm Q, g * T x * g⁻¹ = T x * P x y := by
  let h := L.leftInner y (y ◇ x)
  let p := P x y
  have hs : L.edge y (y ◇ x) = p * T x := by
    rw [L.edge_eq_line_left ha ht, L.diamond_involutive ha ht, ← L.line_move ha ht,
      L.line_comm ha ht]
  have hh : h * T (y ╲ (y ◇ x)) * h⁻¹ = T x := by
    rw [(L.leftInner_aut ha y (y ◇ x)).conj_left, ← L.diamond_eq_inner ha ht,
      L.diamond_involutive ha ht]
  have he : p * p = 1 := by rw [← sq]; exact L.line_sq ha ht x y
  refine ⟨p * T y * h⁻¹, ?_⟩
  calc
    _ = p * L.edge y (y ◇ x) * p⁻¹ := by rw [← hh, edge]; group
    _ = _ := by rw [hs, ← mul_assoc, he, _root_.one_mul, inv_eq_of_mul_eq_one_right he]

theorem lineValue_fixed_iff (x y z : Q) :
    L.lineValue x y = z ↔ (T x * T z) (T x y) = T x y := by
  rw [L.lineValue_eq ha ht, L.ldiv_eq_iff, Perm.mul_apply, L.left_apply z,
    L.commutative_of_exponent_two ha ht z, (T x).injective.eq_iff, eq_comm]
  rfl

/-- Every nonempty fiber is in bijection with the fixed points of
the square of the translation. -/
theorem lineValue_fiber (x : Q) (z : Set.range (L.lineValue x)) :
    Nonempty ({y // Set.rangeFactorization (L.lineValue x) y = z} ≃
      {u // (T x * T x) u = u}) := by
  obtain ⟨v, hv⟩ := z.property
  obtain ⟨g, hg⟩ := L.left_line_conjugate ha ht x v
  have hi : (P x v)⁻¹ = P x v :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, L.line_sq ha ht])
  have hc : g * (T x * T x) * g⁻¹ = T x * T z.val := by
    rw [← MulAut.conj_apply, map_mul, MulAut.conj_apply, hg,
      ← hv, lineValue, ← (L.line_aut ha x v).conj_left, hi, mul_assoc, mul_assoc]
  let e₁ : {y // Set.rangeFactorization (L.lineValue x) y = z} ≃
      {u // (T x * T z.val) u = u} :=
    (T x).subtypeEquiv fun y => (Set.rangeFactorization_eq_iff _ _).trans
      (L.lineValue_fixed_iff ha ht x y z.val)
  let e₂ : {u // (T x * T x) u = u} ≃ {u // (T x * T z.val) u = u} :=
    g.subtypeEquiv fun u => by
      simp only [← hc, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, g.injective.eq_iff]
  exact ⟨e₁.trans e₂.symm⟩

/-- Uniform fibers give the exact size of the image. -/
theorem lineValue_card (x : Q) :
    Nat.card Q = Nat.card (Set.range (L.lineValue x)) *
      Nat.card {u // (T x * T x) u = u} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv (Set.rangeFactorization
    (L.lineValue x))).symm.trans (Equiv.sigmaEquivProdOfEquiv
      fun z => Classical.choice (L.lineValue_fiber ha ht x z)))

theorem left_sq_of_sylow [Finite Q] (R : Sylow 2 L.inn) {x : Q}
    (hf : ∀ g ∈ R, g.val x = x) : T x * T x = 1 := by
  let B : SubMulAction R Q := {
    carrier := Set.range (L.lineValue x)
    smul_mem' := by
      rintro r _ ⟨v, rfl⟩
      let g := r.val.val
      have hg : g ∈ L.inn := r.val.property
      have hx : g x = x := hf _ r.property
      refine ⟨g v, ?_⟩
      change P x (g v) x = g (P x v x)
      have hc := L.line_conj ha ht hg x v
      rw [hx] at hc
      rw [← hc, Perm.mul_apply, Perm.mul_apply,
        show g⁻¹ x = x from Perm.inv_eq_iff_eq.mpr hx.symm] }
  have hx : x ∈ B := by
    refine ⟨L.e, ?_⟩
    rw [L.lineValue_eq ha ht, L.mul_one, L.ldiv_eq_iff, ht]
  have hu : ¬ 2 ∣ Nat.card B := by
    intro hd
    have h0 : (⟨x,hx⟩ : B) ∈ fixedPoints R B :=
      fun r => Subtype.ext (hf _ r.property)
    obtain ⟨y, hy, hne⟩ :=
      R.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point B hd h0
    obtain ⟨z,hz⟩ := y.property
    let s : L.inn := ⟨P x z, L.mem_inn.mpr ⟨L.line_mem _ _, L.line_base _ _⟩⟩
    have hs : s • x = y.val := hz
    have hs' : s • y.val = x := by
      rw [← hs]
      exact L.line_involutive ha ht x z x
    exact hne (Subtype.ext (no_swap_sylow_fixed R hf
      (fun g hg => congrArg Subtype.val (hy ⟨g,hg⟩)) hs hs'))
  have hcard : Nat.card B = 1 := by
    obtain ⟨n, hn⟩ := L.card_power_two_of_exponent_two ha ht
    have hd : Nat.card B ∣ 2^n := by
      rw [← hn, L.lineValue_card ha ht x]
      exact dvd_mul_right _ _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    cases k with
    | zero => rwa [pow_zero] at hk
    | succ k => exact (hu (hk ▸ dvd_pow_self _ (by omega))).elim
  have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hcard).1
  ext y
  exact (L.line_fixed_left_iff ha ht x y).mp
    (congrArg Subtype.val (Subsingleton.elim
      (⟨L.lineValue x y, y, rfl⟩ : B) ⟨x,hx⟩))

/-- A nontrivial finite automorphic loop of exponent two always has a
nonidentity involutory left translation. -/
theorem exists_involutive_translation [Finite Q] [Nontrivial Q] :
    ∃ x : Q, x ≠ L.e ∧ T x * T x = 1 := by
  let R : Sylow 2 L.inn := Classical.choice inferInstance
  obtain ⟨x, hx, hf⟩ := L.exists_sylow_fixed ha ht R
  exact ⟨x, hx, L.left_sq_of_sylow ha ht R hf⟩

end Loop
end Palomar
