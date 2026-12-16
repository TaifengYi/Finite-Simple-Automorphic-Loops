# Lagrange and Cauchy for finite automorphic loops

These are the Lean proofs of the two corollaries in the [preprint](Proof.pdf).
They import the proof of Kinyon's conjecture. The main theorem uses neither
corollary. The following block is a complete Lean file under Apache-2.0.

- Corollary 1.2, `Palomar.Loop.lagrange`, gives divisibility for any pair of nested subloops. In a finite loop a subset containing the identity and closed under multiplication is a subloop. The two restricted translations are injective and hence surjective.
- Corollary 8.1, `Palomar.Loop.exists_elementOrder_eq_prime`, gives an element of order $p$ whenever $p$ is a prime divisor of the order of the loop. The helper `elementOrder_dvd_iff` relates the first return of the identity to powers. The equivalent version `Palomar.Loop.cauchy` gives a nonidentity element whose $p$th power is the identity.

Both proofs use induction on the order. The simple case reduces to a group.
In the remaining case the order is the product of the orders of a proper
kernel and a smaller image. An element of prime order in the image lifts
to one of order divisible by the prime, so a power of the lift suffices.

From the repository root run

```sh
lake build Solution
python3 scripts/check_index.py --lean
```

The checker sends the complete block to Lean and checks the axiom reports for
all three declarations. To run just these proofs, save the block as
`Consequences.lean` outside the project and use `lake env lean /path/to/Consequences.lean`
from the project root after the build.

```lean
/-
Copyright 2026 Yi Taifeng. Distributed under the Apache License, Version 2.0.

The Lagrange property and Cauchy's theorem for finite automorphic loops.
Run lake env lean /path/to/Consequences.lean from the project root.
This supplemental file is outside the import tree of Solution.
-/
import Palomar.Main
import Palomar.Hom
import Palomar.Powers
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Palomar.Loop

universe u v
variable {Q : Type u} {Y : Type v} (L : Loop Q)

/-- The order of an element is the first positive return time of the identity
under its left translation, or zero if there is no such return. -/
noncomputable def elementOrder (x : Q) : ℕ :=
  Function.minimalPeriod (L.left x) L.e

theorem elementOrder_dvd_iff (x : Q) (n : ℕ) :
    L.elementOrder x ∣ n ↔ L.power x (n : ℤ) = L.e := by
  rw [elementOrder, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, power,
    zpow_natCast, Equiv.Perm.coe_pow]
  rfl

theorem elementOrder_pos [Finite Q] (x : Q) : 0 < L.elementOrder x := by
  refine Nat.pos_of_dvd_of_pos ((L.elementOrder_dvd_iff x _).mpr ?_) (orderOf_pos (L.left x))
  rw [power, zpow_natCast, pow_orderOf_eq_one]
  rfl

theorem elementOrder_eq_prime_iff {p : ℕ} (hp : p.Prime) (x : Q) :
    L.elementOrder x = p ↔ x ≠ L.e ∧ L.power x (p : ℤ) = L.e := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← L.elementOrder_dvd_iff, elementOrder, Function.minimalPeriod_eq_prime_iff,
    ← Function.isPeriodicPt_iff_minimalPeriod_dvd, and_comm]
  simp only [Function.IsFixedPt, left_apply, mul_one, ne_eq]

section Homomorphisms
variable {L : Loop Q} {M : Loop Y} {f : Q → Y}

theorem Hom.map_natPower (hf : L.Hom M f) (x : Q) (n : ℕ) :
    f (L.power x (n : ℤ)) = M.power (f x) (n : ℤ) := by
  induction n with
  | zero => simpa using hf.map_one
  | succ n ih =>
    rw [Nat.cast_succ, add_comm (n : ℤ) 1, L.power_one_add, M.power_one_add, hf, ih]

theorem Hom.elementOrder_dvd (hf : L.Hom M f) (x : Q) :
    M.elementOrder (f x) ∣ L.elementOrder x := by
  rw [M.elementOrder_dvd_iff, ← hf.map_natPower,
    (L.elementOrder_dvd_iff x _).mp dvd_rfl, hf.map_one]

theorem Hom.elementOrder_eq_of_injective (hf : L.Hom M f) (hi : Function.Injective f) (x : Q) :
    M.elementOrder (f x) = L.elementOrder x := by
  refine Nat.dvd_antisymm (hf.elementOrder_dvd x) ((L.elementOrder_dvd_iff x _).mpr (hi ?_))
  rw [hf.map_natPower, (M.elementOrder_dvd_iff (f x) _).mp dvd_rfl, hf.map_one]

/-- For any surjective loop homomorphism, left translation by a lift of y
identifies the kernel with the fiber over y. -/
theorem Hom.card_eq_mul_kernel (hf : L.Hom M f) (hs : Function.Surjective f) :
    Nat.card Q = Nat.card Y * Nat.card {x // f x = M.e} := by
  have fiber (y : Y) : Nonempty ({x // f x = y} ≃ {x // f x = M.e}) := by
    obtain ⟨a, rfl⟩ := hs y
    refine ⟨((L.left a).subtypeEquiv ?_).symm⟩
    intro z
    change f z = M.e ↔ f (L.mul a z) = f a
    rw [hf]
    exact ⟨fun h => by rw [h, M.mul_one], fun h => M.left_cancel (h.trans (M.mul_one _).symm)⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun y => Classical.choice (fiber y)))

/-- Restrict to the kernel of a homomorphism from a finite loop. -/
def Hom.kernelLoop [Finite Q] (hf : L.Hom M f) : Loop {x // f x = M.e} :=
  L.restrict {x | f x = M.e} hf.map_one (by
    intro x y hx hy
    change f x = M.e at hx
    change f y = M.e at hy
    change f (L.mul x y) = M.e
    rw [hf, hx, hy, M.one_mul])

theorem Hom.kernelLoop_inclusion [Finite Q] (hf : L.Hom M f) :
    hf.kernelLoop.Hom L Subtype.val := fun _ _ => rfl

end Homomorphisms

variable [Finite Q] {p : ℕ}

/-- If p divides the order of x, then the power with exponent |x| / p has order p. -/
theorem elementOrder_power_div (ha : L.Automorphic) (hp : p.Prime) (x : Q)
    (hd : p ∣ L.elementOrder x) :
    L.elementOrder (L.power x ((L.elementOrder x / p : ℕ) : ℤ)) = p := by
  have h := L.elementOrder_pos x
  have hpos := Nat.div_pos (Nat.le_of_dvd h hd) hp.pos
  have hlt := Nat.div_lt_self h hp.one_lt
  refine (L.elementOrder_eq_prime_iff hp _).mpr ⟨?_, ?_⟩
  · intro he
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((L.elementOrder_dvd_iff x _).mpr he))
  · rw [← L.power_mul ha, ← Nat.cast_mul, Nat.div_mul_cancel hd]
    exact (L.elementOrder_dvd_iff x _).mp dvd_rfl

/-- In the simple case Kinyon's theorem identifies the loop with a group
on the same carrier. Its powers agree with the loop powers. -/
private theorem simple_cauchy (ha : L.Automorphic) (hs : L.Simple)
    (hp : p.Prime) (hd : p ∣ Nat.card Q) : ∃ x, L.elementOrder x = p := by
  let _ := L.groupOfFiniteSimpleAutomorphic ha hs
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) p hd
  have hpow (n : ℕ) : L.power x (n : ℤ) = x ^ n := by
    induction n with
    | zero => rw [Nat.cast_zero, L.power_zero, pow_zero]; rfl
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, L.power_one_add, ih, pow_succ']
      rfl
  refine ⟨x, (L.elementOrder_eq_prime_iff hp x).mpr ⟨?_, ?_⟩⟩
  · intro he
    rw [show x = 1 from he, orderOf_one] at hx
    exact hp.ne_one hx.symm
  · rw [hpow, ← hx, pow_orderOf_eq_one]
    rfl

/-- A property of finite automorphic loops follows by induction on cardinality
if it holds for simple loops and passes from a quotient and kernel to the loop. -/
private theorem extension_induction (ha : L.Automorphic) (P : ∀ T : Type u, Loop T → Prop)
    (base : ∀ (T : Type u) [Finite T] (A : Loop T), A.Automorphic → A.Simple → P T A)
    (step : ∀ (T U : Type u) [Finite T] [Finite U] (A : Loop T) (B : Loop U)
      (f : T → U) (hf : A.Hom B f), Function.Surjective f → A.Automorphic →
        P U B → P _ hf.kernelLoop → P T A) : P Q L := by
  classical
  induction hN : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | ind N ih =>
    by_cases hs : L.Simple
    · exact base Q L ha hs
    -- A nontrivial proper invariant equivalence supplies a smaller quotient and kernel.
    obtain ⟨r, hr⟩ := not_forall.mp hs
    obtain ⟨he, hr⟩ := not_imp.mp hr
    obtain ⟨hi, hr⟩ := not_imp.mp hr
    obtain ⟨hne, hnu⟩ := not_or.mp hr
    let R : Setoid Q := ⟨r, he⟩
    let π : Q → Quotient R := Quotient.mk R
    have hsπ : Function.Surjective π := Quotient.mk_surjective
    have hinv : L.Invariant (fun x y => π x = π y) := by
      intro g hg x y hxy
      exact Quotient.sound (hi g hg (Quotient.exact hxy))
    let M := L.ofSurjective π hsπ hinv
    have hf : L.Hom M π := L.hom_ofSurjective π hsπ hinv
    refine step _ _ L M π hf hsπ ha ?_ ?_
    · have hlt : Nat.card (Quotient R) < N := by
        have hn : ¬ Function.Injective π := fun inj => hne fun _ _ h => inj (Quotient.sound h)
        let _ := Fintype.ofFinite Q
        let _ := Fintype.ofFinite (Quotient R)
        rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_surjective_not_injective π hsπ hn
      exact ih _ hlt M (automorphic_of_surjective ha π hsπ hf) rfl
    · let K := {x : Q | π x = M.e}
      have hlt : Nat.card K < N := by
        have hn : ¬ Function.Surjective (Subtype.val : K → Q) := by
          intro surj
          have hall (x : Q) : π x = M.e := by
            obtain ⟨z, rfl⟩ := surj x
            exact z.property
          exact hnu fun x y => Quotient.exact ((hall x).trans (hall y).symm)
        let _ := Fintype.ofFinite Q
        let _ := Fintype.ofFinite K
        rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective hn
      exact ih _ hlt hf.kernelLoop
        (automorphic_of_injective ha _ Subtype.val_injective hf.kernelLoop_inclusion) rfl

/-- Cauchy's theorem for finite automorphic loops. -/
theorem exists_elementOrder_eq_prime (ha : L.Automorphic) (hp : p.Prime)
    (hd : p ∣ Nat.card Q) : ∃ x, L.elementOrder x = p := by
  refine L.extension_induction ha (fun T A => p ∣ Nat.card T → ∃ x, A.elementOrder x = p)
    (fun _ _ A hA hs => A.simple_cauchy hA hs hp) ?_ hd
  intro T U _ _ A B f hf hs hA ihQ ihK ht
  rw [hf.card_eq_mul_kernel hs] at ht
  rcases hp.dvd_mul.mp ht with hq | hk
  · -- A lift has order divisible by p. Take a power of it to obtain exact order p.
    obtain ⟨y, hy⟩ := ihQ hq
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨_, A.elementOrder_power_div hA hp x (hy ▸ hf.elementOrder_dvd x)⟩
  · -- The inclusion of the kernel preserves element orders.
    obtain ⟨x, hx⟩ := ihK hk
    exact ⟨x.val, (hf.kernelLoop_inclusion.elementOrder_eq_of_injective
      Subtype.val_injective x).trans hx⟩

/-- The equivalent formulation using only loop multiplication, powers and the identity. -/
theorem cauchy (ha : L.Automorphic) (hp : p.Prime) (hd : p ∣ Nat.card Q) :
    ∃ x, x ≠ L.e ∧ L.power x (p : ℤ) = L.e := by
  obtain ⟨x, hx⟩ := L.exists_elementOrder_eq_prime ha hp hd
  exact ⟨x, (L.elementOrder_eq_prime_iff hp x).mp hx⟩

/-- For a simple target, the image is a subgroup of the group given by Kinyon's theorem. -/
private theorem simple_lagrange (ha : L.Automorphic) (hs : L.Simple)
    {A : Loop Y} {f : Y → Q} (hf : A.Hom L f) (hi : Function.Injective f) :
    Nat.card Y ∣ Nat.card Q := by
  let _ := L.groupOfFiniteSimpleAutomorphic ha hs
  let H : Subgroup Q := {
    carrier := Set.range f
    one_mem' := ⟨A.e, hf.map_one⟩
    mul_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨_, hf x y⟩
    inv_mem' := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := (A.left_bijective x).2 A.e
      exact ⟨y, eq_inv_of_mul_eq_one_right
        ((hf x y).symm.trans ((congrArg f hy).trans hf.map_one))⟩
  }
  rw [Nat.card_congr (Equiv.ofInjective f hi)]
  exact H.card_subgroup_dvd_card

/-- The order of any loop embedded in a finite automorphic loop divides its order. -/
theorem card_dvd_of_embedding (ha : L.Automorphic) {S : Type u} {A : Loop S} {f : S → Q}
    (hf : A.Hom L f) (hi : Function.Injective f) : Nat.card S ∣ Nat.card Q := by
  refine L.extension_induction ha
    (fun T B => ∀ (V : Type u) (C : Loop V) (i : V → T),
      C.Hom B i → Function.Injective i → Nat.card V ∣ Nat.card T)
    (fun _ _ B hB hs _ _ _ h hi => B.simple_lagrange hB hs h hi) ?_ S A f hf hi
  intro T U _ _ B M π hπ hs _ ihQ ihK V C i hci hinj
  let _ := Finite.of_injective i hinj
  -- Factor the composite C → B → M as a surjection r followed by inclusion of its image.
  let g := π ∘ i
  have hg : C.Hom M g := by
    intro x y
    exact (congrArg π (hci x y)).trans (hπ (i x) (i y))
  let r := Set.rangeFactorization g
  have hr : Function.Surjective r := Set.rangeFactorization_surjective
  have hinv : C.Invariant (fun x y => r x = r y) := by
    intro u hu x y hxy
    exact Subtype.ext (hg.invariant u hu (congrArg Subtype.val hxy))
  let R := C.ofSurjective r hr hinv
  have hR : C.Hom R r := C.hom_ofSurjective r hr hinv
  have hval : R.Hom M Subtype.val := by
    intro x y
    obtain ⟨x, rfl⟩ := hr x
    obtain ⟨y, rfl⟩ := hr y
    rw [← hR]
    exact hg x y
  -- The kernel of r embeds in the kernel of π by restriction of the original embedding.
  let k : {x // r x = R.e} → {y // π y = M.e} :=
    fun x => ⟨i x, (congrArg Subtype.val x.property).trans hval.map_one⟩
  have hk : hR.kernelLoop.Hom hπ.kernelLoop k := fun x y => Subtype.ext (hci x y)
  have hk' : Function.Injective k := by
    intro x y hxy
    exact Subtype.ext (hinj (congrArg Subtype.val hxy))
  rw [hR.card_eq_mul_kernel hr, hπ.card_eq_mul_kernel hs]
  exact Nat.mul_dvd_mul (ihQ _ R _ hval Subtype.val_injective) (ihK _ _ _ hk hk')

/-- Corollary 1.2 (Lagrange property). For finite subloops, containment of the
identity and closure under multiplication suffice, since translations are bijective. -/
theorem lagrange (ha : L.Automorphic) {A B : Set Q} (hAB : A ⊆ B)
    (heA : L.e ∈ A) (hmA : ∀ ⦃x y⦄, x ∈ A → y ∈ A → L.mul x y ∈ A)
    (heB : L.e ∈ B) (hmB : ∀ ⦃x y⦄, x ∈ B → y ∈ B → L.mul x y ∈ B) :
    Nat.card A ∣ Nat.card B := by
  let LA := L.restrict A heA hmA
  let LB := L.restrict B heB hmB
  have hB : LB.Hom L Subtype.val := fun _ _ => rfl
  have hA : LA.Hom LB (Set.inclusion hAB) := fun _ _ => rfl
  exact LB.card_dvd_of_embedding (automorphic_of_injective ha _ Subtype.val_injective hB)
    hA (Set.inclusion_injective hAB)

#print axioms lagrange
#print axioms exists_elementOrder_eq_prime
#print axioms cauchy

end Palomar.Loop
```
