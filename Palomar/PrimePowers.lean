module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Recovering a group element from its prime-power parts

The period of the identity coset under left multiplication divides each
exponent whose corresponding power belongs to the subgroup. A prime dividing
this period would have to divide its own complementary exponent.
-/

@[expose] public section

namespace Palomar.Diagonal

/-- The exponent obtained by removing the full power of p from n. -/
def partExp (n p : ℕ) := n / p ^ n.factorization p

variable {G : Type*} [Group G] {n : ℕ}

/-- The complementary exponent isolates a power killed by the p-part of n. -/
theorem part_pow (x : G) (hx : x ^ n = 1) {p : ℕ} (hp : p ∈ n.primeFactors) :
    (x ^ partExp n p) ^ (p ^ n.factorization p) = 1 := by
  obtain ⟨hprime, -, hn⟩ := Nat.mem_primeFactors.mp hp
  have hd := (hprime.pow_dvd_iff_le_factorization hn).mpr
    (le_refl (n.factorization p))
  rw [← pow_mul, partExp, Nat.div_mul_cancel hd, hx]

/-- Membership in any subgroup follows from membership of the prime-power parts. -/
theorem mem_of_parts (hn : n ≠ 0) (H : Subgroup G) (x : G) (hx : x ^ n = 1)
    (hp : ∀ p ∈ n.primeFactors, x ^ partExp n p ∈ H) : x ∈ H := by
  let m := MulAction.period x ((1 : G) : G ⧸ H)
  have hiff (k : ℕ) : x ^ k ∈ H ↔ m ∣ k := by
    unfold m
    rw [← MulAction.pow_smul_eq_iff_period_dvd, MulAction.Quotient.smul_coe,
      smul_eq_mul, mul_one, QuotientGroup.mk_eq_one_iff]
  have hmn : m ∣ n := (hiff n).mp (hx ▸ H.one_mem)
  have hm : m = 1 := by
    by_contra h
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd h
    have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hd.trans hmn, hn⟩
    exact Nat.not_dvd_ordCompl hprime hn (hd.trans ((hiff _).mp (hp p hpn)))
  simpa only [pow_one] using (hiff 1).mpr (dvd_of_eq hm)

/-- Compare the powers of a pair in the direct product using the diagonal subgroup. -/
theorem eq_of_parts (hn : n ≠ 0) (x y : G) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hp : ∀ p ∈ n.primeFactors, x ^ partExp n p = y ^ partExp n p) : x = y := by
  let H := (MonoidHom.fst G G).eqLocus (MonoidHom.snd G G)
  change (x, y) ∈ H
  apply mem_of_parts hn H (x, y)
  · exact Prod.ext hx hy
  · exact hp

end Palomar.Diagonal
