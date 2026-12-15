module

public import Palomar.Diamond
public import Palomar.Parity
public import Mathlib.Data.Finset.Powerset

/-!
# The action on pairs in exponent two

The two products interchange under an involution of unordered pairs. There
are an odd number of pairs of distinct nonidentity elements as soon as the
order is at least four. One pair is fixed, so any automorphism group transitive
on the pairs forces the two products to agree everywhere.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Finset

variable {Q : Type*} (L : Loop Q)
  (ha : L.Automorphic) (ht : ∀ x : Q, L.mul x x = L.e)

local infixl:70 " ⋆ " => L.mul
local infixl:70 " ╲ " => L.ldiv
local infixl:68 " ◇ " => L.diamond

include ha ht

/-- The multiplicative law is recovered from the square translations,
which are linear maps for the auxiliary elementary abelian law. -/
theorem mul_diamond_squares (x y : Q) :
    x ⋆ y = (x ⋆ (x ⋆ y)) ◇ (y ⋆ (y ⋆ x)) := by
  have hc := L.commutative_of_exponent_two ha ht
  have h := L.diamond_mul ha ht (x ⋆ y) x
  rw [hc (x ⋆ y) x, L.ldiv_mul, hc (x ⋆ y) y] at h
  rw [hc y x, ← h, L.diamond_comm ha ht (x ⋆ y), L.diamond_involutive ha ht]

theorem square_linear (x y z : Q) :
    x ⋆ (x ⋆ (y ◇ z)) = (x ⋆ (x ⋆ y)) ◇ (x ⋆ (x ⋆ z)) := by
  have hs : L.IsAut (L.left x * L.left x) :=
    ha _ (L.mlt.mul_mem (L.left_mem x) (L.left_mem x)) (by simp [ht])
  exact L.map_diamond hs y z

/-- Pair duality sends `{x,y}` to the unique pair represented below. -/
private theorem dual_pair (x y : Q) :
    let a := (x ⋆ y) ╲ x
    let b := (x ⋆ y) ╲ y
    a ⋆ b = x ◇ y ∧ (a ⋆ b) ╲ a = x ∧ (a ⋆ b) ╲ b = y ∧ a ◇ b = x ⋆ y := by
  let a := (x ⋆ y) ╲ x
  let b := (x ⋆ y) ╲ y
  have hc := L.commutative_of_exponent_two ha ht
  have hm : a ⋆ b = x ◇ y := (L.diamond_eq ha ht x y).symm
  have hx : (a ⋆ b) ╲ a = x := by
    rw [hm, L.ldiv_eq_iff, hc _ x, diamond, L.mul_ldiv]
  have hy : (a ⋆ b) ╲ b = y := by
    rw [hm, L.ldiv_eq_iff, hc _ y, L.diamond_comm ha ht, diamond, L.mul_ldiv, hc y x]
  exact ⟨hm, hx, hy, by rw [L.diamond_eq ha ht a b, hx, hy]⟩

omit ha ht in
private theorem dual_ne {x y : Q} (hy : y ≠ L.e) :
    (x ⋆ y) ╲ x ≠ L.e := by
  intro h
  rw [L.ldiv_eq_iff, L.mul_one] at h
  exact hy (L.left_cancel (h.symm.trans (L.mul_one x).symm))

omit ha ht in
private theorem pair_ext [DecidableEq Q] {x y u v : Q} (hne : x ≠ y)
    (h : ({x, y} : Finset Q) = {u, v}) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x = u ∨ x = v := by simpa using (show x ∈ ({u,v} : Finset Q) by rw [← h]; simp)
  have hy : y = u ∨ y = v := by simpa using (show y ∈ ({u,v} : Finset Q) by rw [← h]; simp)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

omit ha ht in
private theorem odd_pairs {k : ℕ} (hk : 0 < k) : ¬Even ((4*k-1).choose 2) := by
  have h : (4*k-1).choose 2 = (4*k-1) * (2*k-1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.two_mul_choose_two, Nat.mul_left_comm]
    congr 1
    omega
  rw [h, Nat.even_mul]
  simp only [Nat.even_iff]
  omega

/-- There is a distinct nonidentity pair on which the two products agree. -/
theorem exists_diamond_agreement [Finite Q] (hcard : 2 < Nat.card Q) :
    ∃ x y : Q, x ≠ L.e ∧ y ≠ L.e ∧ x ≠ y ∧ x ◇ y = x ⋆ y := by
  classical
  let := Fintype.ofFinite Q
  let V := univ.erase L.e
  let pairs := V.powersetCard 2
  let P := ↥pairs
  let rel (s t : P) : Prop := ∃ x y : Q, x ≠ L.e ∧ y ≠ L.e ∧ x ≠ y ∧ s.val = {x,y} ∧
    t.val = {(x ⋆ y) ╲ x, (x ⋆ y) ╲ y}
  have hex (s : P) : ∃ t, rel s t := by
    obtain ⟨hsub, hs⟩ := mem_powersetCard.mp s.property
    obtain ⟨x, y, hne, hxy⟩ := card_eq_two.mp hs
    have hx := (mem_erase.mp (hsub (show x ∈ s.val by rw [hxy]; simp))).1
    have hy := (mem_erase.mp (hsub (show y ∈ s.val by rw [hxy]; simp))).1
    let a := (x ⋆ y) ╲ x
    let b := (x ⋆ y) ╲ y
    have ha' : a ≠ L.e := L.dual_ne hy
    have hb' : b ≠ L.e := by
      unfold b
      rw [L.commutative_of_exponent_two ha ht x y]
      exact L.dual_ne hx
    have hab : a ≠ b := ((L.left (x ⋆ y)).symm.injective.ne hne)
    refine ⟨⟨{a,b}, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, x, y, hx, hy, hne, hxy, rfl⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_erase.mpr ⟨ha', mem_univ _⟩
      · exact mem_erase.mpr ⟨hb', mem_univ _⟩
    · exact card_eq_two.mpr ⟨a,b,hab,rfl⟩
  choose f hf using hex
  have hfi : Function.Involutive f := by
    intro s
    obtain ⟨x, y, _, _, hxy, hs, ht'⟩ := hf s
    obtain ⟨u, v, _, _, huv, hs', ht''⟩ := hf (f s)
    obtain ⟨_, hx, hy, _⟩ := L.dual_pair ha ht x y
    apply Subtype.ext
    rw [ht'', hs]
    rcases pair_ext huv (hs'.symm.trans ht') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hx, hy]
    · rw [L.commutative_of_exponent_two ha ht, hx, hy, Finset.pair_comm]
  have hfix : ∃ s, f s = s := by
    by_contra! hn
    have he := even_of_free_involution f hfi hn
    have hP : Nat.card P = (Nat.card Q - 1).choose 2 := by
      simp only [P, pairs, V, Nat.card_eq_fintype_card, Fintype.card_coe,
        card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
    obtain ⟨n, hc⟩ := L.card_power_two_of_exponent_two ha ht
    match n with
    | 0 | 1 => rw [hc] at hcard; simp at hcard
    | n+2 =>
      rw [hP, hc, pow_add, pow_two, Nat.mul_comm] at he
      exact odd_pairs (pow_pos (by decide : 0 < 2) n) he
  obtain ⟨s, hs⟩ := hfix
  obtain ⟨x,y,hx,hy,hxy,h1,h2⟩ := hf s
  rw [hs, h1] at h2
  refine ⟨x,y,hx,hy,hxy,?_⟩
  have hm := (L.dual_pair ha ht x y).2.2.2
  rcases pair_ext hxy h2 with ⟨p,q⟩ | ⟨p,q⟩
  · rw [← p, ← q] at hm
    exact hm
  · rw [← p, ← q, L.diamond_comm ha ht] at hm
    exact hm

/-- Transitivity on unordered pairs of distinct nonidentity elements. -/
def PairHomogeneous : Prop :=
  ∀ x y : Q, x ≠ L.e → y ≠ L.e → x ≠ y →
    ∀ s t : Q, s ≠ L.e → t ≠ L.e → s ≠ t →
      ∃ g : Perm Q, L.IsAut g ∧ ((g x = s ∧ g y = t) ∨ (g x = t ∧ g y = s))

/-- No classification of transitive linear groups is needed here. -/
theorem mul_eq_diamond_of_pairHomogeneous [Finite Q] (hp : L.PairHomogeneous)
    (x y : Q) : x ⋆ y = x ◇ y := by
  classical
  let := Fintype.ofFinite Q
  by_cases hx : x = L.e
  · rw [hx, L.one_mul, L.diamond_comm ha ht, L.diamond_e ht]
  by_cases hy : y = L.e
  · rw [hy, L.mul_one, L.diamond_e ht]
  by_cases hxy : x = y
  · rw [hxy, ht, L.diamond_square ha ht]
  have hcard : 2 < Nat.card Q := by
    have h : ({x,y,L.e} : Finset Q).card = 3 := by simp [hxy, hx, hy]
    have h' := card_le_univ ({x,y,L.e} : Finset Q)
    rw [h] at h'
    rw [Nat.card_eq_fintype_card]
    exact h'
  obtain ⟨s,t,hs,hne,hst,h⟩ := L.exists_diamond_agreement ha ht hcard
  obtain ⟨g,hg,htg⟩ := hp s t hs hne hst x y hx hy hxy
  have h' := congrArg g h.symm
  rw [hg, L.map_diamond hg] at h'
  rcases htg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h'
  · rw [L.commutative_of_exponent_two ha ht, L.diamond_comm ha ht]
    exact h'

/-- In exponent two, an automorphism group transitive on unordered nonidentity
pairs forces associativity. This includes the parabolic action of the projective
special linear group at a Mersenne prime. -/
theorem associative_of_pairHomogeneous [Finite Q] (hp : L.PairHomogeneous) :
    L.Associative := by
  intro x y z
  simp only [L.mul_eq_diamond_of_pairHomogeneous ha ht hp, L.diamond_assoc ha ht]

end Palomar.Loop
