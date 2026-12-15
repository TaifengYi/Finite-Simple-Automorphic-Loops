module

public import Palomar.BlocksTen

/-!
# A ten-letter obstruction for a simple group on an involution class

Let the group act doubly transitively on ten auxiliary letters, with every
involution fixing exactly two. A centralizer orbit for the full automorphism
group must then be the entire ten-letter set. The orbits for the inner
centralizer form blocks for that transitive action. Their possible lengths
are 1, 2, 5 and 10. The first two contradict the involution data, the
third contradicts the bisection obstruction, and the last can be tested
by the orders of subgroups in the original simple group.
-/

@[expose] public section

open Equiv MulAction Subgroup
open scoped Pointwise

namespace Palomar

/-- On a finite set of even size, an involution has an even number of fixed points. -/
theorem even_fixed_of_square {A : Type*} [Fintype A] (hn : 2 ∣ Fintype.card A)
    (p : Perm A) (hp : p * p = 1) : 2 ∣ (fixedBy A p).ncard := by
  classical
  change 2 ∣ Nat.card (Function.fixedPoints p)
  rw [Nat.card_eq_fintype_card, p.card_fixedPoints,
    Perm.cycleType_of_pow_prime_eq_one (show p ^ 2 = 1 by rw [sq, hp]),
    Multiset.sum_replicate, smul_eq_mul]
  exact Nat.dvd_sub hn (dvd_mul_left _ _)

namespace Loop.OrbitData

variable {K A Q : Type*} [Group K]

/-- The centralizer of the automorphism inside the original group. -/
def innerCentralizer (j : MulAut K) : Subgroup K :=
  j.toMonoidHom.eqLocus (MonoidHom.id _)

theorem innerCentralizer_mem {j : MulAut K} {k : K} : k ∈ innerCentralizer j ↔ j k = k :=
  Iff.rfl

theorem innerCentralizer_involution [Fintype K] (hn : 2 ∣ Fintype.card K)
    {j : MulAut K} (hj : j * j = 1) :
    ∃ k : innerCentralizer j, orderOf k = 2 := by
  classical
  have he : 2 ∣ Nat.card (innerCentralizer j) :=
    even_fixed_of_square hn j.toEquiv (congrArg MulEquiv.toEquiv hj)
  rw [Nat.card_eq_fintype_card] at he
  exact exists_prime_orderOf_dvd_card 2 he

variable [Fintype A] [MulAction K A]

/-- A nontrivial group of permutations all of whose orbits have size
two has exponent two. -/
private theorem square_of_two_orbits [FaithfulSMul K A] (H : Subgroup K)
    (ho : ∀ i : A, (orbit H i).ncard = 2) (g : H) : g * g = 1 := by
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
  intro i
  change (g * g) • i = (1 : H) • i
  rw [mul_smul, one_smul]
  by_cases hi : g • i = i
  · rw [hi, hi]
  have he : ({g • i, i} : Set A) = orbit H i :=
    Set.eq_of_subset_of_ncard_le (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨mem_orbit i g, mem_orbit_self i⟩)
      (by rw [Set.ncard_pair hi, ho])
  have hmem : g • (g • i) ∈ orbit H i := by rw [← mul_smul]; exact mem_orbit i _
  rw [← he] at hmem
  exact (Set.mem_insert_iff.mp hmem).resolve_left (fun h => hi ((MulAction.injective g) h))

/-- Counting fixed pairs rules out length two for all the orbits.
A nonidentity element would fix two letters, whereas each letter
would have a stabilizer of order exactly half the group order. -/
private theorem no_two_orbits [FaithfulSMul K A] [Fintype K]
    (hn : Fintype.card A = 10) (H : Subgroup K)
    (hfix : ∀ k : K, orderOf k = 2 → (fixedBy A k).ncard = 2)
    (ho : ∀ i : A, (orbit H i).ncard = 2) : False := by
  classical
  have hsf (g : H) : ∑ i : A, (if g • i = i then 1 else 0) =
      2 + if g = 1 then 8 else 0 := by
    by_cases hg : g = 1
    · subst g
      simp [hn]
    rw [ite_eq_right hg, add_zero]
    have h2 := square_of_two_orbits H ho g
    have ho' : orderOf (g : K) = 2 := by
      rw [Subgroup.orderOf_coe]
      exact orderOf_eq_prime (by rw [sq, h2]) hg
    have hc := hfix (g : K) ho'
    change Nat.card {i : A // g • i = i} = 2 at hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    simpa only [Finset.sum_boole, Nat.cast_id] using hc
  have hst (i : A) : 2 * (∑ g : H, if g • i = i then 1 else 0) = Fintype.card H := by
    have h := card_orbit_mul_card_stabilizer_eq_card_group H i
    rw [← Nat.card_eq_fintype_card (α := orbit H i), Nat.card_coe_set_eq, ho i] at h
    change 2 * Fintype.card {g : H // g • i = i} = Fintype.card H at h
    rw [Fintype.card_subtype] at h
    simpa only [Finset.sum_boole, Nat.cast_id] using h
  have hsum : 10 * Fintype.card H = 2 * (Fintype.card H * 2 + 8) := by
    calc
      _ = ∑ i : A, 2 * (∑ g : H, if g • i = i then 1 else 0) := by simp_rw [hst]; simp [hn]
      _ = 2 * (∑ g : H, ∑ i : A, if g • i = i then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by simp [hsf, Finset.sum_add_distrib]
  omega

variable [MulAction (MulAut K) A] {j : MulAut K}

private theorem centralizer_preserves {a : MulAut K} (ha : Commute a j)
    {k : K} (hk : k ∈ innerCentralizer j) : a k ∈ innerCentralizer j := by
  rw [innerCentralizer_mem, ← MulAut.mul_apply, ← ha.eq, MulAut.mul_apply,
    innerCentralizer_mem.mp hk]

omit [Fintype A] in
theorem centralizer_orbit (hc : Compatible K A)
    {a : MulAut K} (ha : Commute a j) (i : A) :
    a • orbit (innerCentralizer j) i = orbit (innerCentralizer j) (a • i) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨a k, centralizer_preserves ha k.2⟩, (hc.transport_point a k i).symm⟩
  · rintro ⟨k, rfl⟩
    let l : innerCentralizer j := ⟨a⁻¹ k, centralizer_preserves ha.inv_left k.2⟩
    refine ⟨l • i, mem_orbit i l, ?_⟩
    change a • (a⁻¹ k • i) = (k : K) • (a • i)
    rw [hc.transport_point, MulAut.apply_inv_self]

omit [Fintype A] in
theorem centralizer_block (hc : Compatible K A) (j : MulAut K) (i : A) :
    IsBlock (centralizer {j}) (orbit (innerCentralizer j) i) := by
  apply isBlock_iff_smul_eq_or_disjoint.mpr
  intro a
  change (a : MulAut K) • orbit (innerCentralizer j) i = _ ∨
    Disjoint ((a : MulAut K) • orbit (innerCentralizer j) i) _
  rw [centralizer_orbit hc (mem_centralizer_singleton_iff.mp a.2)]
  by_cases he : orbit (innerCentralizer j) ((a : MulAut K) • i) = orbit (innerCentralizer j) i
  · exact Or.inl he
  exact Or.inr (Set.disjoint_left.mpr fun _ hx hy =>
    he ((orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hy)))


private theorem not_nine_dvd {m : ℕ} (h₁ : 1 < m) (h₂ : m < 9) :
    ¬ 9 ∣ m * (m - 1) := by
  have h : ∀ t : Fin 9, 1 < t.val → ¬ 9 ∣ t.val * (t.val - 1) := by decide
  exact h ⟨m, h₂⟩ h₁

variable [Fintype K] [IsMultiplyPretransitive K A 2] [FaithfulSMul K A]
  {L : Loop Q} {d : Q → MulAut K} {P : MulAut K → Prop}

/-- On ten letters, a nontrivial inversion label cannot have any fixed
letters. Parity excludes a singleton fixed set. -/
theorem ten_no_fix (h : L.OrbitData j d P) (hc : Compatible K A)
    (hn : Fintype.card A = 10) (hj : j ≠ 1) (hj2 : j * j = 1) :
    ∀ i : A, j • i ≠ i := by
  intro i hi
  have hpos : 0 < (fixedBy A j).ncard :=
    (Set.ncard_pos (fixedBy A j).toFinite).mpr ⟨i, hi⟩
  have hproper : fixedBy A j ≠ Set.univ := by
    intro he
    have hfix (x : A) : j • x = x := mem_fixedBy.mp (by rw [he]; trivial)
    apply hj
    ext k
    apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
    intro x
    simpa only [hfix, MulAut.one_apply] using (hc.transport_point j k x).symm
  have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hproper)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
  have hev : 2 ∣ (fixedBy A j).ncard :=
    even_fixed_of_square (show 2 ∣ Fintype.card A by omega) ((toPermHom (MulAut K) A) j)
      (by rw [← map_mul (toPermHom (MulAut K) A), hj2, map_one])
  have hd := h.fixed_divisibility hc hpos hlt
  rw [hn] at hd
  exact not_nine_dvd (by omega) (by omega) hd

omit [FaithfulSMul K A] in
/-- The full centralizer is forced to be transitive, since its orbits
and their complements would otherwise have at least two letters. -/
theorem ten_centralizer_transitive (h : L.OrbitData j d P) (hc : Compatible K A)
    (hn : Fintype.card A = 10) (hm : ∀ i : A, j • i ≠ i) :
    IsPretransitive (centralizer {j}) A := by
  let U := centralizer {j}
  let t : U := ⟨j, mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
  constructor
  intro i x
  change x ∈ orbit U i
  by_contra hx
  let s := orbit U i
  have hlow : 1 < s.ncard :=
    (Set.one_lt_ncard_iff s.toFinite).mpr ⟨t • i, i, mem_orbit i t, mem_orbit_self i, hm i⟩
  have htx : t • x ∉ s := by
    intro htx
    have he := mapsTo_smul_orbit t⁻¹ i htx
    exact hx (by simpa using he)
  have hhigh : 1 < sᶜ.ncard :=
    (Set.one_lt_ncard_iff sᶜ.toFinite).mpr ⟨t • x, x, htx, hx, hm x⟩
  have hs : ∀ a : MulAut K, Commute a j → a • s = s := fun a ha =>
    smul_orbit (⟨a, mem_centralizer_singleton_iff.mpr ha⟩ : U) i
  have hcard := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card] at hcard
  have hd := h.auxiliary_divisibility hc s hs (by omega) (by omega)
  rw [hn] at hd
  exact not_nine_dvd hlow (by omega) hd

/-- A ten-letter action satisfying these elementary fixed-point conditions
rules out the conjugation model. -/
theorem no_ten_action [IsSimpleGroup K] (h : L.OrbitData j d P) (hc : Compatible K A)
    (hn : Fintype.card A = 10) (heven : 2 ∣ Fintype.card K)
    (hnK : ¬ IsMulCommutative K) (hj : j ≠ 1)
    (hfix : ∀ k : K, orderOf k = 2 → (fixedBy A k).ncard = 2)
    (hproper : (∀ i : A, j • i ≠ i) → ¬ IsPretransitive (innerCentralizer j) A) : False := by
  have hj2 := h.induced_square hnK hj
  have hm := h.ten_no_fix hc hn hj hj2
  have hU := h.ten_centralizer_transitive hc hn hm
  let C := innerCentralizer j
  let U := centralizer {j}
  obtain ⟨k, hk⟩ := innerCentralizer_involution heven hj2
  obtain ⟨i, hi⟩ : ∃ i : A, k • i ≠ i := by
    by_contra! hfix
    have he : k = 1 := Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := A)
      (fun x => (hfix x).trans (one_smul K x).symm))
    rw [he, orderOf_one] at hk
    contradiction
  let s := orbit C i
  have hblock := centralizer_block hc j i
  have hsize := hblock.ncard_block_mul_ncard_orbit_eq ⟨i, mem_orbit_self i⟩
  rw [Nat.card_eq_fintype_card, hn] at hsize
  have hd : s.ncard ∣ 10 := ⟨_, hsize.symm⟩
  have hlow : 1 < s.ncard :=
    (Set.one_lt_ncard_iff s.toFinite).mpr ⟨k • i, i, mem_orbit i k, mem_orbit_self i, hi⟩
  have hne : s ≠ Set.univ := fun e => hproper hm
    ((isPretransitive_iff_orbit_eq_univ i).mpr e)
  have hlt := Set.ncard_lt_card hne
  rw [Nat.card_eq_fintype_card, hn] at hlt
  have hcases : s.ncard = 2 ∨ s.ncard = 5 := by
    have hall : ∀ t : Fin 10, 1 < t.val → t.val ∣ 10 → t.val = 2 ∨ t.val = 5 := by decide
    exact hall ⟨s.ncard, hlt⟩ hlow hd
  rcases hcases with h2 | h5
  · refine no_two_orbits hn C hfix ?_
    intro x
    obtain ⟨a, rfl⟩ := hU.exists_smul_eq i x
    change (orbit C ((a : MulAut K) • i)).ncard = 2
    rw [← centralizer_orbit hc (mem_centralizer_singleton_iff.mp a.2), Set.ncard_smul_set]
    exact h2
  · refine h.no_bisection hc hn s h5 ?_ ?_
    · intro t hcomm
      have ht : t ∈ C := inner_injective hnK ((conjugate_inner j t).symm.trans
        (mul_inv_eq_iff_eq_mul.mpr hcomm.eq.symm))
      exact smul_orbit (⟨t, ht⟩ : C) i
    · intro a ha
      rcases hblock.smul_eq_or_disjoint (⟨a, mem_centralizer_singleton_iff.mpr ha⟩ : U)
          with he | hd'
      · exact Or.inl he
      right
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · exact fun x hx hx' => Set.disjoint_left.mp hd' hx hx'
      · rw [Set.ncard_smul_set]
        have hsum := Set.ncard_add_ncard_compl s
        rw [Nat.card_eq_fintype_card, hn] at hsum
        omega

end Loop.OrbitData
end Palomar
