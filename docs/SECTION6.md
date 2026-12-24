# Lean proofs for the revised Section 6

These checks state the results of [Section 6](Proof.pdf#page=15) with the variables,
conjugations and hypotheses used in the text. They reuse the proof library and do
not enter the import tree of `Solution`. The other new block checks the
[examples of orders 6 and 16](DIHEDRAL.md). Both blocks are distributed under
the repository's Apache-2.0 license.

To check these two files independently, run the following from the project root.

```sh
lake build Palomar.InnerSquare Palomar.Parity Palomar.Powers Palomar.Simplicity Mathlib.Data.ZMod.Basic Mathlib.Data.Fintype.Prod Mathlib.Tactic.Ring
python3 scripts/check_index.py --section6
```

After building `Solution`, `python3 scripts/check_index.py --lean` includes the same checks.
The script extracts each Lean block, elaborates it as a module, checks the axiom reports
against the expected declaration names and permits only `propext`, `Classical.choice`
and `Quot.sound`.

| Result | Declaration in `Palomar.Loop` | Correspondence |
| --- | --- | --- |
| Lemma 6.1(a) | `orbit_factor`, `orbit_at_pair` | Identify $s=R_{u(c)}R_c^{-1}$ with $uP_{cb}$ and prove both formulas for integer powers. |
| Lemma 6.1(b) | `coordinates_at_pair` | Evaluate $\xi$ at $c$ and $e$, and prove that it commutes with $u^2$. |
| Lemma 6.2 | `shift_at_pair`, `shift_centralizes_rotations` | Prove both point identities, commutation with every square and centralization of the odd rotations. |
| Lemma 6.3 | `shift_odd_of_nontrivial_inversion` | Derive the library's noncommutativity hypothesis from the printed assumptions. |
| Proposition 6.4 | `exchange_at_pair`, `exchange_central` | Prove the two equalities with the indicated commutator orientation and the membership in $Z_t$. |
| Lemma 6.5 | `squares_fix` | Prove normality of the subgroup and that every member fixes $c$. |
| Theorem 6.6 | `translation_squares` | Give the left and right translation identities together. |

The point calculation in `shift_at_pair` follows [InnerEven.lean](../Palomar/InnerEven.lean).
The membership proof in `exchange_central` uses [InnerSquare.lean](../Palomar/InnerSquare.lean).

```lean
module

public import Palomar.InnerEven
public import Palomar.InnerSquare
public import Palomar.Parity

/-! The two parts of Lemma 6.1, with the variables chosen as in the paper. -/

@[expose] public section

namespace Palomar.Loop

open Equiv
open scoped commutatorElement

variable {Q : Type*} (L : Loop Q) (ha : L.Automorphic)
    {c b : Q} (hc : L.inv c = c) (hb : L.inv b = b)
include hc hb

private theorem orbit_data :
    let u := L.coreStep ha b * L.coreStep ha c
    u ∈ L.inn ∧ Commute u (L.coreStep ha (L.mul c b)) := by
  let u := L.coreStep ha b * L.coreStep ha c
  have hm : u ∈ L.inn := L.inn.mul_mem (L.coreStep_mem_inn ha hb) (L.coreStep_mem_inn ha hc)
  have hu : u (L.mul c b) = L.mul c b := by
    have hu' : u = L.label ha b * L.label ha c := by
      unfold u
      conv_lhs => arg 2; rw [mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc)]
      simp only [coreStep, mul_inv_rev, label_inv, mul_assoc, mul_inv_cancel_left]
    rw [hu']
    exact L.labels_fix_product ha hc hb
  exact ⟨hm,mul_inv_eq_iff_eq_mul.mp
    ((L.coreStep_equivariant ha hm _).symm.trans (congrArg _ hu))⟩

/-- Lemma 6.1(a). Transport along the orbit, including negative powers. -/
private theorem orbit_product (i : ℤ) :
    let u := L.coreStep ha b * L.coreStep ha c
    let s := u * L.coreStep ha (L.mul c b)
    L.right ((u ^ i) c) = s ^ i * L.right c := by
  obtain ⟨hu,h⟩ := L.orbit_data ha hc hb
  have hX := (L.step_product_conj ha hc b).symm
  have hi := L.coreStep_inverted ha (L.mul c b)
  dsimp only
  cases i with
  | ofNat j =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using L.right_orbit ha hc hu hX hi h j
  | negSucc j =>
    have hX' := congrArg Inv.inv hX
    rw [mul_inv_rev, mul_inv_rev, _root_.inv_inv, ← mul_assoc] at hX'
    have hi' := congrArg Inv.inv hi
    rw [mul_inv_rev, mul_inv_rev, _root_.inv_inv, ← mul_assoc] at hi'
    have hn := L.right_orbit ha hc (L.inn.inv_mem hu) hX' hi' h.inv_left.inv_right (j+1)
    rw [h.inv_left.inv_right.eq, ← mul_inv_rev] at hn
    simpa only [zpow_negSucc,inv_pow] using hn

/-- Identifies the two definitions of s used in Sections 6 and 7. -/
theorem orbit_factor :
    let u := L.coreStep ha b * L.coreStep ha c
    L.right (u c) * (L.right c)⁻¹ = u * L.coreStep ha (L.mul c b) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  simpa only [zpow_one] using L.orbit_product ha hc hb 1

/-- Lemma 6.1(a), with s defined directly by right translations. -/
theorem orbit_at_pair (i : ℤ) :
    let u := L.coreStep ha b * L.coreStep ha c
    let s := L.right (u c) * (L.right c)⁻¹
    L.right ((u ^ i) c) = s ^ i * L.right c ∧
      ∀ z, (s ^ i) (L.mul z c) = L.mul z ((u ^ i) c) := by
  dsimp only
  rw [L.orbit_factor ha hc hb]
  have h := L.orbit_product ha hc hb i
  exact ⟨h,fun z => (Equiv.congr_fun h z).symm⟩

/-- Lemma 6.1(b). Express the same permutation in coordinates based at z. -/
theorem coordinates_at_pair (z : Q) :
    let u := L.coreStep ha b * L.coreStep ha c
    let s := L.right (u c) * (L.right c)⁻¹
    let ξ := (L.left z)⁻¹ * s * L.left z
    ξ c = u c ∧ ξ L.e = L.shiftInner c z ((L.left c)⁻¹ (u c)) ∧
      Commute ξ (u ^ 2) := by
  obtain ⟨hu,h⟩ := L.orbit_data ha hc hb
  obtain ⟨hs,hc',he⟩ := L.displacement_shift_sq ha hc hu (L.step_product_conj ha hc b).symm
    (L.coreStep_inverted ha _) h z
  dsimp only
  rw [L.orbit_factor ha hc hb]
  exact ⟨hc',he,hs⟩

/-- Lemma 6.2. Include the two point identities used again in Section 7. -/
theorem shift_at_pair (x : Q) :
    let t := L.coreStep ha c
    let u := L.coreStep ha b * t
    let s := L.right (u c) * (L.right c)⁻¹
    let w := ((L.left x)⁻¹ * s * L.left x) L.e
    let α := L.shiftInner c x
    t w = L.inv w ∧ L.twist w = α * u ^ 2 * α⁻¹ ∧ Commute ⁅t,α⁻¹⁆ (u ^ 2) := by
  let t := L.coreStep ha c
  let u := L.coreStep ha b * t
  let s := L.right (u c) * (L.right c)⁻¹
  let g := (L.left x)⁻¹ * s * L.left x
  let d := L.label ha c
  have hu : u ∈ L.inn := (L.orbit_data ha hc hb).1
  have hg : g ∈ L.mlt := L.mlt.mul_mem (L.mlt.mul_mem (L.mlt.inv_mem (L.left_mem _))
    (L.mlt.mul_mem (L.right_mem _) (L.mlt.inv_mem (L.right_mem _)))) (L.left_mem _)
  obtain ⟨hc',he,hcomm⟩ := L.coordinates_at_pair ha hc hb x
  have ht : t * u * t⁻¹ = u⁻¹ := by
    unfold u t
    rw [mul_assoc (L.coreStep ha c), mul_inv_cancel_right, mul_inv_rev,
      ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hc),
      ← mul_eq_one_iff_eq_inv.mp (L.coreStep_mul_self ha hb)]
  have hd : d L.e = L.e := by
    have h' := L.coreStep_apply_e ha c
    rw [coreStep, Perm.mul_apply, inversion_apply, L.inv_e] at h'
    exact h'.trans (by simpa only [hc] using L.mul_inv c)
  have hgd : g * d * g⁻¹ = u ^ 2 * d := by
    have h₁ : g * d * g⁻¹ = u * d * u⁻¹ := by
      unfold d
      rw [← L.label_equivariant ha hg, ← L.label_equivariant ha (L.inn_le_mlt hu), hc']
    have h₂ : d * u * d⁻¹ = u⁻¹ := by
      unfold d
      unfold t at ht
      rw [coreStep, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (L.inversion ha),
        ← mul_assoc (L.inversion ha * u),
        (L.commute_inversion ha (L.inn_le_mlt hu) (L.inn_fix hu)).symm.mul_inv_cancel,
        ← mul_assoc] at ht
      exact ht
    rw [h₁, mul_assoc, mul_inv_eq_iff_eq_mul.mp
      (show d * u⁻¹ * d⁻¹ = u by rw [← conj_inv, h₂, _root_.inv_inv]), sq, mul_assoc u u d]
  have hfix : d (g L.e) = g L.e := by
    have h₁ := Equiv.congr_fun (mul_inv_eq_iff_eq_mul.mp hgd) L.e
    have h₂ := Equiv.congr_fun hcomm.eq L.e
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hd] at h₁
    rw [Perm.mul_apply, Perm.mul_apply, L.inn_fix (L.inn.pow_mem hu 2)] at h₂
    exact (u ^ 2 : Perm Q).injective (h₁.symm.trans h₂)
  have htw : L.coreStep ha c (g L.e) = L.inv (g L.e) := by
    have hJ : Commute (L.inversion ha) d :=
      mul_inv_eq_iff_eq_mul.mp ((L.label_inversion ha c).symm.trans (congrArg _ hc))
    change (d * L.inversion ha) (g L.e) = L.inversion ha (g L.e)
    rw [hJ.symm.eq, Perm.mul_apply, hfix]
  have hw : L.twist (g L.e) = L.shiftInner c x * u ^ 2 * (L.shiftInner c x)⁻¹ := by
    rw [he, L.twist_equivariant ha (L.shiftInner_mem c x), L.twist_odd_quotient ha hc hu ht]
  refine ⟨htw,hw,?_⟩
  rw [commutatorElement_def,_root_.inv_inv,inv_eq_of_mul_eq_one_right (L.coreStep_mul_self ha hc)]
  exact L.shift_difference_commutes ha hc hb x

omit hb in
/-- Lemma 6.3 with the hypotheses as printed, allowing c = e. -/
theorem shift_odd_of_nontrivial_inversion [Finite Q] (hs : L.Simple)
    (he : Even (Nat.card Q)) (hj : L.inversion ha ≠ 1) (z : Q) :
    Odd (orderOf ⁅L.coreStep ha c,(L.shiftInner c z)⁻¹⁆) := by
  obtain ⟨a,hne,hsq⟩ := L.involution_of_even ha he
  have hnc := L.not_commutative_of_involution ha hs hj hne hsq
  rw [commutatorElement_def,_root_.inv_inv,inv_eq_of_mul_eq_one_right (L.coreStep_mul_self ha hc)]
  exact L.shift_difference_odd ha hc hs he hnc z

/-- Proposition 6.4. The exchange identity in the orientation of the paper. -/
theorem exchange_at_pair :
    let t := L.coreStep ha c
    let α := L.shiftInner c (L.mul b c)
    let h := L.left c ^ 2
    ⁅L.left b ^ 2,t⁆ = ⁅L.coreStep ha b,h⁆ ∧
    ⁅L.left b ^ 2,t⁆ = h * ⁅t,α⁻¹⁆ * h⁻¹ := by
  refine ⟨L.square_step_exchange ha hb hc,?_⟩
  rw [L.square_step_exchange ha hb hc,← commutatorElement_inv,
      L.square_step_commutator ha hc hb,← conj_inv,_root_.inv_inv,
      commutatorElement_def,_root_.inv_inv,inv_eq_of_mul_eq_one_right (L.coreStep_mul_self ha hc)]

omit hb in
/-- Theorem 6.6 with both translations and the printed hypothesis on inversion. -/
theorem translation_squares [Finite Q] (hs : L.Simple)
    (he : Even (Nat.card Q)) (hj : L.inversion ha ≠ 1) :
    L.left c ^ 2 = 1 ∧ L.right c ^ 2 = 1 := by
  obtain ⟨a,hne,hsq⟩ := L.involution_of_even ha he
  have hnc := L.not_commutative_of_involution ha hs hj hne hsq
  have hl := L.left_square_of_involution ha hc hs he hnc
  exact ⟨hl,(L.involution_right_sq ha hc).trans hl⟩

omit hb in
/-- The final assertion of Lemma 6.2 requires no simplicity assumption. -/
theorem shift_centralizes_rotations (z : Q) {u : Perm Q} (hu : u ∈ L.inn)
    (ht : L.coreStep ha c * u * (L.coreStep ha c)⁻¹ = u⁻¹) (ho : Odd (orderOf u)) :
    Commute ⁅L.coreStep ha c,(L.shiftInner c z)⁻¹⁆ u := by
  obtain ⟨d,hd,hdu,-⟩ := L.odd_inner_pair ha hc hu ht ho
  have hs := (L.shift_at_pair ha hc hd z).2.2
  rw [← hdu] at hs
  obtain ⟨i,hi⟩ := ho.exists_bit1
  have hx : (u ^ 2) ^ (i+1) = u := by
    rw [← pow_mul, show 2*(i+1) = orderOf u + 1 by omega, pow_succ, pow_orderOf_eq_one,
      _root_.one_mul]
  exact hx ▸ hs.pow_right (i+1)

/-- The membership in Z_t asserted in Proposition 6.4. -/
theorem exchange_central [Finite Q] (hs : L.Simple)
    (he : Even (Nat.card Q)) (hj : L.inversion ha ≠ 1) :
    let g : L.inn := ⟨L.left b ^ 2, L.left_sq_mem hb⟩
    ⁅g,L.innerStep ha hc⁆ ∈ InvolutionDisplacement.centralOdd (L.innerStep ha hc) := by
  obtain ⟨a,hne,hsq⟩ := L.involution_of_even ha he
  have hnc := L.not_commutative_of_involution ha hs hj hne hsq
  let g : L.inn := ⟨L.left b ^ 2, L.left_sq_mem hb⟩
  have eq : (⁅g,L.innerStep ha hc⁆ : L.inn).val = ⁅L.left b ^ 2,L.coreStep ha c⁆ := rfl
  refine ⟨⟨Difference.inverted (L.innerStep_sq ha hc) g, ?_⟩, ?_⟩
  · rw [← Subgroup.orderOf_coe, eq]
    exact L.square_step_odd ha hb hc hs he hnc
  · rintro u ⟨ht,ho⟩
    have hu := L.square_step_centralizes ha hc hb u.property
      (congrArg Subtype.val ht) ((Subgroup.orderOf_coe u).symm ▸ ho)
    suffices Commute (⁅g,L.innerStep ha hc⁆ : L.inn).val u.val from Subtype.ext this.eq
    rw [eq, L.square_step_exchange ha hb hc, ← commutatorElement_inv]
    exact hu.inv_left

omit hb in
/-- Lemma 6.5, including the fixed point conclusion. -/
theorem squares_fix [Finite Q] (hs : L.Simple) (he : Even (Nat.card Q))
    (hj : L.inversion ha ≠ 1) :
    (Subgroup.closure L.involutionSquares).Normal ∧
    ∀ g ∈ Subgroup.closure L.involutionSquares, g.val c = c := by
  obtain ⟨a,hne,hsq⟩ := L.involution_of_even ha he
  have hnc := L.not_commutative_of_involution ha hs hj hne hsq
  refine ⟨L.involutionSquares_normal ha,?_⟩
  intro g hg
  exact (L.commute_innerStep_iff ha hs hj hc g).mp
    (Subgroup.mem_centralizer_singleton_iff.mp
      (L.central_involutionSquares ha hc hs he hnc hg)).symm

#print axioms shift_centralizes_rotations
#print axioms exchange_central
#print axioms squares_fix
#print axioms orbit_factor
#print axioms shift_at_pair
#print axioms exchange_at_pair
#print axioms translation_squares
#print axioms shift_odd_of_nontrivial_inversion
#print axioms orbit_at_pair
#print axioms coordinates_at_pair

end Palomar.Loop
```
