/- Split from AxiomMath/CFSG (QiuzhenCFSG) PFsection3_5 for the Palomar source limit. -/
module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection3.PFsection3_5First

open CFSG

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section3

universe v
universe u
open Section1 Section2 Section3


public theorem internalDirectProduct_swap
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : Section2.IsInternalDirectProduct C H K) :
    Section2.IsInternalDirectProduct C K H where
  left_le := h.right_le
  right_le := h.left_le
  commute := by
    intro k hk h0 hh0
    exact (h.commute h0 hh0 k hk).symm
  inf_eq_bot := by
    rw [inf_comm, h.inf_eq_bot]
  mul_surjective := by
    intro c hc
    rcases h.mul_surjective c hc with ⟨h0, hh0, k, hk, hc_eq⟩
    exact ⟨k, hk, h0, hh0, by
      calc
        c = h0 * k := hc_eq
        _ = k * h0 := h.commute h0 hh0 k hk⟩

public theorem cyclicTISet_swap
    {G : Type u} [Group G] (W1 W2 W : Subgroup G) :
    cyclicTISet W2 W1 W = cyclicTISet W1 W2 W := by
  ext g
  simp [cyclicTISet, Set.mem_union, or_comm]

public theorem hypothesis_3_1_statement_swap
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    (h : hypothesis_3_1_statement W1 W2 W) :
    hypothesis_3_1_statement W2 W1 W := by
  change isCyclicTIHypothesis W1 W2 W at h
  change isCyclicTIHypothesis W2 W1 W
  rcases h with ⟨hW1, hW2, hIP, hcyc, hodd, hcard1, hcard2, hTI⟩
  refine ⟨hW2, hW1, internalDirectProduct_swap hIP, hcyc, hodd,
    hcard2, hcard1, ?_⟩
  simpa [cyclicTISet_swap W1 W2 W] using hTI

public theorem notation_3_3_statement_swap
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω) :
    notation_3_3_statement W2 W1 W J I j0 i0 (fun j i => ω i j) := by
  change OmegaSystem W1 W2 W I J i0 j0 ω at hω
  change OmegaSystem W2 W1 W J I j0 i0 (fun j i => ω i j)
  refine
    { card_left := hω.card_right
      card_right := hω.card_left
      principal := hω.principal
      left_kernel := hω.right_kernel
      right_kernel := hω.left_kernel
      left_kernel_exact := hω.right_kernel_exact
      right_kernel_exact := hω.left_kernel_exact
      product := ?_
      degree_one := by
        intro j i
        exact hω.degree_one i j
      is_class := by
        intro j i
        exact hω.is_class i j
      irreducible := by
        intro j i
        exact hω.irreducible i j
      orthonormal := ?_
      pairwise_eq := ?_
      all_irreducibles := ?_ }
  · intro j i x
    rw [hω.product i j x]
    ring
  · intro p q
    have hbase := hω.orthonormal (p.2, p.1) (q.2, q.1)
    rcases p with ⟨pj, pi⟩
    rcases q with ⟨qj, qi⟩
    simpa [Prod.ext_iff, and_comm] using hbase
  · intro j j' i i' heq
    have hpair := hω.pairwise_eq (i := i) (i' := i') (j := j) (j' := j') heq
    exact ⟨hpair.2, hpair.1⟩
  · intro χ hχ
    rcases hω.all_irreducibles χ hχ with ⟨i, j, rfl⟩
    exact ⟨j, i, rfl⟩

public theorem alphaIJ_swap_eq
    {G : Type u} [Group G] (W : Subgroup G)
    {I J : Type*} {i0 : I} {j0 : J}
    (ω : I → J → Section1.ClassFunction W) (i : I) (j : J) :
    alphaIJ W j0 i0 (fun j i => ω i j) j i =
      alphaIJ W i0 j0 ω i j := by
  ext x
  simp [alphaIJ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

public theorem betaIJ_swap_eq
    {G : Type u} [Group G] [Finite G] (W : Subgroup G)
    {I J : Type*} {i0 : I} {j0 : J}
    (ω : I → J → Section1.ClassFunction W) (i : I) (j : J) :
    betaIJ W j0 i0 (fun j i => ω i j) j i =
      betaIJ W i0 j0 ω i j := by
  simp [betaIJ, alphaIJ_swap_eq W ω i j]

public theorem betaIJCoeff_swap_apply
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (i : I) (j : J) (k : ι) :
    betaIJCoeff
        (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I) (ι := ι)
        (i0 := j0) (j0 := i0) (ω := fun j i => ω i j) (χ := χ)
        (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
        hχ j i k =
      betaIJCoeff
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
        (i0 := i0) (j0 := j0) (ω := ω) (χ := χ) h hω hχ i j k := by
  classical
  have hswap_spec :=
    irreducibleBasisCoeff_spec
      (G := G) (ι := ι) (χ := χ)
      (betaIJ W j0 i0 (fun j i => ω i j) j i)
      (fun k =>
        scalarProduct_betaIJ_irreducible_eq_int
          (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I)
          (i0 := j0) (j0 := i0) (ω := fun j i => ω i j)
          (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
          j i (ofConjClassFunction_isIrreducibleCharacterOnGroup (hχ.1 k))) k
  have horig_spec :=
    irreducibleBasisCoeff_spec
      (G := G) (ι := ι) (χ := χ)
      (betaIJ W i0 j0 ω i j)
      (fun k =>
        scalarProduct_betaIJ_irreducible_eq_int
          (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
          (i0 := i0) (j0 := j0) (ω := ω)
          h hω i j (ofConjClassFunction_isIrreducibleCharacterOnGroup (hχ.1 k))) k
  have hcast :
      ((betaIJCoeff
          (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I) (ι := ι)
          (i0 := j0) (j0 := i0) (ω := fun j i => ω i j) (χ := χ)
          (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
          hχ j i k : ℤ) : ℂ) =
        ((betaIJCoeff
          (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
          (i0 := i0) (j0 := j0) (ω := ω) (χ := χ) h hω hχ i j k : ℤ) : ℂ) := by
    dsimp [betaIJCoeff]
    rw [← hswap_spec, ← horig_spec]
    simp [betaIJ_swap_eq W ω i j]
  exact_mod_cast hcast

public theorem betaSignedMem_of_swap
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    {h : hypothesis_3_1_statement W1 W2 W}
    {hω : notation_3_3_statement W1 W2 W I J i0 j0 ω}
    {hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ}
    {i : I} {j : J} {ε : ℤ} {k : ι}
    (hmem :
      betaSignedMem
        (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I) (ι := ι)
        (i0 := j0) (j0 := i0) (ω := fun j i => ω i j) (χ := χ)
        (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
        hχ j i ε k) :
    betaSignedMem (W1 := W1) (W2 := W2) (W := W)
      (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
      (ω := ω) (χ := χ) h hω hχ i j ε k := by
  simpa [betaSignedMem, signedCoeffMem,
    betaIJCoeff_swap_apply (W1 := W1) (W2 := W2) (W := W)
      (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
      (ω := ω) (χ := χ) h hω hχ i j k] using hmem

public theorem betaSignedMem_pf354_row_common_exists
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (b : Module.Basis ι ℂ (Theory.Character.ConjClassFunction G))
    (hb : ∀ k, b k = χ k)
    (hcard : 5 ≤ Nat.card W2)
    {a : I} (ha : a ≠ i0) :
    ∃ ε x, ∀ j, j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ a j ε x := by
  classical
  rcases betaSignedMem_pf354_column_common_exists
      (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I) (ι := ι)
      (i0 := j0) (j0 := i0) (ω := fun j i => ω i j) (χ := χ)
      (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
      hχ b hb hcard ha with
    ⟨ε, x, hcommon⟩
  exact ⟨ε, x, by
    intro j hj
    exact betaSignedMem_of_swap (hcommon j hj)⟩

public theorem betaSignedMem_pf355_row_col_indices_ne_of_commons
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (b : Module.Basis ι ℂ (Theory.Character.ConjClassFunction G))
    (hb : ∀ k, b k = χ k)
    (hcard_left : 5 ≤ Nat.card W1)
    {i : I} {j q : J}
    (hi : i ≠ i0) (hj : j ≠ j0) (hq : q ≠ j0) (hjq : j ≠ q)
    {εrow εj εq : ℤ} {xrow xj xq : ι}
    (hrow : ∀ r, r ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i r εrow xrow)
    (hcolj : ∀ a, a ≠ i0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ a j εj xj)
    (hcolq : ∀ a, a ≠ i0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ a q εq xq) :
    xrow ≠ xj ∧ xrow ≠ xq := by
  classical
  rcases betaSignedMem_pf355_two_col_decomposition_supports_of_column_commons
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hi hj hq hjq hcolj hcolq with
    ⟨η, x, ηj, yj, ηq, yq, hxj, hxq, _hyj, _hyq,
      hx_ne_xj, hx_ne_xq, _hyj_ne_x, _hyj_ne_xj, _hyq_ne_x, _hyq_ne_xq⟩
  have huniq := betaSignedMem_same_left_common_unique
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hi hj hq hjq
      (hrow j hj) (hrow q hq) hxj hxq
  have hxrow : x = xrow := huniq.2
  subst x
  exact ⟨fun hbad => hx_ne_xj hbad, fun hbad => hx_ne_xq hbad⟩

public theorem betaSignedMem_global_supports_with_principal
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (b : Module.Basis ι ℂ (Theory.Character.ConjClassFunction G))
    (hb : ∀ k, b k = χ k)
    {iA : I} (hiA : iA ≠ i0) {jA : J} (hjA : jA ≠ j0)
    (εrow : I → ℤ) (κrow : I → ι)
    (εcol : J → ℤ) (κcol : J → ι)
    (εcell : I → J → ℤ) (κcell : I → J → ι)
    (hrow : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εrow i) (κrow i))
    (hcol : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εcol j) (κcol j))
    (hcell : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εcell i j) (κcell i j))
    (hdistinct : ∀ i j, i ≠ i0 → j ≠ j0 →
      κrow i ≠ κcol j ∧ κrow i ≠ κcell i j ∧ κcol j ≠ κcell i j) :
    ∃ (ε : I → J → ℤ) (κ : I → J → ι),
      Function.Injective (fun p : I × J => κ p.1 p.2) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (-(ε i j0)) (κ i j0)) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (-(ε i0 j)) (κ i0 j)) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (ε i j) (κ i j)) ∧
      (∀ i j, Section1.IsSignInt (ε i j)) ∧
      (ε i0 j0 : ℂ) • Section1.ofConjClassFunction (χ (κ i0 j0)) =
        Section1.principalCharacter G ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        κ i j0 ≠ κ i0 j ∧ κ i j0 ≠ κ i j ∧ κ i0 j ≠ κ i j) := by
  classical
  rcases exists_principal_index_of_completeFamily (G := G) (ι := ι) (χ := χ) hχ with
    ⟨k00, hk00⟩
  let ε00 : ℤ := 1
  have hε00 : Section1.IsSignInt ε00 := by
    simp [ε00, Section1.IsSignInt]
  have h00 : (ε00 : ℂ) • Section1.ofConjClassFunction (χ k00) =
      Section1.principalCharacter G := by
    simp [ε00, hk00]
  let ε : I → J → ℤ := fun i j =>
    if i = i0 then
      if j = j0 then ε00 else -εcol j
    else if j = j0 then -εrow i else εcell i j
  let κ : I → J → ι := fun i j =>
    if i = i0 then
      if j = j0 then k00 else κcol j
    else if j = j0 then κrow i else κcell i j
  have hε : ∀ i j, Section1.IsSignInt (ε i j) := by
    intro i j
    by_cases hi : i = i0
    · by_cases hj : j = j0
      · simpa [ε, hi, hj] using hε00
      · simpa [ε, hi, hj] using
          betaSignedMem_neg_sign_for_output (hcol iA j hiA hj)
    · by_cases hj : j = j0
      · simpa [ε, hi, hj] using
          betaSignedMem_neg_sign_for_output (hrow i jA hi hjA)
      · simpa [ε, hi, hj] using (hcell i j hi hj).1
  have hprincipal_ne_of_beta :
      ∀ {i j ε' k}, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j ε' k →
        k00 ≠ k := by
    intro i j ε' k hi hj hmem hkk
    subst k
    exact betaSignedMem_not_principal_index
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ hi hj hk00 hmem
  have hprincipal_ne_row : ∀ i, i ≠ i0 → k00 ≠ κrow i := by
    intro i hi
    exact hprincipal_ne_of_beta hi hjA (hrow i jA hi hjA)
  have hprincipal_ne_col : ∀ j, j ≠ j0 → k00 ≠ κcol j := by
    intro j hj
    exact hprincipal_ne_of_beta hiA hj (hcol iA j hiA hj)
  have hprincipal_ne_cell : ∀ i j, i ≠ i0 → j ≠ j0 → k00 ≠ κcell i j := by
    intro i j hi hj
    exact hprincipal_ne_of_beta hi hj (hcell i j hi hj)
  have hrow_ne_row : ∀ {i p}, i ≠ i0 → p ≠ i0 → i ≠ p → κrow i ≠ κrow p := by
    intro i p hi hp hip
    exact betaSignedMem_same_right_third_indices_ne_of_common
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hi hp hjA hip
      (hcol i jA hi hjA) (hcol p jA hp hjA)
      (hrow i jA hi hjA) (hrow p jA hp hjA)
      (hdistinct i jA hi hjA).1
  have hcol_ne_col : ∀ {j q}, j ≠ j0 → q ≠ j0 → j ≠ q → κcol j ≠ κcol q := by
    intro j q hj hq hjq
    exact betaSignedMem_same_left_third_indices_ne_of_common
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hiA hj hq hjq
      (hrow iA j hiA hj) (hrow iA q hiA hq)
      (hcol iA j hiA hj) (hcol iA q hiA hq)
      (fun hc => (hdistinct iA j hiA hj).1 hc.symm)
  have hrow_ne_cell :
      ∀ {i p j}, i ≠ i0 → p ≠ i0 → j ≠ j0 → κrow i ≠ κcell p j := by
    intro i p j hi hp hj
    by_cases hip : i = p
    · subst p
      exact (hdistinct i j hi hj).2.1
    · exact betaSignedMem_same_right_third_indices_ne_of_common
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
        (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
        h hω hχ b hb hi hp hj hip
        (hcol i j hi hj) (hcol p j hp hj)
        (hrow i j hi hj) (hcell p j hp hj)
        (hdistinct i j hi hj).1
  have hcol_ne_cell :
      ∀ {j p q}, j ≠ j0 → p ≠ i0 → q ≠ j0 → κcol j ≠ κcell p q := by
    intro j p q hj hp hq
    by_cases hjq : j = q
    · subst q
      exact (hdistinct p j hp hj).2.2
    · exact betaSignedMem_same_left_third_indices_ne_of_common
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
        (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
        h hω hχ b hb hp hj hq hjq
        (hrow p j hp hj) (hrow p q hp hq)
        (hcol p j hp hj) (hcell p q hp hq)
        (fun hc => (hdistinct p j hp hj).1 hc.symm)
  have hcell_ne_cell :
      ∀ {i j p q}, i ≠ i0 → j ≠ j0 → p ≠ i0 → q ≠ j0 →
        (i, j) ≠ (p, q) → κcell i j ≠ κcell p q := by
    intro i j p q hi hj hp hq hpq
    by_cases hip : i = p
    · subst p
      have hjq : j ≠ q := by
        intro hqj
        exact hpq (by simp [hqj])
      exact betaSignedMem_same_left_third_indices_ne_of_common
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
        (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
        h hω hχ b hb hi hj hq hjq
        (hrow i j hi hj) (hrow i q hi hq)
        (hcell i j hi hj) (hcell i q hi hq)
        (fun hc => (hdistinct i j hi hj).2.1 hc.symm)
    · by_cases hjq : j = q
      · subst q
        exact betaSignedMem_same_right_third_indices_ne_of_common
          (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
          (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
          h hω hχ b hb hi hp hj hip
          (hcol i j hi hj) (hcol p j hp hj)
          (hcell i j hi hj) (hcell p j hp hj)
          (fun hc => (hdistinct i j hi hj).2.2 hc.symm)
      · exact betaSignedMem_off_index_ne_of_disjoint_triples
          (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
          (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
          h hω hχ b hb hi hj hp hq hip hjq
          (hrow i j hi hj) (hcol i j hi hj) (hcell i j hi hj)
          (hcell p q hp hq) (hrow p q hp hq) (hcol p q hp hq)
          (hdistinct i j hi hj).1
          (hdistinct i j hi hj).2.1
          (hdistinct i j hi hj).2.2
          (fun hc => (hdistinct p q hp hq).2.1 hc.symm)
          (fun hc => (hdistinct p q hp hq).2.2 hc.symm)
          (hdistinct p q hp hq).1
          (hrow_ne_cell hi hp hq)
          (hrow_ne_row hi hp hip)
          (hdistinct i q hi hq).1
          (hcol_ne_cell hj hp hq)
          (fun hc => (hdistinct p j hp hj).1 hc.symm)
          (hcol_ne_col hj hq hjq)
          (fun hc => hrow_ne_cell hp hi hj hc.symm)
          (fun hc => hcol_ne_cell hq hi hj hc.symm)
  have hκ : Function.Injective (fun p : I × J => κ p.1 p.2) := by
    intro a c hac
    rcases a with ⟨i, j⟩
    rcases c with ⟨p, q⟩
    dsimp at hac ⊢
    by_cases hi : i = i0
    · subst i
      by_cases hj : j = j0
      · subst j
        by_cases hp : p = i0
        · subst p
          by_cases hq : q = j0
          · subst q
            rfl
          · have hbad : k00 = κcol q := by simpa [κ, hq] using hac
            exact (hprincipal_ne_col q hq hbad).elim
        · by_cases hq : q = j0
          · subst q
            have hbad : k00 = κrow p := by simpa [κ, hp] using hac
            exact (hprincipal_ne_row p hp hbad).elim
          · have hbad : k00 = κcell p q := by simpa [κ, hp, hq] using hac
            exact (hprincipal_ne_cell p q hp hq hbad).elim
      · by_cases hp : p = i0
        · subst p
          by_cases hq : q = j0
          · subst q
            have hbad : k00 = κcol j := by simpa [κ, hj] using hac.symm
            exact (hprincipal_ne_col j hj hbad).elim
          · have hcol_eq : κcol j = κcol q := by simpa [κ, hj, hq] using hac
            have hjq : j = q := by
              by_contra hne
              exact hcol_ne_col hj hq hne hcol_eq
            subst q
            rfl
        · by_cases hq : q = j0
          · subst q
            have hbad : κcol j = κrow p := by simpa [κ, hj, hp] using hac
            exact ((hdistinct p j hp hj).1 hbad.symm).elim
          · have hbad : κcol j = κcell p q := by simpa [κ, hj, hp, hq] using hac
            exact (hcol_ne_cell hj hp hq hbad).elim
    · by_cases hj : j = j0
      · subst j
        by_cases hp : p = i0
        · subst p
          by_cases hq : q = j0
          · subst q
            have hbad : k00 = κrow i := by simpa [κ, hi] using hac.symm
            exact (hprincipal_ne_row i hi hbad).elim
          · have hbad : κrow i = κcol q := by simpa [κ, hi, hq] using hac
            exact ((hdistinct i q hi hq).1 hbad).elim
        · by_cases hq : q = j0
          · subst q
            have hrow_eq : κrow i = κrow p := by simpa [κ, hi, hp] using hac
            have hip : i = p := by
              by_contra hne
              exact hrow_ne_row hi hp hne hrow_eq
            subst p
            rfl
          · have hbad : κrow i = κcell p q := by simpa [κ, hi, hp, hq] using hac
            exact (hrow_ne_cell hi hp hq hbad).elim
      · by_cases hp : p = i0
        · subst p
          by_cases hq : q = j0
          · subst q
            have hbad : k00 = κcell i j := by simpa [κ, hi, hj] using hac.symm
            exact (hprincipal_ne_cell i j hi hj hbad).elim
          · have hbad : κcell i j = κcol q := by simpa [κ, hi, hj, hq] using hac
            exact (hcol_ne_cell hq hi hj hbad.symm).elim
        · by_cases hq : q = j0
          · subst q
            have hbad : κcell i j = κrow p := by simpa [κ, hi, hj, hp] using hac
            exact (hrow_ne_cell hp hi hj hbad.symm).elim
          · have hcell_eq : κcell i j = κcell p q := by simpa [κ, hi, hj, hp, hq] using hac
            have hpairs : (i, j) = (p, q) := by
              by_contra hne
              exact hcell_ne_cell hi hj hp hq hne hcell_eq
            exact hpairs
  refine ⟨ε, κ, hκ, ?_, ?_, ?_, hε, ?_, ?_⟩
  · intro i j hi hj
    have hrow' := hrow i j hi hj
    simpa [ε, κ, hi, hj] using hrow'
  · intro i j hi hj
    have hcol' := hcol i j hi hj
    simpa [ε, κ, hi, hj] using hcol'
  · intro i j hi hj
    have hcell' := hcell i j hi hj
    simpa [ε, κ, hi, hj] using hcell'
  · simpa [ε, κ] using h00
  · intro i j hi hj
    have hd := hdistinct i j hi hj
    simpa [ε, κ, hi, hj] using hd

public theorem betaSignedMem_pf355_right_card_ge_five_global_supports_with_principal
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (b : Module.Basis ι ℂ (Theory.Character.ConjClassFunction G))
    (hb : ∀ k, b k = χ k)
    (hcard_left : 5 ≤ Nat.card W1) (hcard_right : 5 ≤ Nat.card W2) :
    ∃ (ε : I → J → ℤ) (κ : I → J → ι),
      Function.Injective (fun p : I × J => κ p.1 p.2) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (-(ε i j0)) (κ i j0)) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (-(ε i0 j)) (κ i0 j)) ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j (ε i j) (κ i j)) ∧
      (∀ i j, Section1.IsSignInt (ε i j)) ∧
      (ε i0 j0 : ℂ) • Section1.ofConjClassFunction (χ (κ i0 j0)) =
        Section1.principalCharacter G ∧
      (∀ i j, i ≠ i0 → j ≠ j0 →
        κ i j0 ≠ κ i0 j ∧ κ i j0 ≠ κ i j ∧ κ i0 j ≠ κ i j) := by
  classical
  rcases exists_four_rows_ne_base_of_card_left_ge_five
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
      (i0 := i0) (j0 := j0) (ω := ω) hω hcard_left with
    ⟨iA, _iB, _iC, _iD, hiA, _hiB, _hiC, _hiD, _⟩
  rcases exists_four_cols_ne_base_of_card_right_ge_five
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
      (i0 := i0) (j0 := j0) (ω := ω) hω hcard_right with
    ⟨jA, _jB, _jC, _jD, hjA, _hjB, _hjC, _hjD, _⟩
  have hrowExists : ∀ i, i ≠ i0 →
      ∃ ε x, ∀ j, j ≠ j0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j ε x := by
    intro i hi
    exact betaSignedMem_pf354_row_common_exists
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_right hi
  have hcolExists : ∀ j, j ≠ j0 →
      ∃ ε x, ∀ i, i ≠ i0 →
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j ε x := by
    intro j hj
    exact betaSignedMem_pf354_column_common_exists
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hj
  let εrow : I → ℤ := fun i =>
    if hi : i = i0 then
      Classical.choose (hrowExists iA hiA)
    else
      Classical.choose (hrowExists i hi)
  let κrow : I → ι := fun i =>
    if hi : i = i0 then
      Classical.choose (Classical.choose_spec (hrowExists iA hiA))
    else
      Classical.choose (Classical.choose_spec (hrowExists i hi))
  let εcol : J → ℤ := fun j =>
    if hj : j = j0 then
      Classical.choose (hcolExists jA hjA)
    else
      Classical.choose (hcolExists j hj)
  let κcol : J → ι := fun j =>
    if hj : j = j0 then
      Classical.choose (Classical.choose_spec (hcolExists jA hjA))
    else
      Classical.choose (Classical.choose_spec (hcolExists j hj))
  have hrow : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εrow i) (κrow i) := by
    intro i j hi hj
    have hspec := Classical.choose_spec (Classical.choose_spec (hrowExists i hi))
    simpa [εrow, κrow, hi] using hspec j hj
  have hcol : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εcol j) (κcol j) := by
    intro i j hi hj
    have hspec := Classical.choose_spec (Classical.choose_spec (hcolExists j hj))
    simpa [εcol, κcol, hj] using hspec i hi
  have hcellExists : ∀ i j, i ≠ i0 → j ≠ j0 →
      ∃ ε x,
        betaSignedMem (W1 := W1) (W2 := W2) (W := W)
          (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
          (ω := ω) (χ := χ) h hω hχ i j ε x ∧
        x ≠ κrow i ∧ x ≠ κcol j := by
    intro i j hi hj
    rcases betaSignedMem_exists_third_of_two
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
        (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
        h hω hχ b hb hi hj (hrow i j hi hj) (hcol i j hi hj) with
      ⟨ε, x, hmem, hxrow, hxcol⟩
    exact ⟨ε, x, hmem, hxrow, hxcol⟩
  let εcell : I → J → ℤ := fun i j =>
    if hi : i = i0 then
      Classical.choose (hcellExists iA jA hiA hjA)
    else if hj : j = j0 then
      Classical.choose (hcellExists iA jA hiA hjA)
    else
      Classical.choose (hcellExists i j hi hj)
  let κcell : I → J → ι := fun i j =>
    if hi : i = i0 then
      Classical.choose (Classical.choose_spec (hcellExists iA jA hiA hjA))
    else if hj : j = j0 then
      Classical.choose (Classical.choose_spec (hcellExists iA jA hiA hjA))
    else
      Classical.choose (Classical.choose_spec (hcellExists i j hi hj))
  have hcellSpec : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εcell i j) (κcell i j) ∧
      κcell i j ≠ κrow i ∧ κcell i j ≠ κcol j := by
    intro i j hi hj
    have hspec := Classical.choose_spec (Classical.choose_spec (hcellExists i j hi hj))
    simpa [εcell, κcell, hi, hj] using hspec
  have hcell : ∀ i j, i ≠ i0 → j ≠ j0 →
      betaSignedMem (W1 := W1) (W2 := W2) (W := W)
        (I := I) (J := J) (ι := ι) (i0 := i0) (j0 := j0)
        (ω := ω) (χ := χ) h hω hχ i j (εcell i j) (κcell i j) := by
    intro i j hi hj
    exact (hcellSpec i j hi hj).1
  have hdistinct : ∀ i j, i ≠ i0 → j ≠ j0 →
      κrow i ≠ κcol j ∧ κrow i ≠ κcell i j ∧ κcol j ≠ κcell i j := by
    intro i j hi hj
    rcases exists_other_col_ne_base_of_card_right_ge_three
        (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
        (i0 := i0) (j0 := j0) (ω := ω) hω hj
        (natCard_right_ge_three_of_hypothesis_3_1
          (W1 := W1) (W2 := W2) (W := W) h) with
      ⟨q, hq, hjq⟩
    have hrow_col := betaSignedMem_pf355_row_col_indices_ne_of_commons
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hi hj hq (fun hqj => hjq hqj.symm)
      (fun r hr => hrow i r hi hr)
      (fun a ha => hcol a j ha hj)
      (fun a ha => hcol a q ha hq)
    have hspec := hcellSpec i j hi hj
    exact ⟨hrow_col.1, fun hbad => hspec.2.1 hbad.symm,
      fun hbad => hspec.2.2 hbad.symm⟩
  exact betaSignedMem_global_supports_with_principal
    (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
    (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
    h hω hχ b hb hiA hjA εrow κrow εcol κcol εcell κcell hrow hcol hcell hdistinct

public theorem proposition_3_5_statement_of_right_card_ge_five
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq ι]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    {χ : ι → Theory.Character.ConjClassFunction G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hχ : Theory.Character.IsCompleteIrreducibleCharacterFamily χ)
    (b : Module.Basis ι ℂ (Theory.Character.ConjClassFunction G))
    (hb : ∀ k, b k = χ k)
    (hcard_left : 5 ≤ Nat.card W1) (hcard_right : 5 ≤ Nat.card W2) :
    proposition_3_5_signed_statement W1 W2 W I J i0 j0 ω h hω := by
  classical
  rcases betaSignedMem_pf355_right_card_ge_five_global_supports_with_principal
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hcard_right with
    ⟨ε, κ, hκ, hrow, hcol, hcell, hε, h00, _hdistinct⟩
  exact proposition_3_5_statement_of_betaSignedMem_decomposition
    (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
    (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
    h hω hχ b hb κ ε hκ hε h00 hrow hcol hcell

public theorem five_le_of_odd_ge_three_ne_three
    {n : ℕ} (hodd : Odd n) (hge : 3 ≤ n) (hne : n ≠ 3) :
    5 ≤ n := by
  rcases hodd with ⟨m, hm⟩
  subst n
  omega

public theorem eq_three_of_odd_ge_three_not_ge_five
    {n : ℕ} (hodd : Odd n) (hge : 3 ≤ n) (hnot : ¬ 5 ≤ n) :
    n = 3 := by
  rcases hodd with ⟨m, hm⟩
  subst n
  omega

public theorem internalDirectProduct_mul_unique_pf3
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : Section2.IsInternalDirectProduct C H K)
    {h₁ h₂ k₁ k₂ : G}
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H)
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (hmul : h₁ * k₁ = h₂ * k₂) :
    h₁ = h₂ ∧ k₁ = k₂ := by
  have hleft_eq_right : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
    calc
      h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by
        simp [mul_assoc]
      _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by
        rw [hmul]
      _ = k₂ * k₁⁻¹ := by
        simp
  have hmemH : h₂⁻¹ * h₁ ∈ H := H.mul_mem (H.inv_mem hh₂) hh₁
  have hmemK : h₂⁻¹ * h₁ ∈ K := by
    rw [hleft_eq_right]
    exact K.mul_mem hk₂ (K.inv_mem hk₁)
  have hbot : h₂⁻¹ * h₁ ∈ (⊥ : Subgroup G) := by
    have hinf : h₂⁻¹ * h₁ ∈ H ⊓ K := Subgroup.mem_inf.mpr ⟨hmemH, hmemK⟩
    simpa [h.inf_eq_bot] using hinf
  have hh_eq_one : h₂⁻¹ * h₁ = 1 := by
    simpa using hbot
  have hh : h₁ = h₂ := by
    calc
      h₁ = h₂ * (h₂⁻¹ * h₁) := by simp
      _ = h₂ := by simp [hh_eq_one]
  have hk : k₁ = k₂ := by
    have hmul' := congrArg (fun z : G => h₂⁻¹ * z) hmul
    simpa [hh, mul_assoc] using hmul'
  exact ⟨hh, hk⟩

public noncomputable def internalDirectProductMulEquiv
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) :
    W1 × W2 ≃* W := by
  classical
  let f : W1 × W2 →* W :=
    { toFun := fun p =>
        ⟨(p.1 : G) * (p.2 : G), W.mul_mem (h.left_le p.1.2) (h.right_le p.2.2)⟩
      map_one' := by
        ext
        simp
      map_mul' := by
        intro p q
        ext
        have hcomm : (q.1 : G) * (p.2 : G) = (p.2 : G) * (q.1 : G) :=
          h.commute (q.1 : G) q.1.2 (p.2 : G) p.2.2
        change ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
          ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
        calc
          ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
              (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by
                simp [mul_assoc]
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by
                rw [hcomm]
          _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by
                simp [mul_assoc] }
  have hf_inj : Function.Injective f := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    rcases internalDirectProduct_mul_unique_pf3 h h₁.2 h₂.2 k₁.2 k₂.2
        (Subtype.ext_iff.mp heq) with ⟨hh, hk⟩
    exact Prod.ext (Subtype.ext hh) (Subtype.ext hk)
  have hf_surj : Function.Surjective f := by
    intro w
    rcases h.mul_surjective (w : G) w.2 with ⟨h₀, hh₀, k₀, hk₀, hw⟩
    refine ⟨(⟨h₀, hh₀⟩, ⟨k₀, hk₀⟩), ?_⟩
    exact Subtype.ext hw.symm
  exact MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

public theorem internalDirectProductMulEquiv_symm_left_eq_one_of_mem_right
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (w : W) (hw2 : (w : G) ∈ W2) :
    (((internalDirectProductMulEquiv h).symm w).1 : G) = 1 := by
  let e := internalDirectProductMulEquiv h
  have hmulW : e (e.symm w) = w := MulEquiv.apply_symm_apply e w
  have hmulG : (((e.symm w).1 : G) * ((e.symm w).2 : G)) = (w : G) := by
    exact congrArg Subtype.val hmulW
  exact (internalDirectProduct_mul_unique_pf3 h
    ((e.symm w).1).2 (1 : W1).2 ((e.symm w).2).2 hw2 (by
      simp [hmulG])).1

public theorem internalDirectProductMulEquiv_symm_right_eq_one_of_mem_left
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (w : W) (hw1 : (w : G) ∈ W1) :
    (((internalDirectProductMulEquiv h).symm w).2 : G) = 1 := by
  let e := internalDirectProductMulEquiv h
  have hmulW : e (e.symm w) = w := MulEquiv.apply_symm_apply e w
  have hmulG : (((e.symm w).1 : G) * ((e.symm w).2 : G)) = (w : G) := by
    exact congrArg Subtype.val hmulW
  exact (internalDirectProduct_mul_unique_pf3 h
    ((e.symm w).1).2 hw1 ((e.symm w).2).2 (1 : W2).2 (by
      simp [hmulG])).2

set_option backward.isDefEq.respectTransparency false in
public theorem internalDirectProductMulEquiv_apply_inl
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) (w : W1) :
    internalDirectProductMulEquiv h (MonoidHom.inl W1 W2 w) =
      ⟨(w : G), h.left_le w.2⟩ := by
  ext
  simp [internalDirectProductMulEquiv]

set_option backward.isDefEq.respectTransparency false in
public theorem internalDirectProductMulEquiv_apply_inr
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) (w : W2) :
    internalDirectProductMulEquiv h (MonoidHom.inr W1 W2 w) =
      ⟨(w : G), h.right_le w.2⟩ := by
  ext
  simp [internalDirectProductMulEquiv]

public theorem internalDirectProductMulEquiv_symm_apply_inl
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) (w : W1) :
    (internalDirectProductMulEquiv h).symm ⟨(w : G), h.left_le w.2⟩ =
      MonoidHom.inl W1 W2 w := by
  exact (MulEquiv.symm_apply_eq (internalDirectProductMulEquiv h)).2
    (internalDirectProductMulEquiv_apply_inl h w).symm

public theorem internalDirectProductMulEquiv_symm_apply_inr
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) (w : W2) :
    (internalDirectProductMulEquiv h).symm ⟨(w : G), h.right_le w.2⟩ =
      MonoidHom.inr W1 W2 w := by
  exact (MulEquiv.symm_apply_eq (internalDirectProductMulEquiv h)).2
    (internalDirectProductMulEquiv_apply_inr h w).symm

@[expose] public noncomputable def internalDirectProductLinearCharacter
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) : W →* ℂˣ :=
  (χ.comp (MonoidHom.fst W1 W2) * η.comp (MonoidHom.snd W1 W2)).comp
    (internalDirectProductMulEquiv h).symm.toMonoidHom

@[expose] public noncomputable def linearCharacterProductOverInternalDirectProduct
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) : Section1.ClassFunction W :=
  fun w => (internalDirectProductLinearCharacter h χ η w : ℂ)


public theorem linearCharacterProductOverInternalDirectProduct_principal
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2) :
    linearCharacterProductOverInternalDirectProduct h 1 1 =
      Section1.principalCharacter W := by
  ext w
  simp [linearCharacterProductOverInternalDirectProduct,
    internalDirectProductLinearCharacter, Section1.principalCharacter]

public theorem linearCharacterProductOverInternalDirectProduct_leftKernel
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) :
    Section1.subgroupInKernel'
      (linearCharacterProductOverInternalDirectProduct h χ 1) (W2.subgroupOf W) := by
  intro w
  have hleft :=
    internalDirectProductMulEquiv_symm_left_eq_one_of_mem_right h (w : W) w.2
  have hleft' : ((internalDirectProductMulEquiv h).symm (w : W)).1 = 1 :=
    Subtype.ext hleft
  simp [linearCharacterProductOverInternalDirectProduct,
    internalDirectProductLinearCharacter, Section1.degree, hleft']

public theorem linearCharacterProductOverInternalDirectProduct_rightKernel
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (η : W2 →* ℂˣ) :
    Section1.subgroupInKernel'
      (linearCharacterProductOverInternalDirectProduct h 1 η) (W1.subgroupOf W) := by
  intro w
  have hright :=
    internalDirectProductMulEquiv_symm_right_eq_one_of_mem_left h (w : W) w.2
  have hright' : ((internalDirectProductMulEquiv h).symm (w : W)).2 = 1 :=
    Subtype.ext hright
  simp [linearCharacterProductOverInternalDirectProduct,
    internalDirectProductLinearCharacter, Section1.degree, hright']

public theorem linearCharacterProductOverInternalDirectProduct_leftKernel_iff
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    Section1.subgroupInKernel'
      (linearCharacterProductOverInternalDirectProduct h χ η) (W2.subgroupOf W) ↔
        η = 1 := by
  constructor
  · intro hker
    ext y
    let wy : W := ⟨(y : G), h.right_le y.2⟩
    have hwy2 : wy ∈ W2.subgroupOf W := y.2
    have hker_y := hker ⟨wy, hwy2⟩
    have hsymm := internalDirectProductMulEquiv_symm_apply_inr h y
    simpa [wy, linearCharacterProductOverInternalDirectProduct,
      internalDirectProductLinearCharacter, Section1.degree, hsymm] using hker_y
  · intro hη
    subst hη
    exact linearCharacterProductOverInternalDirectProduct_leftKernel h χ

public theorem linearCharacterProductOverInternalDirectProduct_rightKernel_iff
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    Section1.subgroupInKernel'
      (linearCharacterProductOverInternalDirectProduct h χ η) (W1.subgroupOf W) ↔
        χ = 1 := by
  constructor
  · intro hker
    ext x
    let wx : W := ⟨(x : G), h.left_le x.2⟩
    have hwx1 : wx ∈ W1.subgroupOf W := x.2
    have hker_x := hker ⟨wx, hwx1⟩
    have hsymm := internalDirectProductMulEquiv_symm_apply_inl h x
    simpa [wx, linearCharacterProductOverInternalDirectProduct,
      internalDirectProductLinearCharacter, Section1.degree, hsymm] using hker_x
  · intro hχ
    subst hχ
    exact linearCharacterProductOverInternalDirectProduct_rightKernel h η

public theorem linearCharacterProductOverInternalDirectProduct_degree
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    Section1.degree (linearCharacterProductOverInternalDirectProduct h χ η) = 1 :=
  Section1.linearCharacter_degree (internalDirectProductLinearCharacter h χ η)

public theorem linearCharacterProductOverInternalDirectProduct_isClassFunction
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    Section1.IsClassFunction (linearCharacterProductOverInternalDirectProduct h χ η) :=
  Section1.linearCharacter_isClassFunction (internalDirectProductLinearCharacter h χ η)

public theorem linearCharacterProductOverInternalDirectProduct_irreducible
    {G : Type u} [Group G] {W1 W2 W : Subgroup G} [Finite W]
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    Section1.IsIrreducibleCharacterOnGroup
      (linearCharacterProductOverInternalDirectProduct h χ η) := by
  have hEq :
      linearCharacterProductOverInternalDirectProduct h χ η =
        Section1.characterInflationByHom (MonoidHom.id W)
          (internalDirectProductLinearCharacter h χ η) := by
    ext w
    rfl
  rw [hEq]
  exact
    Section1.characterInflationByHom_isIrreducibleCharacterOnGroup
      (MonoidHom.id W) (internalDirectProductLinearCharacter h χ η)

public theorem internalDirectProductLinearCharacter_comp_left
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    (internalDirectProductLinearCharacter h χ η).comp
      ((internalDirectProductMulEquiv h).toMonoidHom.comp (MonoidHom.inl W1 W2)) = χ := by
  ext w
  simp [internalDirectProductLinearCharacter]

public theorem internalDirectProductLinearCharacter_comp_right
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) :
    (internalDirectProductLinearCharacter h χ η).comp
      ((internalDirectProductMulEquiv h).toMonoidHom.comp (MonoidHom.inr W1 W2)) = η := by
  ext w
  simp [internalDirectProductLinearCharacter]

public theorem linearCharacterProductOverInternalDirectProduct_eq_iff
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ χ' : W1 →* ℂˣ) (η η' : W2 →* ℂˣ) :
    linearCharacterProductOverInternalDirectProduct h χ η =
        linearCharacterProductOverInternalDirectProduct h χ' η' ↔
      χ = χ' ∧ η = η' := by
  constructor
  · intro hEq
    have hlin :
        internalDirectProductLinearCharacter h χ η =
          internalDirectProductLinearCharacter h χ' η' := by
      ext w
      exact congrFun hEq w
    constructor
    · have hcomp := congrArg
        (fun lam : W →* ℂˣ =>
          lam.comp ((internalDirectProductMulEquiv h).toMonoidHom.comp
            (MonoidHom.inl W1 W2))) hlin
      calc
        χ = (internalDirectProductLinearCharacter h χ η).comp
            ((internalDirectProductMulEquiv h).toMonoidHom.comp
              (MonoidHom.inl W1 W2)) :=
          (internalDirectProductLinearCharacter_comp_left h χ η).symm
        _ = (internalDirectProductLinearCharacter h χ' η').comp
            ((internalDirectProductMulEquiv h).toMonoidHom.comp
              (MonoidHom.inl W1 W2)) := hcomp
        _ = χ' := internalDirectProductLinearCharacter_comp_left h χ' η'
    · have hcomp := congrArg
        (fun lam : W →* ℂˣ =>
          lam.comp ((internalDirectProductMulEquiv h).toMonoidHom.comp
            (MonoidHom.inr W1 W2))) hlin
      calc
        η = (internalDirectProductLinearCharacter h χ η).comp
            ((internalDirectProductMulEquiv h).toMonoidHom.comp
              (MonoidHom.inr W1 W2)) :=
          (internalDirectProductLinearCharacter_comp_right h χ η).symm
        _ = (internalDirectProductLinearCharacter h χ' η').comp
            ((internalDirectProductMulEquiv h).toMonoidHom.comp
              (MonoidHom.inr W1 W2)) := hcomp
        _ = η' := internalDirectProductLinearCharacter_comp_right h χ' η'
  · rintro ⟨hχ, hη⟩
    rcases hχ
    rcases hη
    rfl

public theorem linearCharacterProductOverInternalDirectProduct_product
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (χ : W1 →* ℂˣ) (η : W2 →* ℂˣ) (w : W) :
    linearCharacterProductOverInternalDirectProduct h χ η w =
      linearCharacterProductOverInternalDirectProduct h χ 1 w *
        linearCharacterProductOverInternalDirectProduct h 1 η w := by
  simp [linearCharacterProductOverInternalDirectProduct,
    internalDirectProductLinearCharacter]

public theorem linearCharacterProductOverInternalDirectProduct_of_restrict
    {G : Type u} [Group G] {W1 W2 W : Subgroup G}
    (h : Section2.IsInternalDirectProduct W W1 W2)
    (lam : W →* ℂˣ) :
    linearCharacterProductOverInternalDirectProduct h
      (lam.comp ((internalDirectProductMulEquiv h).toMonoidHom.comp
        (MonoidHom.inl W1 W2)))
      (lam.comp ((internalDirectProductMulEquiv h).toMonoidHom.comp
        (MonoidHom.inr W1 W2))) =
      fun w : W => (lam w : ℂ) := by
  ext w
  let e : W1 × W2 ≃* W := internalDirectProductMulEquiv h
  let p : W1 × W2 := e.symm w
  have hp : MonoidHom.inl W1 W2 p.1 * MonoidHom.inr W1 W2 p.2 = p := by
    ext <;> simp [MonoidHom.inl_apply, MonoidHom.inr_apply]
  have hw :
      e.toMonoidHom (MonoidHom.inl W1 W2 p.1) *
          e.toMonoidHom (MonoidHom.inr W1 W2 p.2) = w := by
    calc
      e.toMonoidHom (MonoidHom.inl W1 W2 p.1) *
          e.toMonoidHom (MonoidHom.inr W1 W2 p.2) =
          e.toMonoidHom
            (MonoidHom.inl W1 W2 p.1 * MonoidHom.inr W1 W2 p.2) := by
            rw [map_mul]
      _ = e.toMonoidHom p := by rw [hp]
      _ = w := by
            change e p = w
            simp [p, e]
  have hlam :
      lam (e.toMonoidHom (MonoidHom.inl W1 W2 p.1)) *
          lam (e.toMonoidHom (MonoidHom.inr W1 W2 p.2)) = lam w := by
    rw [← map_mul, hw]
  change ((lam (e.toMonoidHom (MonoidHom.inl W1 W2 p.1))) *
      (lam (e.toMonoidHom (MonoidHom.inr W1 W2 p.2))) : ℂ) = (lam w : ℂ)
  exact congrArg (fun z : ℂˣ => (z : ℂ)) hlam

public theorem exists_notation_3_3_of_hypothesis_3_1
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    (h : hypothesis_3_1_statement W1 W2 W) :
    ∃ I : Type u, ∃ J : Type u,
      ∃ instFintypeI : Fintype I, ∃ instFintypeJ : Fintype J,
        ∃ instDecidableEqI : DecidableEq I, ∃ instDecidableEqJ : DecidableEq J,
          let : Fintype I := instFintypeI
          let : Fintype J := instFintypeJ
          let : DecidableEq I := instDecidableEqI
          let : DecidableEq J := instDecidableEqJ
          ∃ i0 : I, ∃ j0 : J,
            ∃ ω : I → J → Section1.ClassFunction W,
              notation_3_3_statement W1 W2 W I J i0 j0 ω := by
  classical
  change isCyclicTIHypothesis W1 W2 W at h
  rcases h with ⟨hW1, hW2, hIP, hcycW, _hodd, _hcard1, _hcard2, _hTI⟩
  have hcycW1 : IsCyclic W1 := Subgroup.isCyclic_of_le hW1
  have hcycW2 : IsCyclic W2 := Subgroup.isCyclic_of_le hW2
  let : CommGroup W := IsCyclic.commGroup
  let : CommGroup W1 := IsCyclic.commGroup
  let : CommGroup W2 := IsCyclic.commGroup
  have hrootsW1 : HasEnoughRootsOfUnity ℂ (Monoid.exponent W1) :=
    Section1.complex_hasEnoughRootsOfUnity (Monoid.exponent W1)
  have hrootsW2 : HasEnoughRootsOfUnity ℂ (Monoid.exponent W2) :=
    Section1.complex_hasEnoughRootsOfUnity (Monoid.exponent W2)
  let I : Type u := W1 →* ℂˣ
  let J : Type u := W2 →* ℂˣ
  let instFintypeI : Fintype I := by
    let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity W1 ℂ).some
    exact Fintype.ofEquiv W1 e.toEquiv.symm
  let instFintypeJ : Fintype J := by
    let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity W2 ℂ).some
    exact Fintype.ofEquiv W2 e.toEquiv.symm
  let instDecidableEqI : DecidableEq I := Classical.decEq I
  let instDecidableEqJ : DecidableEq J := Classical.decEq J
  let ω : I → J → Section1.ClassFunction W := fun χ η =>
    linearCharacterProductOverInternalDirectProduct hIP χ η
  refine ⟨I, J, instFintypeI, instFintypeJ, instDecidableEqI, instDecidableEqJ,
    1, 1, ω, ?_⟩
  let : Fintype I := instFintypeI
  let : Fintype J := instFintypeJ
  let : DecidableEq I := instDecidableEqI
  let : DecidableEq J := instDecidableEqJ
  change OmegaSystem W1 W2 W I J (1 : I) (1 : J) ω
  refine
    { card_left := ?_
      card_right := ?_
      principal := ?_
      left_kernel := ?_
      right_kernel := ?_
      left_kernel_exact := ?_
      right_kernel_exact := ?_
      product := ?_
      degree_one := ?_
      is_class := ?_
      irreducible := ?_
      orthonormal := ?_
      pairwise_eq := ?_
      all_irreducibles := ?_ }
  · change Fintype.card (W1 →* ℂˣ) = Nat.card W1
    rw [← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity W1 ℂ
  · change Fintype.card (W2 →* ℂˣ) = Nat.card W2
    rw [← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity W2 ℂ
  · simpa [ω] using linearCharacterProductOverInternalDirectProduct_principal hIP
  · intro i
    exact linearCharacterProductOverInternalDirectProduct_leftKernel hIP i
  · intro j
    exact linearCharacterProductOverInternalDirectProduct_rightKernel hIP j
  · intro θ hθ
    constructor
    · intro hker
      have hdeg : Section1.degree θ = 1 :=
        Section1.isIrreducibleCharacterOnGroup_degree_eq_one_of_commutative hθ
      rcases Section1.exists_linearCharacter_of_irreducible_degree_one hθ hdeg with
        ⟨lam, hlam⟩
      let i : I := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
        (MonoidHom.inl W1 W2))
      let j : J := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
        (MonoidHom.inr W1 W2))
      have hθprod : θ = ω i j := by
        calc
          θ = (fun w : W => (lam w : ℂ)) := hlam
          _ = linearCharacterProductOverInternalDirectProduct hIP i j := by
                simpa [ω, i, j] using
                  (linearCharacterProductOverInternalDirectProduct_of_restrict hIP lam).symm
          _ = ω i j := rfl
      have hkerProd : Section1.subgroupInKernel' (ω i j) (W2.subgroupOf W) := by
        rw [← hθprod]
        exact hker
      have hj : j = 1 := by
        simpa [ω] using
          (linearCharacterProductOverInternalDirectProduct_leftKernel_iff hIP i j).1 hkerProd
      refine ⟨i, ?_⟩
      simpa [hj] using hθprod
    · rintro ⟨i, rfl⟩
      exact linearCharacterProductOverInternalDirectProduct_leftKernel hIP i
  · intro θ hθ
    constructor
    · intro hker
      have hdeg : Section1.degree θ = 1 :=
        Section1.isIrreducibleCharacterOnGroup_degree_eq_one_of_commutative hθ
      rcases Section1.exists_linearCharacter_of_irreducible_degree_one hθ hdeg with
        ⟨lam, hlam⟩
      let i : I := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
        (MonoidHom.inl W1 W2))
      let j : J := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
        (MonoidHom.inr W1 W2))
      have hθprod : θ = ω i j := by
        calc
          θ = (fun w : W => (lam w : ℂ)) := hlam
          _ = linearCharacterProductOverInternalDirectProduct hIP i j := by
                simpa [ω, i, j] using
                  (linearCharacterProductOverInternalDirectProduct_of_restrict hIP lam).symm
          _ = ω i j := rfl
      have hkerProd : Section1.subgroupInKernel' (ω i j) (W1.subgroupOf W) := by
        rw [← hθprod]
        exact hker
      have hi : i = 1 := by
        simpa [ω] using
          (linearCharacterProductOverInternalDirectProduct_rightKernel_iff hIP i j).1 hkerProd
      refine ⟨j, ?_⟩
      simpa [hi] using hθprod
    · rintro ⟨j, rfl⟩
      exact linearCharacterProductOverInternalDirectProduct_rightKernel hIP j
  · intro i j x
    exact linearCharacterProductOverInternalDirectProduct_product hIP i j x
  · intro i j
    exact linearCharacterProductOverInternalDirectProduct_degree hIP i j
  · intro i j
    exact linearCharacterProductOverInternalDirectProduct_isClassFunction hIP i j
  · intro i j
    exact linearCharacterProductOverInternalDirectProduct_irreducible hIP i j
  · intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl]
      exact Section1.scalarProduct_irreducibleCharacter_self
        (linearCharacterProductOverInternalDirectProduct_irreducible hIP p.1 p.2)
    · rw [ite_eq_right hpq]
      apply Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
      · exact linearCharacterProductOverInternalDirectProduct_irreducible hIP p.1 p.2
      · exact linearCharacterProductOverInternalDirectProduct_irreducible hIP q.1 q.2
      · intro hEq
        apply hpq
        have hpair :=
          (linearCharacterProductOverInternalDirectProduct_eq_iff hIP p.1 q.1 p.2 q.2).1 hEq
        exact Prod.ext hpair.1 hpair.2
  · intro i i' j j' hEq
    simpa [ω] using
      (linearCharacterProductOverInternalDirectProduct_eq_iff hIP i i' j j').1 hEq
  · intro θ hθ
    have hdeg : Section1.degree θ = 1 :=
      Section1.isIrreducibleCharacterOnGroup_degree_eq_one_of_commutative hθ
    rcases Section1.exists_linearCharacter_of_irreducible_degree_one hθ hdeg with
      ⟨lam, hlam⟩
    let i : I := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
      (MonoidHom.inl W1 W2))
    let j : J := lam.comp ((internalDirectProductMulEquiv hIP).toMonoidHom.comp
      (MonoidHom.inr W1 W2))
    refine ⟨i, j, ?_⟩
    calc
      θ = (fun w : W => (lam w : ℂ)) := hlam
      _ = linearCharacterProductOverInternalDirectProduct hIP i j := by
            simpa [ω, i, j] using
              (linearCharacterProductOverInternalDirectProduct_of_restrict hIP lam).symm
      _ = ω i j := rfl

public theorem natCard_left_right_coprime_of_hypothesis_3_1
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    (h : hypothesis_3_1_statement W1 W2 W) :
    Nat.Coprime (Nat.card W1) (Nat.card W2) := by
  classical
  change isCyclicTIHypothesis W1 W2 W at h
  rcases h with ⟨hW1, hW2, hIP, hcyc, _hodd, _hcard1, _hcard2, _hTI⟩
  let f : W1 × W2 →* W :=
    { toFun := fun p =>
        ⟨(p.1 : G) * (p.2 : G), W.mul_mem (hIP.left_le p.1.2) (hIP.right_le p.2.2)⟩
      map_one' := by
        ext
        simp
      map_mul' := by
        intro p q
        ext
        have hcomm : (q.1 : G) * (p.2 : G) = (p.2 : G) * (q.1 : G) :=
          hIP.commute (q.1 : G) q.1.2 (p.2 : G) p.2.2
        change ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
          ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
        calc
          ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
              (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by
                simp [mul_assoc]
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by
                rw [hcomm]
          _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by
                simp [mul_assoc] }
  have hf_inj : Function.Injective f := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    rcases internalDirectProduct_mul_unique_pf3 hIP h₁.2 h₂.2 k₁.2 k₂.2
        (Subtype.ext_iff.mp heq) with ⟨hh, hk⟩
    exact Prod.ext (Subtype.ext hh) (Subtype.ext hk)
  have hf_surj : Function.Surjective f := by
    intro w
    rcases hIP.mul_surjective (w : G) w.2 with ⟨h₀, hh₀, k₀, hk₀, hw⟩
    refine ⟨(⟨h₀, hh₀⟩, ⟨k₀, hk₀⟩), ?_⟩
    exact Subtype.ext hw.symm
  let e : W1 × W2 ≃* W := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hprod : IsCyclic (W1 × W2) := e.isCyclic.mpr hcyc
  let : IsCyclic (W1 × W2) := hprod
  simpa [Nat.card_eq_fintype_card] using coprime_card_of_isCyclic_prod W1 W2

public theorem natCard_right_ge_five_of_left_card_three
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hcard_left : Nat.card W1 = 3) :
    5 ≤ Nat.card W2 := by
  have hcop := natCard_left_right_coprime_of_hypothesis_3_1
    (W1 := W1) (W2 := W2) (W := W) h
  have hcard_right_ne_three : Nat.card W2 ≠ 3 := by
    intro hcard_right
    rw [hcard_left, hcard_right] at hcop
    exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3)
      (dvd_refl 3) (dvd_refl 3)) hcop
  exact five_le_of_odd_ge_three_ne_three
    (odd_natCard_right_of_hypothesis_3_1
      (W1 := W1) (W2 := W2) (W := W) h)
    (natCard_right_ge_three_of_hypothesis_3_1
      (W1 := W1) (W2 := W2) (W := W) h)
    hcard_right_ne_three

public theorem proposition_3_5_of_left_card_ge_five
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hcard_left : 5 ≤ Nat.card W1) :
    proposition_3_5_signed_statement W1 W2 W I J i0 j0 ω h hω := by
  classical
  rcases Theory.Character.irreducible_characters_form_basis (G := G) with
    ⟨ι, hι, χ, hχ, b, hb⟩
  let : Fintype ι := hι
  let : DecidableEq ι := Classical.decEq ι
  by_cases hcard_right_three : Nat.card W2 = 3
  · exact proposition_3_5_statement_of_right_card_three
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hcard_right_three
  · have hcard_right : 5 ≤ Nat.card W2 :=
      five_le_of_odd_ge_three_ne_three
        (odd_natCard_right_of_hypothesis_3_1
          (W1 := W1) (W2 := W2) (W := W) h)
        (natCard_right_ge_three_of_hypothesis_3_1
          (W1 := W1) (W2 := W2) (W := W) h)
        hcard_right_three
    exact proposition_3_5_statement_of_right_card_ge_five
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J) (ι := ι)
      (i0 := i0) (j0 := j0) (ω := ω) (χ := χ)
      h hω hχ b hb hcard_left hcard_right

public theorem proposition_3_5_statement_of_swap
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (hswap : proposition_3_5_signed_statement W2 W1 W J I j0 i0 (fun j i => ω i j)
      (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)) :
    proposition_3_5_signed_statement W1 W2 W I J i0 j0 ω h hω := by
  classical
  rcases hswap with ⟨χswap, horth, hvirt, hsigned, h00, hInd⟩
  let χ : I → J → Section1.ClassFunction G := fun i j => χswap j i
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    have hbase := horth (p.2, p.1) (q.2, q.1)
    rcases p with ⟨pi, pj⟩
    rcases q with ⟨qi, qj⟩
    simpa [χ, Prod.ext_iff, and_comm] using hbase
  · intro i j
    exact hvirt j i
  · intro i j
    exact hsigned j i
  · simpa [χ] using h00
  · intro i j hi hj
    have hbase := hInd j i hj hi
    rw [alphaIJ_swap_eq (W := W) (ω := ω) i j] at hbase
    simpa [χ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hbase

public theorem proposition_3_5_signed
    {G : Type u} [Group G] [Finite G]
    {W1 W2 W : Subgroup G}
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {i0 : I} {j0 : J}
    {ω : I → J → Section1.ClassFunction W}
    (h : hypothesis_3_1_statement W1 W2 W)
    (hω : notation_3_3_statement W1 W2 W I J i0 j0 ω) :
    proposition_3_5_signed_statement W1 W2 W I J i0 j0 ω h hω := by
  classical
  by_cases hcard_left : 5 ≤ Nat.card W1
  · exact proposition_3_5_of_left_card_ge_five
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
      (i0 := i0) (j0 := j0) (ω := ω) h hω hcard_left
  · have hcard_left_three : Nat.card W1 = 3 :=
      eq_three_of_odd_ge_three_not_ge_five
        (odd_natCard_left_of_hypothesis_3_1
          (W1 := W1) (W2 := W2) (W := W) h)
        (natCard_left_ge_three_of_hypothesis_3_1
          (W1 := W1) (W2 := W2) (W := W) h)
        hcard_left
    have hcard_right : 5 ≤ Nat.card W2 :=
      natCard_right_ge_five_of_left_card_three
        (W1 := W1) (W2 := W2) (W := W) h hcard_left_three
    have hswap := proposition_3_5_of_left_card_ge_five
      (W1 := W2) (W2 := W1) (W := W) (I := J) (J := I)
      (i0 := j0) (j0 := i0) (ω := fun j i => ω i j)
      (hypothesis_3_1_statement_swap h) (notation_3_3_statement_swap hω)
      hcard_right
    exact proposition_3_5_statement_of_swap
      (W1 := W1) (W2 := W2) (W := W) (I := I) (J := J)
      (i0 := i0) (j0 := j0) (ω := ω) h hω hswap


end CFSG.Section3
