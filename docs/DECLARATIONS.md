# From the preprint to Lean

Theorem 1.1 is [`Palomar.finite_simple_automorphic_loop_is_group`](../Solution.lean#L32).
It uses [`Palomar.kinyon`](../Palomar/Main.lean#L23). Theorems 1.3 and 1.4 restate
Proposition 3.3 and Theorem 6.6. The [separate Lean proofs](CONSEQUENCES.md) of Corollaries 1.2 and 8.1
are `Palomar.Loop.lagrange` and `Palomar.Loop.exists_elementOrder_eq_prime`.

The table links numbered results to declarations or fields used in their proofs.
The [Section 6 proofs](SECTION6.md) give the statements in the notation of the
revised paper, including both parts of Lemma 6.1. For Example 2.6 see
[the alternating group calculation](EXAMPLES.md). For Example 2.7 and the
counterexample to dropping simplicity in Lemma 6.3 see [the dihedral loops](DIHEDRAL.md).
The same file proves the lower bound of six and verifies all 36 products in the relabelling.

Run `python3 scripts/check_index.py` to compare the labels in [the paper](Proof.tex)
with [the index data](declarations.json). Use `--write` to regenerate the links.
Use `--section6` after building the [listed dependencies](SECTION6.md)
to check the new proofs in isolation. After `lake build Solution`, use `--lean`
for the index, supplementary proofs and both corollaries.

## Lean glossary

Here `L` is the loop and `ha` is a proof of `L.Automorphic`. The set
`L.involutionSquares` generates $Y$.

| Paper | Expression | Source |
| --- | --- | --- |
| $L_x$ | `L.left x` | [`Palomar.Loop.left`](../Palomar/Basic.lean#L32) |
| $P_x$ | `L.coreStep ha x` | [`Palomar.Loop.coreStep`](../Palomar/InnerAction.lean#L127) |
| $R_x$ | `L.right x` | [`Palomar.Loop.right`](../Palomar/Basic.lean#L33) |
| $\tau_x$ | `L.twist x` | [`Palomar.Loop.twist`](../Palomar/InnerRotation.lean#L25) |
| $G$ | `L.mlt` | [`Palomar.Loop.mlt`](../Palomar/Basic.lean#L38) |
| $\alpha_z$ | `L.shiftInner c z` | [`Palomar.Loop.shiftInner`](../Palomar/OddTransport.lean#L24) |
| $H$ | `L.inn` | [`Palomar.Loop.inn`](../Palomar/InnerAction.lean#L23) |
| $\{h_b\mid b^2=e\}$ | `L.involutionSquares` | [`Palomar.Loop.involutionSquares`](../Palomar/InnerSquare.lean#L153) |
| $J$ | `L.inversion ha` | [`Palomar.Loop.inversion`](../Palomar/Inversion.lean#L115) |
| $A(x,y)$ | `L.leftInner x y` | [`Palomar.Loop.leftInner`](../Palomar/Diamond.lean#L50) |
| $d_x$ | `L.label ha x` | [`Palomar.Loop.label`](../Palomar/Labels.lean#L23) |
| $x+y$ | `L.diamond x y` | [`Palomar.Loop.diamond`](../Palomar/Diamond.lean#L41) |

## Results

Lemma 5.1 in the paper starts from the fixed subloop. The Lean proof uses
maximality of the stabilizer to establish the normalizer equality first. The
[separate checks](EXAMPLES.md) also verify the fixed subloop proof.

| Result | Lean declarations |
| --- | --- |
| Lemma 2.1 | [`Palomar.Loop.simple_iff_normal`](../Palomar/Simplicity.lean#L120)<br>[`Palomar.Loop.inn_maximal`](../Palomar/InnerAction.lean#L34) |
| Lemma 2.2 | [`Palomar.Loop.transport_mul`](../Palomar/Inversion.lean#L50)<br>[`Palomar.Loop.transport_power`](../Palomar/Powers.lean#L43) |
| Lemma 2.3 | [`Palomar.Loop.power_add`](../Palomar/Powers.lean#L58)<br>[`Palomar.Loop.commute_left_right_power`](../Palomar/Powers.lean#L101) |
| Lemma 2.4 | [`Palomar.Loop.aaip`](../Palomar/Inversion.lean#L88)<br>[`Palomar.Loop.inversion_normalizes`](../Palomar/Inversion.lean#L168) |
| Lemma 2.5 | [`Palomar.Loop.label_equivariant`](../Palomar/Labels.lean#L45)<br>[`Palomar.Loop.label_injective`](../Palomar/Labels.lean#L59)<br>[`Palomar.Loop.coreStep_injective`](../Palomar/InnerUnique.lean#L26)<br>[`Palomar.Loop.coreStep_power`](../Palomar/DiagonalPower.lean#L19) |
| Lemma 3.1 | [`Palomar.Diagonal.biaffine_simple`](../Palomar/DiagonalDefects.lean#L168) |
| Lemma 3.2 | [`Palomar.Loop.irreducible_defect`](../Palomar/Affine.lean#L97)<br>[`Palomar.Affine.Laws.w2`](../Palomar/AffineLie.lean#L177)<br>[`Palomar.Affine.Laws.vanishes`](../Palomar/AffineLie.lean#L189) |
| Proposition 3.3 | [`Palomar.Loop.associative_of_regular_normal`](../Palomar/Affine.lean#L190) |
| Corollary 3.4 | [`Palomar.Loop.centralizer_eq_bot_of_normalized`](../Palomar/Socle.lean#L151)<br>[`Palomar.normal_nonsolvable_of_nonabelian`](../Palomar/Radical.lean#L18) |
| Lemma 4.1 | [`Palomar.Loop.even_iff_involution`](../Palomar/Parity.lean#L76) |
| Proposition 4.2 | [`Palomar.Loop.even_of_group_theorems`](../Palomar/Isolated.lean#L131) |
| Lemma 4.3 | [`Palomar.odd_prime_inverted`](../Palomar/OddRotation.lean#L24) |
| Lemma 4.4 | [`Palomar.Paired.trivial_of_centralizer`](../Palomar/InnerCommutator.lean#L94) |
| Lemma 4.5 | [`Palomar.InvolutionDisplacement.centralizes`](../Palomar/InnerSquare.lean#L119) |
| Lemma 5.1 | [`Palomar.Loop.inn_normalizer`](../Palomar/InnerAction.lean#L73)<br>[`Palomar.Loop.inn_normal_fixed`](../Palomar/InnerAction.lean#L87)<br>[`Palomar.Loop.inn_normal_twoGroup`](../Palomar/InnerAction.lean#L97) |
| Lemma 5.2 | [`Palomar.Loop.labels_fix_product`](../Palomar/InnerAction.lean#L171)<br>[`Palomar.Loop.involution_step`](../Palomar/InnerAction.lean#L185)<br>[`Palomar.Loop.commute_innerStep_iff`](../Palomar/InnerUnique.lean#L62)<br>[`Palomar.Loop.shift_pair_inverted`](../Palomar/InnerEven.lean#L167) |
| Lemma 5.3 | [`Palomar.Loop.inn_abelian_sqrt`](../Palomar/InnerRadical.lean#L81)<br>[`Palomar.difference_factorization`](../Palomar/InnerRadical.lean#L54) |
| Proposition 5.4 | [`Palomar.Loop.inn_abelian_eq_bot`](../Palomar/InnerRadical.lean#L110)<br>[`Palomar.Loop.inn_normal_nonsolvable`](../Palomar/InnerRadical.lean#L196) |
| Proposition 5.5 | [`Palomar.Loop.exists_odd_rotation`](../Palomar/OddRotation.lean#L83)<br>[`Palomar.Loop.odd_inner_pair`](../Palomar/InnerRotation.lean#L141) |
| Lemma 5.6 | [`Palomar.Loop.twist_factor`](../Palomar/InnerRotation.lean#L100)<br>[`Palomar.Loop.twist_conj`](../Palomar/InnerRotation.lean#L123)<br>[`Palomar.Loop.commute_twist_of_core`](../Palomar/InnerRotation.lean#L173) |
| Lemma 6.1 | [`Palomar.Loop.right_orbit`](../Palomar/DiagonalDelta.lean#L84)<br>[`Palomar.Loop.step_product_conj`](../Palomar/InnerRectangle.lean#L108)<br>[`Palomar.Loop.displacement_shift_sq`](../Palomar/InnerEven.lean#L58) |
| Lemma 6.2 | [`Palomar.Loop.shift_difference_commutes`](../Palomar/InnerEven.lean#L194)<br>[`Palomar.Loop.shift_commute_odd`](../Palomar/ShiftOdd.lean#L159) |
| Lemma 6.3 | [`Palomar.Loop.step_mul_step`](../Palomar/ShiftOdd.lean#L136)<br>[`Palomar.Loop.shift_difference_odd`](../Palomar/ShiftOdd.lean#L178)<br>[`Palomar.Loop.not_commutative_of_involution`](../Palomar/Parity.lean#L82) |
| Proposition 6.4 | [`Palomar.Loop.square_step_commutator`](../Palomar/InnerShift.lean#L49)<br>[`Palomar.Loop.square_step_exchange`](../Palomar/InnerShift.lean#L76)<br>[`Palomar.Loop.square_step_centralizes`](../Palomar/InnerShift.lean#L130)<br>[`Palomar.Loop.square_step_odd`](../Palomar/InnerShiftOdd.lean#L19) |
| Lemma 6.5 | [`Palomar.Loop.involutionSquares_normal`](../Palomar/InnerSquare.lean#L157)<br>[`Palomar.Loop.central_involutionSquares`](../Palomar/InnerSquare.lean#L172) |
| Theorem 6.6 | [`Palomar.Loop.left_square_of_involution`](../Palomar/InnerSquare.lean#L193)<br>[`Palomar.Loop.involution_right_sq`](../Palomar/InnerShift.lean#L33) |
| Lemma 7.1 | [`Palomar.Loop.right_displacement_centralizes`](../Palomar/DiagonalDelta.lean#L146) |
| Lemma 7.2 | [`Palomar.Loop.step_quotient`](../Palomar/DiagonalQuotient.lean#L83)<br>[`Palomar.Loop.exists_step_rotation`](../Palomar/DiagonalQuotient.lean#L44)<br>[`Palomar.Loop.shift_preserves_odd`](../Palomar/DiagonalTransport.lean#L150) |
| Lemma 7.3 | [`Palomar.Loop.coreStep_commuting_product`](../Palomar/InnerDirections.lean#L41) |
| Lemma 7.4 | [`Palomar.Loop.commute_right_shift`](../Palomar/DiagonalTransport.lean#L84)<br>[`Palomar.Loop.right_shift_power`](../Palomar/DiagonalTransport.lean#L125) |
| Proposition 7.5 | [`Palomar.Loop.right_power_of_step_inverted`](../Palomar/DiagonalTransport.lean#L160)<br>[`Palomar.Loop.left_power_of_step_inverted`](../Palomar/DiagonalTransport.lean#L178) |
| Lemma 7.6 | [`Palomar.Loop.inverse_pair_commutes`](../Palomar/DiagonalPair.lean#L136)<br>[`Palomar.Loop.inverse_pair_coprime`](../Palomar/DiagonalCoprime.lean#L26) |
| Proposition 7.7 | [`Palomar.Loop.exists_right_centralizing_involutions`](../Palomar/DiagonalCoprime.lean#L90)<br>[`Palomar.Loop.associative_of_centralizing_involutions`](../Palomar/InvolutionClosure.lean#L81) |
| Lemma A.1 | [`Palomar.Loop.diamond_irreducible`](../Palomar/Diamond.lean#L338)<br>[`Palomar.Loop.mul_diamond_squares`](../Palomar/DiamondAction.lean#L33) |
| Lemma A.2 | [`Palomar.Loop.edge_commutator_sq`](../Palomar/Minority.lean#L109)<br>[`Palomar.Loop.left_commutator_sq`](../Palomar/Minority.lean#L112) |
| Lemma A.3 | [`Palomar.Loop.line_diamond`](../Palomar/Line.lean#L83)<br>[`Palomar.Loop.line_move`](../Palomar/Line.lean#L100)<br>[`Palomar.Loop.line_conj`](../Palomar/LineAction.lean#L51)<br>[`Palomar.Loop.line_fixed_left_iff`](../Palomar/LineAction.lean#L42) |
| Proposition A.4 | [`Palomar.Loop.exists_involutive_translation`](../Palomar/TranslationSylow.lean#L177)<br>[`Palomar.Loop.involutivePoints_span`](../Palomar/TernaryLoop.lean#L115) |
| Lemma A.5 | [`Palomar.Loop.left_commute_square_image`](../Palomar/Sandwich.lean#L142)<br>[`Palomar.Loop.leftInner_fixes_square_image`](../Palomar/Sandwich.lean#L196) |
| Lemma A.6 | [`Palomar.Ternary.exists_trilinear`](../Palomar/TernaryExtension.lean#L47)<br>[`Palomar.Loop.exists_ternary_laws`](../Palomar/TernaryLoop.lean#L145) |
| Lemma A.7 | [`Palomar.Ternary.Trilinear.laws`](../Palomar/TernaryExtension.lean#L137)<br>[`Palomar.Loop.square_diamond_eq`](../Palomar/TernaryLoop.lean#L80) |
| Lemma A.8 | [`Palomar.Ternary.Laws.zero_comp`](../Palomar/Ternary.lean#L29)<br>[`Palomar.Ternary.Laws.left_left`](../Palomar/TernaryProducts.lean#L118)<br>[`Palomar.Ternary.Laws.right_left`](../Palomar/TernaryProducts.lean#L145)<br>[`Palomar.Ternary.Laws.right_right`](../Palomar/TernaryProducts.lean#L155) |
| Lemma A.9 | [`Palomar.Ternary.Laws.derivation`](../Palomar/TernaryProducts.lean#L224) |
| Lemma A.10 | [`Palomar.Ternary.Laws.four_central`](../Palomar/TernaryLie.lean#L129) |
| Proposition A.11 | [`Palomar.Ternary.Laws.exists_fixed`](../Palomar/TernaryFixed.lean#L86) |
| Proposition A.12 | [`Palomar.Loop.associative_of_inversion_eq_one`](../Palomar/ExponentTwo.lean#L31) |

## Reading the proofs

* In Lemma 3.1 both products appear in the proof of `biaffine_simple`. In Lemma 5.1
  the library first proves the normalizer equality by maximality. A fixed point
  $x$ then has $L_x$ in the centralizer and hence in $H$, forcing $x=e$.
  The [independent check](EXAMPLES.md) uses the paper's fixed subloop argument.
* The two parts of Lemma 6.1 are in [SECTION6.md](SECTION6.md). The proof of
  `orbit_at_pair` also handles negative powers. The auxiliary permutation
  $\rho_i$ in Lemma 6.1(b) is the inverse of the corresponding permutation in
  `InnerEven.lean`. The point identities of Lemma 6.2 appear together in
  `shift_at_pair`. The proof of `shift_centralizes_rotations` uses the square
  identity directly, without a simplicity assumption.
* For Lemma 6.3 the library derives noncommutativity from nontrivial inversion,
  simplicity and an involution distinct from the identity. See
  `shift_odd_of_nontrivial_inversion` for the combined statement. The identity
  in Proposition 6.4 follows by taking the inverse of `square_step_commutator`
  and using `square_step_exchange`. See `exchange_at_pair` and `exchange_central`.
* In Lemma 7.1 the library proves commutation before imposing $L_c^2=1$.
  For Lemma 7.2 the existence of the rotation, the power formulas and injectivity
  of $P$ give the bijection and order equality. Both divisibilities of Lemma 7.6
  occur in `inverse_pair_coprime`.
* In Appendix A, `Diamond.lean` proves the group laws for the auxiliary addition.
  The field `Ternary.Laws.add_mem` supplies closure. Proposition A.12 includes the
  one-element loop in its associativity statement. The paper then deduces order
  two in the nontrivial case.

## Finite group results

| Result | Source |
| --- | --- |
| Baer–Suzuki | [BaerSuzuki.lean](../vendor/CFSG/GroupTheory/BaerSuzuki.lean) |
| Glauberman's Z-star theorem | [ZStar.lean](../vendor/CFSG/LocalAnalysis/ZStar.lean) |
| Feit–Thompson | [OddOrderTheorem.lean](../vendor/CFSG/FeitThompson/OddOrderTheorem.lean) |
