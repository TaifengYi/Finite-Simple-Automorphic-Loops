# Manuscript audit and corrections

The source is Yi Taifeng, *Finite simple automorphic loops and local descent*, the 60-page version supplied as `Group_theory (1).pdf`. The page numbers in this record are printed page numbers in that original version. The SHA-256 of that version is `3583950b2aa879a3d8fd7142352ae96eb8ab22865310ec92226e43699b5b2e45`. The original file has been left intact. Its text was reconstructed as editable LaTeX for this revision.

| Document | Purpose |
| --- | --- |
| [Revised manuscript](LocalDescent.pdf) · [LaTeX](LocalDescent.tex) | Full local descent argument with corrected examples, cross-references and appendices |
| [Revision note](Errata.pdf) · [LaTeX](Errata.tex) | Four-page summary of changes and checks |
| [Revision record by section](audit/REVISION.md) | Details of each mathematical repair, added justification and source discrepancy |
| [Main preprint](Proof.pdf) · [LaTeX](Proof.tex) | Theorem 1.1 gives the classification-free proof of the original Theorem 1 verified in Lean |

The Lean theorem proves Theorem 1 by a different argument. It does not establish every intermediate claim in the original proof. The manuscript review and the separate numerical replays found the issues below. No issue identified so far invalidates Theorem 1. This assessment does not certify the external classification results or tables cited in the manuscript.

## Corrections made in the revised manuscript

| Page | Finding | Resolution |
| --- | --- | --- |
| 3 | The choice of lifts on the two-dimensional block merits a determinant condition. Arbitrary invertible matrices extended by the identity need not give elements of the projective special linear group. | “The matrices in $\mathrm{SL}(V_2)$ extended by the identity on $V_3$ induce all inner automorphisms of $K$.” |
| 25, last sentence | Agreement on one matrix does not on its own establish independence of the representative. The preceding argument gives the stronger fact needed. | “The identity $u^8=u^2$ for every $u\in\mathbb F_4$ gives the same map on all entries. Taking $u=\omega$ shows that this common action moves a projective class.” |
| 28–29 | The assertion about every abstract automorphism of the centralizer exceeds the rank argument. | Establish invariance under the action of $\langle C_G(S),J\rangle$. That action suffices. |
| 35 | For a nonsplit torus the eigenvectors on the auxiliary plane may exist only over an extension field. | Identify the ground-field blocks as the kernel and image of $z-I$, then use eigenlines after scalar extension. |
| 38, ¶43 | The four sections at $q=3$ are $\mathrm{PSL}_2(3)\cong A_4$. The final simple-factor conclusion of Lemma 6 does not apply. | Use only the projection part of the lemma, then the three- or six-point test of §5.1. |
| 50, Table 4 | The field collineation row groups $\mathrm{PSL}_3(4)$ with the subgeometry argument. The proof of ¶11 on page 15 uses the order bound for that exception. For $s=2$ both comparison indices can be 3. | A separate entry for $(n,q)=(3,4)$ points to Table 3 and the end of ¶11. The degree is exactly 120. |
| 57, Appendix D.2 | The referenced `Automorphic_Loops_Certificates.g` was absent from the material supplied for review. | The revision includes the [reconstructed program](audit/Automorphic_Loops_Certificates.g) and [its transcript](audit/Automorphic_Loops_Certificates.log) from a new implementation of the printed tests. |

## Lean checks of the corrections

[ManuscriptChecks.lean](../Palomar/ManuscriptChecks.lean) and [MatrixLifts.lean](../Palomar/MatrixLifts.lean) are part of the supplementary build. These results do not rely on the loop theorem.

- **Page 3.** `no_special_representative` verifies the determinant obstruction over the field of eleven elements. `lift_inner_action` proves that the determinant-one block extensions centralize the given diagonal matrix and realize every inner automorphism of the indicated projective section. `centralizer_blocks` uses trace one to show that a projective centralizer really preserves both blocks in odd characteristic.
- **Pages 12 and 14.** `norm_scalar_fixed` proves the scalar belongs to the fixed field. `span_of_fixed` and `fixed_basis` give the change of basis in all characteristics. `semilinear_normal_form` combines these calculations with the [finite-field norm argument](../Palomar/BlocksLineField.lean) to produce a scalar $a\ne 0$ and an invertible $X$ with $aM=X(X^\sigma)^{-1}$.
- **Page 25.** `representative_independence` proves the eighth-power and square maps equal on all matrices over any field of order four. `projective_transvection_injective`, `moved_projective_class` and `fieldAction_nontrivial` separately verify the nontriviality test.
- **Page 26.** `lang_solution_fixed` checks the rationality step after the Lang equation has been solved. It assumes the given solution and does not assert the surjectivity part of Lang–Steinberg.
- **Pages 10, 15 and 50.** `subgeometry_bound` proves the strict numerical comparison for exactly $s\ge3$ among $s\ge2$. `card_psl_three_of_four` proves $|\mathrm{PSL}_3(4)|=20\,160$. `field_order_bound` injects $\mathrm{SL}_3(2)$ into the subgroup fixed by the field action. For the squaring automorphism, `fixed_representative` and `subfield_representative` prove the reverse inclusion after projection. `field_order_example` proves that the fixed subgroup has exactly 168 elements and index 120.

## Additional proof details, sharper bounds and source issues

- **Page 8.** The [erratum](https://doi.org/10.1142/S0218196721920028) to reference [4] concerns exponent 20. The fourth-power result remains valid. See [Bors and Shalev](https://doi.org/10.4171/JCA/51), p. 99. Lean now proves the needed coset result directly. The published small-order search and classification used by the paper are external to Lean.
- **Pages 12 and 14.** For $MM^\sigma=\nu I$, conjugation gives $M^\sigma M=\nu I$ and application of $\sigma$ gives $M^\sigma M=\nu^\sigma I$. Thus $\nu$ belongs to the fixed field before norm surjectivity is used.
- **Page 16.** The incorrect factorization of the order of $\mathrm{Fi}_{24}'$ is in reference [27], Table 1. The manuscript already flags the discrepancy and uses the correct ATLAS order in both indices. See [the calculation](audit/MS-audit1.md#numerical-certificates-and-source-discrepancy).
- **Pages 18–20.** In discussing the two actions in Theorem 5, distinguish faithfulness on the identity orbit from faithfulness after passing to a quotient. The action of $j$ on the orbit is inversion, which preserves the quotient fibres. No membership of $j$ in the image of the centralizer is needed.
- **Pages 21–23.** The stronger version of Theorem 5 gives an exact order. Lemma 6 carries this through to a nonabelian simple coordinate. The field example of §5.2 yields order 120.
- **Pages 24–27.** Distinguish rational points before and after a central quotient. Use the scheme-theoretic kernel in the lifting proof, since the kernel may be nonreduced. In the split field case distinguish the order $s+1$ of the parameter on the cover from the order of its image in the simple group.
- **Page 33.** The number 2,160 for the nonalternating case of the unitary example is an upper bound. The character table gives 540. The revision independently counts $8\cdot3\cdot2\cdot1=48$ ordered orthonormal bases, so the degree is $25920/48=540$.
- **Pages 35 and 40–43.** In the cyclic outer group cases the argument for an odd-power inverter uses the exclusion of $J$ from $G$. The revision also gives a uniform Suzuki calculation and supplements the $F_4(2)$ commands in §9.2.
- **Pages 44–45.** The rational conjugacy step uses connectedness of the full algebraic centralizer. An explicit additional reference and a proof of commutation for the graph-paired root subgroups appear in the [last audit report](audit/MS-audit3.md#proof-details-worth-spelling-out).
- **Pages 45–48.** The revision supplies the argument on the simply connected cover for the center of the unipotent radical and treats both rational torus signs in the diagonal case of $E_7$.
- **Authorship notice.** The declaration on page 1 predates the formalization. Each edited article now puts the requested declaration after the instructions for the Lean check.

## How the formal proof differs

1. **Page 1 and §§1–2.** The odd-order proof uses a normal subgroup of odd order supplied by Glauberman's Z* theorem. Its intersection with the multiplication group contains the label displacements. Feit–Thompson and the absence of a nontrivial abelian normal subgroup finish this case. The exponent-two proof instead works with an auxiliary elementary abelian law and a trilinear operation.
2. **Pages 5–10.** The characterization of simplicity, translation identities, equivariance of labels and inversion calculations are formalized. The main proof needs no O’Nan–Scott case split or result on fourth powers in automorphism cosets. The separate reduction to an almost simple group proves more than the main proof needs. The supplementary [proof of Lemma 3](DISPLACEMENT.md) derives the fourth-power obstruction on pages 7–8 directly from Baer–Suzuki and transfer. The [general coset theorem](../Palomar/FourthPower.lean#L48) also handles outer squares, with a Sylow argument in odd order. It avoids the external computation cited there.
3. **Pages 10–18.** The Lean parity argument proves both directions of the involution criterion. Extra modules verify the abstract power, product and character arguments, and exclude the alternating and projective special linear groups of dimension two. Their proofs do not use the published search below order 2,500.
4. **Pages 18–23.** The local descent construction is stronger in Lean. The identity orbit already gives a simple nonassociative loop, of order equal to the orbit size. Its multiplication group cannot have a nontrivial block system, since the action on blocks would have a nonidentity kernel containing the transitive simple group. This also applies after projection onto a nonabelian simple component under the hypotheses of Lemma 6.
5. **Pages 23–55.** The proof of Theorem 1 makes no use of the family analysis. It excludes a noncommutative even-order example by combining involution translations with an odd-order right translation centralizing all of them. The higher-rank supplementary results are partial. They do not purport to formalize all of §§6–9.

## Review files and reproduction

- [Pages 1–20 and Appendix D](audit/MS-audit1.md) covers the reduction, geometric arguments and the sporadic tests.
- [Pages 21–36](audit/MS-audit2.md) covers projection, rank-one groups, field and classical cases.
- [Pages 37–60](audit/MS-audit3.md) covers the remaining classical and exceptional cases, the tables and the appendices.

[Automorphic_Loops_Certificates.g](audit/Automorphic_Loops_Certificates.g) reconstructs the missing Appendix D companion from the tables and printed formulas. It checks each group, class name, column number, centralizer size, index and choice of test, and checks that the tests cover the inventory exactly once. The [separate GAP replay](audit/MS-audit1.g) also compares the character sum with the class multiplication coefficient. Neither program recovers the original missing file.

The four GAP programs were run using GAP 4.14.0 and CTblLib 1.3.11. Their output and both Python root-system transcripts matched on a second run. The GAP checks rely on library data. The Python calculations are finite checks of the diagrams and ranks indicated in the scripts. Neither calculation is an input to Lean.

For the tables in the edited paper, `python3 scripts/check_papers.py` compares the LaTeX rows with the GAP inputs. To repeat the computations from the repository root, run `python3 scripts/check_audit.py` with GAP and CTblLib installed. The script checks output byte for byte against `docs/audit/*.log`. A different library version may change the transcript. No search of all small loops was performed.

## Updated AI declaration

GPT 6.3 Astra had access to Visual Studio Code, Wolfram Alpha and Exa. GPT 6.3 Astra assisted substantially in Lean formalization, proof and manuscript writing. The author takes full responsibility for its contents.
