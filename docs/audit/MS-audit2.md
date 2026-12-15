# Independent audit of manuscript pages 21–36

No counterexample to Lemma 6, Corollaries 7–8 or the local matrix and root calculations on pages 21–36 was found. One sentence on page 25 overstates what its example proves. The preceding general argument supplies the missing justification. The checks below do not certify every external Lie-theoretic classification or rationality result.

## Wording correction

On page 25, last sentence, the author says that one matrix checks independence of the representative as well as nontriviality. Testing a single matrix proves nontriviality when its projective class moves. Agreement there alone would not imply equality of the induced automorphisms on the whole section. In this example the uniform identity $u^8=u^2$ for every $u$ in the four-element field gives equality on all matrices entrywise. More generally the preceding restriction argument already gives agreement on $K_0$ because $K_0$ lies in $T$. The distinction leaves the example and the general proof intact.

## Pages 21–23

* Lemma 6 allows factors of unequal sizes. A coordinate permutation in the induced action only moves between coordinates of the same size, by surjectivity of each coordinate projection and bijectivity of the conjugating map. A moved coordinate compares two independent uniform letters and contributes at least two thirds to mean displacement. The proof needs this threshold for every active coordinate, including auxiliary ones. For the nonabelian simple factors and the alternating group of degree four used here the threshold holds.
* The first projection is justified because coordinatewise left and right translations preserve the fibres. In proving normality of the projected multiplication group it matters that an element of $K_i$ acts coordinatewise, even though arbitrary elements of the setwise stabilizer may permute factors. The manuscript correctly restricts the factorization to $K_i$ at this point.
* The normal-kernel argument for a simple factor is valid. If a proper quotient with more than one point collapsed two points, their two translations would give a nonidentity kernel element. This strengthens the order bound to equality with the chosen coordinate size. Strict descent in Corollary 7 already follows from faithfulness and the properness of the original fixed set. Corollary 8 follows directly from the transporter $gL_x$.
* GAP independently verified the class sizes 3 and 6 in Section 5.1, and the edge-disjointness obstruction for all 24 permutations. The centralizer calculation in Section 5.2 is consistent with the subfield index $20160/168=120$ and the three involution class sizes $120,280,336$ in the index-two extensions of $\mathrm{PSL}_3(4)$.

## Pages 24–28

* The distinction between the rational points of a covering group and those of its image is essential in Section 5.4. The manuscript keeps it. The argument also needs the indicated lifting and standard-representative results for algebraic groups. The proof of strict descent in Lean does not independently certify these inputs.
* The Lang–Steinberg computation in Section 5.5 has the correct order of factors. From $a=b\tau(b)^{-1}$ and $a\tau(a)=1$ one gets $b=\tau^2(b)$.
* In Proposition 9, the highest root is long in the current component. Closure of the current root system under addition is enough to exclude the ambient roots $\beta+\theta$ and $\beta-\theta$ for a surviving root $\beta$. The pairing bound of two and the chosen torus order $s+1>2$ work also when $s=2$. The attached Python check generated roots from Cartan matrices for classical types through rank 12 and all exceptional types, checking this bound, exclusion of sums and differences, surviving supports and eventual type $A_1$ or $A_2$. This is a separate finite check.

## Pages 29–36

* The block calculations in Sections 7.1–7.3 isolate the stated sections. For an alternating four-space, commuting with both elementary transvections really does force each entry in the multiplicity-space array to be scalar. In the unitary semilinear case a skew-symmetric rational factor in odd characteristic is obtained after rescaling the Gram matrix. The equality $g^\sigma=B^{-1}g^{-T}B$ then follows since the scale cancels and $B^T=\pm B$.
* On page 33 the displayed subgroup of order 12 only gives an upper bound of 2160 on the nonalternating degree. The two outer involution class sizes in the GAP table for the index-two extension of $\mathrm{PSU}_4(2)$ are 36 and 540. This improves the bound and does not conflict with the manuscript.
* In Section 8.1 the two rank-one terms in $u_{e,f}-1$ have independent functionals and independent images, so the rank is two. The argument fixing all singular lines and then all vectors up to the same scalar works for Witt index two as well.
* For the Suzuki fusion argument, GAP independently checked that the two order-four classes of $\mathrm{Sz}(8)$ and $\mathrm{Sz}(32)$ are interchanged by inversion and that both order-four classes in $\mathrm{Sp}_4(8)$ are real. These finite checks leave the all-parameter assertion dependent on its cited results.
* For Sections 8.3–8.4 the order-two generator at $q=3$ acts as $-I$ on its plane, which still separates the complement. The symmetric form and trace-pairing calculations use odd characteristic exactly as required.

## Reproduction

The separate scripts are MS-audit2.g and MS-audit2-roots.py. The corresponding log files record all results. The character checks used GAP 4.14.0 and CTblLib 1.3.11.
