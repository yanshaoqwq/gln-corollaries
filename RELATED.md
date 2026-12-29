# Related work and scope

## Related literature

The literature on matching densities and character comparisons includes

- Nahid Walji, [*Matching densities for Galois representations*](https://doi.org/10.1090/proc/12996).
- Kimball Martin and Nahid Walji, [*Distinguishing finite group characters and refined local-global phenomena*](https://doi.org/10.4064/aa170120-1-5).

For unramified extensions of quadratic fields, related references are Kôji Uchida’s [*Unramified extensions of quadratic number fields I*](https://doi.org/10.2748/tmj/1178242868) and [*Unramified extensions of quadratic number fields II*](https://doi.org/10.2748/tmj/1178242816).

The initial Crossref checks covered titles and DOIs. The references give context and do not amount to a complete comparison with these papers.

## Construction and computations

The standard inputs include Schur’s theorem on prime divisors of polynomial values, finite group character theory and the Chebotarev density theorem.

For positive $m\equiv1\pmod6$, the splitting field of $x^7-x-m$ gives an $A_7$-extension of

$$
K_m=\mathbb Q\left(\sqrt{6^6-7^7m^6}\right)
$$

unramified at every finite place. The case $m=1$ gives $\mathbb Q(\sqrt{-776887})$. The construction yields infinitely many distinct quadratic fields and permits agreement above any prescribed finite set of rational primes.

Writing $P_j$ for the permutation character on $j$-element subsets of seven letters, the two irreducible characters $P_2-P_1$ and $P_3-P_2$ have degree $14$. Counting fixed subsets shows that their traces agree precisely on elements of order prime to $3$. Since this set is closed under powers, their full Euler polynomials also agree precisely there. Chebotarev gives both matching densities as $7/9$.

For $r$ linearly disjoint splitting fields, the construction gives $2^r$ external tensor products of degree $14^r$ over the multiquadratic CM field $F$ obtained by composing the quadratic fields. For two choices differing in $d$ factors, the full Euler-polynomial matching density at finite places of $F$ is

$$
\frac{[X^0](7+X+X^{-1})^d}{9^d},
$$

where $[X^0]$ extracts the constant term. For $d=1$, this density remains $7/9$, while the ordinary trace matching density is

$$
1-\frac29\left(\frac{13}{28}\right)^{r-1}.
$$

The distinction arises because a common factor with zero trace forces both tensor traces to vanish even when the Euler polynomials differ.

## Conditional automorphic scope

Finite-image Artin reciprocity with cuspidality and local compatibility would give $2^r$ cuspidal representations of $\mathrm{GL}_{14^r}(\mathbb A_F)$ with conductor one, trivial central characters and identical archimedean parameters. No two would be twists of one another. Artin holomorphy alone would not suffice.

The upstream reference is the finite-image clauses of [`constantterm/gln` at commit `9924a35`](https://github.com/constantterm/gln/commit/9924a353b78b2920c20fdf585ae0e302d6206451). [Pull request #42](https://github.com/constantterm/gln/pull/42) concerns $\mathrm{PGL}_n$ and $\mathrm{GSp}_4$.

## Joint Sato–Tate estimates

Byoungwoo Lee, [*Location-Sensitive Sato–Tate Localization*](https://doi.org/10.5281/zenodo.24733411), gives matching fixed-dimensional bounds for reconstruction of rectangular masses from Chebyshev moments, with location-sensitive widths and a power of the logarithm. This is substantive overlap. We omit the separate fixed-dimensional minimax problem. The [joint estimates](JointSatoTate.md) track the cost as the number of curves grows and solve a different extremal problem for tests supported on an entire sign orthant.

Comparisons for two curves include [Kumar, Kumari and Mishra](https://arxiv.org/abs/2604.17532) on effective joint distribution and [Lee](https://doi.org/10.5281/zenodo.22158512) on short intervals with a growing modulus. See also [Amri](https://arxiv.org/abs/2610.36464) on finite Galois conditions and [El Kaouni](https://arxiv.org/abs/2610.42022) on moving targets. The search included GitHub, OpenAlex, selected preprints and their theorem statements. We make no claim of priority for the remaining results.

## Fixed fields and delayed disagreement

[ClassTower](ClassTower.md) uses prescribed splitting in an infinite unramified tower. For the general method of adding relations to impose local behavior, see Hajir, Maire and Ramakrishna, [*Cutting towers of number fields*](https://doi.org/10.1007/s40316-021-00156-8). For a different connection between ramification bounds and large degrees of irreducible representations, see [Rouse and Thorne](https://doi.org/10.2140/pjm.2014.271.243). The point here is the simultaneous family at **each** dyadic level, with a single matching set for all the pairs and a common density-one set of eventual trace vanishing. Neither unbounded degree nor high trace matching alone is a priority claim.

[DelayedMismatch](DelayedMismatch.md) gives a lower bound for the first distinguishing prime ideal while the ground field varies. [Brumley](https://arxiv.org/abs/math/0306052) studies effective multiplicity one, giving a complementary upper-bound perspective. [Fiorilli and Jouve](https://doi.org/10.1017/S1474748023000154) study the distribution of Frobenius elements and prime races. The short-sum argument uses the arithmetic van der Corput method. Compare [Wu and Xi, with an appendix by Sawin](https://doi.org/10.2140/ant.2021.15.2123) on algebraic trace functions. Here the local test comes from a family of translated septic covers. The proof keeps track of the growing number of shifts and passes from the count of good parameters to a count of distinct quadratic fields without assuming squarefree values.

## Search scope and limitations

The partial GitHub search included queries such as `"7/9" "cuspidal" "A_7" extension:tex` and `"A7" "GL14" "Chebotarev" extension:md`. A text search of 25 distinct candidate files from the returned hits checked for `GL14`, `matching density`, `776887` and `two 14-dimensional`.

Further searches used GitHub code search and OpenAlex for matching densities in class field towers, prescribed Frobenius conditions, effective multiplicity one and short sums over composite moduli. We inspected selected papers and public source files, including the claims in [langlands-research](https://github.com/arhancanli/langlands-research/tree/4df044874a565374987b75231cb1a359c3b7d993/claims). We did not identify the same combined statements in the material inspected. The search was limited in coverage and establishes no claim of novelty or priority.
