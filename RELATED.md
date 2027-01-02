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

For the finite-image constructions we use the Artin clauses of [`constantterm/gln` at commit `9924a35`](https://github.com/constantterm/gln/commit/9924a353b78b2920c20fdf585ae0e302d6206451). [Pull request #42](https://github.com/constantterm/gln/pull/42) concerns $\mathrm{PGL}_n$ and $\mathrm{GSp}_4$.

## Joint Sato–Tate estimates

Byoungwoo Lee, [*Location-Sensitive Sato–Tate Localization*](https://doi.org/10.5281/zenodo.24733411), gives matching fixed-dimensional bounds for reconstruction of rectangular masses from Chebyshev moments, with location-sensitive widths and a power of the logarithm. This is substantive overlap. We omit the separate fixed-dimensional minimax problem. The [joint estimates](JointSatoTate.md) track the cost as the number of curves grows and solve a different extremal problem for tests supported on an entire sign orthant.

Comparisons for two curves include [Kumar, Kumari and Mishra](https://arxiv.org/abs/2604.17532) on effective joint distribution and [Lee](https://doi.org/10.5281/zenodo.22158512) on short intervals with a growing modulus. See also [Amri](https://arxiv.org/abs/2610.36464) on finite Galois conditions and [El Kaouni](https://arxiv.org/abs/2610.42022) on moving targets. The search included GitHub, OpenAlex, selected preprints and their theorem statements. We make no claim of priority for the remaining results.

## Fixed fields and delayed disagreement

[ClassTower](ClassTower.md) uses prescribed splitting in an infinite unramified tower. For the general method of adding relations to impose local behavior, see Hajir, Maire and Ramakrishna, [*Cutting towers of number fields*](https://doi.org/10.1007/s40316-021-00156-8). For a different connection between ramification bounds and large degrees of irreducible representations, see [Rouse and Thorne](https://doi.org/10.2140/pjm.2014.271.243). The point here is the simultaneous family at **each** dyadic level, with a single matching set for all the pairs and a common density-one set of eventual trace vanishing. Neither unbounded degree nor high trace matching alone is a priority claim.

[DelayedMismatch](DelayedMismatch.md) gives a lower bound for the first distinguishing prime ideal while the ground field varies. [Brumley](https://arxiv.org/abs/math/0306052) studies effective multiplicity one, giving a complementary upper-bound perspective. [Fiorilli and Jouve](https://doi.org/10.1017/S1474748023000154) study the distribution of Frobenius elements and prime races. The short-sum argument uses the arithmetic van der Corput method. Compare [Wu and Xi, with an appendix by Sawin](https://doi.org/10.2140/ant.2021.15.2123) on algebraic trace functions. Here the local test comes from a family of translated septic covers. The proof keeps track of the growing number of shifts and passes from the count of good parameters to a count of distinct quadratic fields without assuming squarefree values.

## Critical erasure of prime traces

Two aspects of [the inverse theorem](PrimeErasure.md) have close precedents.

* [Walji](https://arxiv.org/abs/1812.11232) studies the density of places where the Hecke eigenvalues of two distinct cuspidal representations differ, including lower bounds from hypotheses on adjoint lifts and Rankin–Selberg products. In the two-column, equal-rank case the erasure scale here is $1/(2n^2)$ in a **smooth finite window**. A density bound for one difference does not give the least surviving energy of an arbitrary linear combination.
* [Chen, Fan and Luo](https://arxiv.org/abs/2211.11204) treat support and Fourier rank in finite group actions. [Shiwei Chen](https://doi.org/10.5281/zenodo.25460931) studies quantitative stability for Young and Hausdorff–Young inequalities on locally compact groups, including concentration on cosets and character phases. These works give context for the concentration mechanism in the compact group argument.

The specific question here is how to compute a small singular value from an incomplete list of cuspidals and an erased set of primes. The comparison uses a missing fraction of squared degrees, a surviving Frobenius weight, and the cost of completing the list by induction. The distinction between a fixed vector and a least eigenvalue matters for the error term.

## A quintic field in a compact tower

[Sarnak and Xue](https://doi.org/10.1215/S0012-7094-91-06410-0) study bounds for automorphic multiplicities. [Evra, Gerbelli-Gauthier and Gustafsson](https://arxiv.org/abs/2309.12413) treat the cohomological density problem for $\mathrm{SO}_5$. [Badulescu](https://doi.org/10.1007/s00222-007-0104-8) supplies background on global Jacquet–Langlands transfer for inner forms of general linear groups.

Cyclic induction can also produce high multiplicities. The questions in [the quintic construction](QuinticSpectrum.md) concern the prescribed non-solvable inducing data, simultaneous tests by a growing set of commuting Hecke operators inside a single eigenspace, and what a fixed set of places can distinguish within a specified class of parameters. The assertion that this eigenspace occurs at the first positive eigenvalue uses a separate archimedean hypothesis.

## Simultaneous edge values

[Zaman and Zhao, Theorems 1.4 and 4.1](https://arxiv.org/abs/2610.40267), already treat simultaneous edge values for a **fixed finite abelian group**. They prescribe small-prime Frobenius elements using cyclic subfields of prime cyclotomic fields. Their Theorem 1.4 gives a pattern of exponents determined by one group element. Theorem 4.1 allows a separate choice of Frobenius element at each small prime. This is an important precedent for the local prescriptions in [the multiquadratic construction](TwistExtremes.md).

Our question concerns nontrivial mixed symmetric powers of elliptic curves, rank $r$ allowed to grow, and a separate large or small demand for each twist and each mixed power. We optimize the common margin against the worst demand. The exact Walsh norm and the cost of small-prime deletion enter the upper bound.

For other related settings see [Lau and Wu](https://doi.org/10.4064/aa126-1-3) on symmetric powers at $1$ and [Heap and Li](https://doi.org/10.1007/s00208-024-02892-y) on simultaneous extreme values on the critical line.

## Zeros and poles after cancellation

[Bombieri and Perelli](https://doi.org/10.4064/aa-83-3-271-281) and [Srinivas](https://doi.org/10.4064/aa103-3-1) study distinct zeros of $L$-functions. See also [Fujii](https://doi.org/10.1090/S0002-9904-1975-13710-4) for comparison of Dirichlet zeros. [Hochfilzer and Oliver, Theorem 1.1](https://arxiv.org/abs/1910.02821) obtain infinitely many poles for certain ratios of a degree-three completed Artin function to the completed Riemann zeta function.

[Chen Jingzhi, Theorem 1.1](https://zenodo.org/records/25683996) gives a linear lower bound for the positive multiplicity difference for distinct Selberg-class functions of ordered degrees on **every** interval of length at least $C\log\log T$ with $C>2/\pi$, up to length $T$. For equal degrees both orderings apply. The theorem counts in the closed strip and gives a separate open-strip bound on $[T,2T]$.

[Our paper](ZetaSeparation.md) selects many disjoint intervals. For distinct Dedekind zeta functions of the same degree at least three the length is two, the lower bound on each surviving mass grows, and both signs occur in the same interval in the open strip. It does not give the result for every interval of length two. The microscopic ordered excesses for distinct quadratic fields and the conditional sharp-count patterns have different scales and hypotheses.

## The greatest prime factor race modulo four

[Sinha’s Question 2](https://mathoverflow.net/questions/433862/) asks for the growth of $f_3-f_1$. [Bailleul’s Problem 18](https://arxiv.org/pdf/2407.03530v1#page=7) asks for an asymptotic for $f_1-f_3$. [Ivić, Theorem 2, (2.10)](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=5) gives the same main term $x/2$ for both odd classes modulo four. His [Corollary 3, (2.13)](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7133.pdf#page=6) gives an unconditional expansion for the sum of $P(n)^{-r}$ for fixed $r>0$. [Sinha, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2608.06435v1#page=2) state a formula and eventual lead for each fixed $\Omega(n)=k\ge2$ under RH for both $\zeta$ and $\beta$. Their estimates are not uniform in $k$.

For the [unrestricted race](SinhaBias.md#1-the-question-and-the-comparison), [RH for $\beta$ alone](SinhaBias.md#9-removing-the-hypothesis-on-zeta) suffices. The lead equals half the exact sum of $P(n)^{-1/2}$ over $2\le n\le x$ up to relative error smaller than any fixed inverse power of $\log x$. The [Dickman equivalent](SinhaBias.md#8-the-dickman-integral) has relative error of order $\sqrt{\log\log x/\log x}$. This eventual lead does not settle Question 1 about a later tie.

## Trace agreement in degree three

For distinct unitary cuspidal representations of $\mathrm{GL}_3$ over a number field, [Walji’s discussion after Question 1.1](https://arxiv.org/pdf/1812.11232v3#page=1) predicts lower Dirichlet density at least $2/7$ for trace disagreement when neither representation is induced from a character. [Theorem 1.4](https://arxiv.org/pdf/1812.11232v3#page=2) gives $2/5$ when the adjoints are distinct and both adjoints and both products $\pi_1\boxtimes\pi_2$, $\pi_1\boxtimes\widetilde\pi_2$ are automorphic and cuspidal. With distinctness retained from the introduction, [Theorem 1.6(a)](https://arxiv.org/pdf/1812.11232v3#page=3) gives the lower bound $1/28$ under weak automorphy of both adjoints.

[Martin and Walji, Theorem 1.3](https://arxiv.org/pdf/1607.07586v2#page=2) give the sharp $2/7$ bound for inequivalent primitive irreducible degree-three representations of a finite group. The minimum for a given group is $2/7$ exactly when it has a $\mathrm{PSL}_2(\mathbb F_7)$ quotient. [Corollary 1.6(2)](https://arxiv.org/pdf/1607.07586v2#page=4) gives equivalence for primitive irreducible three-dimensional Artin representations with trace agreement on a set of density strictly greater than $5/7$. The subsequent automorphic suggestion compares full local factors. [Section 5.2](https://arxiv.org/pdf/1607.07586v2#page=13) gives $10/27$ as a lower bound when both projective groups are solvable.

[WaljiDensity](WaljiDensity.md#1-the-question-and-the-answer) treats inequivalent unitary cuspidal pairs under [a common correspondence, compatible Frobenius elements and prime sums in every rank](WaljiDensity.md#2-hypotheses). With the [projective classification](WaljiDensity.md#53-a-single-finite-projective-image), excluding character induction from every cubic extension gives equal natural and Dirichlet densities of $2/7$, $1/3$ or at least $10/27$. Excluding only cyclic cubics permits [density $5/18$](WaljiDensity.md#62-a-pair-missed-by-every-cyclic-cubic-test) when the base field may vary. The classical [comparison at all places](WaljiDensity.md#84-strong-and-weak-induction) requires [additional local input](WaljiDensity.md#74-what-is-needed-at-the-remaining-places).

## Distinct quadratic discriminants

[Kedlaya, math/0103234v1, 30 March 2001, p. 3](https://arxiv.org/pdf/math/0103234v1#page=3) suggested $2/n$ for distinct discriminant values. In the preprint of his [2012 article](https://doi.org/10.1090/S0002-9939-2012-11231-6), [1103.5728v2, 4 May 2011, Theorem 1.1](https://arxiv.org/pdf/1103.5728v2#page=2) gives $\gg X^{1/(n-1)}$ distinct squarefree discriminants in $[-X,X]$ for monic irreducible integral polynomials of degree $n\ge2$, with prescribed signature and fixed prime exclusions. [Corollary 1.3](https://arxiv.org/pdf/1103.5728v2#page=3) counts distinct discriminants of the corresponding degree $n$ fields. Corollary 1.4 gives the same bound for **real quadratic bases** unramified above the excluded primes and admitting an $A_n$-extension unramified at all finite and infinite places, for $n\ge3$.

Bhargava, Shankar and Wang count monogenic degree $n$ fields with normal closure group $S_n$ in [I, 1611.09806v3, 31 December 2021, Corollary 1.3](https://arxiv.org/pdf/1611.09806v3#page=3). For $n\ge3$, [II, 2207.05592v1, 12 July 2022, Theorems 3 and 4](https://arxiv.org/pdf/2207.05592v1#page=2) gives the exponent $(n+1)/(2n-2)$ for two counts. Theorem 3 counts degree $n$ fields with this group. Theorem 4 counts unramified $A_n$-extensions **in total** across real quadratic bases, and likewise across imaginary ones. Several fields can share a discriminant and one base can support several extensions.

For fixed $n\ge5$, signature and prime exclusions, [Distinct quadratic discriminants](DistinctDiscriminants.md#1-the-counting-question) bounds repetitions within one polynomial family. The resulting exponent for distinct signed values is $1/(n-1)+1/n-\varepsilon$, exceeding $2/n$ for $0<\varepsilon<1/(n(n-1))$. Each value determines a different quadratic base. Taking zero or one nonreal pair gives the everywhere unramified result for real or imaginary bases, respectively.

## Monogenic cubic fields

Bhargava, Shankar and Wang [I, 1611.09806v3, Theorem 1.2](https://arxiv.org/pdf/1611.09806v3#page=2) give the maximality density in weighted height. Their [Remark 5.6, (42)](https://arxiv.org/pdf/1611.09806v3#page=26) predicts the count of fields by discriminant. Bhargava, Hanke and Shankar [2010.15744v1, Definition 2.5 and Theorem 2.7](https://arxiv.org/pdf/2010.15744v1#page=8) retain a chosen element up to translation and isomorphism. Ploumidis [2609.33027v1, Theorem 41 and Remark 42](https://arxiv.org/pdf/2609.33027v1#page=33) discusses the bounded number of integral solutions of $F(u,v)=1$ for a fixed irreducible integral binary cubic $F$.

[Monogenic cubic fields](MonogenicCubics.md) uses the integer point estimate of Chan and Koymans [2611.31390v1, 23 November 2026, Theorem 1.2](https://arxiv.org/pdf/2611.31390v1#page=3). The [sieve](MonogenicCubics.md#6-summing-the-sieve) counts normalized irreducible polynomials generating maximal orders and [Section 7](MonogenicCubics.md#7-how-often-do-two-generators-occur) bounds exceptions to uniqueness before quotienting by field automorphisms. Ordinary abc enters only to [remove the cutoff](MonogenicCubics.md#8-removing-the-cutoff). Different fields sharing a discriminant count separately.

Two earlier preprints give the field asymptotic. [Ashvin A. Swaminathan, *Counting Integral Binary Forms by Invariants and by Discriminant*, v1, 21 December 2026](https://hexagonmath.org/abs/2612.05546), Section 1.5 and Theorem 1.8, treats every degree $n\ge3$ and each signature with an error $O(X^{1/2+1/n-\delta})$ for some $\delta>0$. The theorem also bounds the number of exceptional fields for uniqueness of generators up to sign and translation. Section 17 uses a truncated height inequality.

[Linh V. H. Le, *Monogenic Cubic Fields Ordered by Discriminant*, v3, 24 December 2026](https://hexagonmath.org/abs/2612.06259) ([archive](https://doi.org/10.5281/zenodo.25587564)), Theorem B, gives the cubic count with error $O_\varepsilon(X^{2/3+\varepsilon})$. Le uses $0<\pm D_K\le X$ and writes $c_\pm=9V_\pm/\pi^2$ in (1.1). The change $(u,v)=(-b,c)$ identifies the two area integrals up to their boundaries. Thus $V_\pm=C_\pm$ and $c_\pm=3C_\pm/(2\zeta(2))$. Replacing the weak inequality by our strict inequality amounts to replacing $X$ by $\lceil X\rceil-1$, which preserves the stated asymptotic. Theorems 8.2 and 9.2 give the count of maximal polynomials and the multiplicity estimate in the region $H<X^{2/3}/4$ for the Hessian invariant $H$. Le also uses rational abc and Chan–Koymans to control the remaining region. Our [Theorem 2](MonogenicCubics.md#results) uses a cutoff on the largest absolute centered conjugate. Our generator counts keep distinct classes before taking the quotient by field automorphisms. The proofs here do not use either preprint.

## Simultaneous radical limits

[Martin and Simpson](https://personal.math.ubc.ca/~gerg/index.shtml?abstract=TDSLPRAC) propose the full heptahedron and report an unconditional open set obtained by the circle method. Their author-hosted abstract describes a manuscript in preparation. The [conditional result for positive primitive sums](RadicalLimits.md) gives two-sided approximation throughout the closed region. Its lower bound for binary forms uses the classical [Belyi construction](https://doi.org/10.1070/IM1980v014n02ABEH001096). A separate rational map prescribes multiplicities in the fibers over the roots of the forms.

In [arXiv 1104.2635v2, Theorems 1–2](https://arxiv.org/pdf/1104.2635v2#page=2), Kane treats relatively prime triples of nonzero signed integers of sum zero with $\max_i|A_i|\le N$ and $r(A_i)\le |A_i|^{\beta_i}$ for $0<\beta_i\le1$. For fixed exponents with $s=\sum_i\beta_i$, his unconditional bounds are $\gg N^{s-1}/(\log N)^2$ for $s>1$ and $\ll_\varepsilon N^{s-1+\varepsilon}+N^{1+\varepsilon}$ throughout the range for every $\varepsilon>0$. These upper cutoffs use the individual heights in the definition on pp. 1–2. [Theorem 1 here](RadicalLimits.md#theorem-1-quantitative-attainment) takes $(a,b,-c)$ with $a,b>0$ and approximates each normalized logarithm on the common scale $\log c$, with restrictions on $c$, $a/c$ and the residue class.

[Luca and Pollack](https://www.pollack-math.net/research.html#paper37) study the maximal order of the prime factor count with multiplicity for one polynomial value. The [three-entry count](RadicalLimits.md#5-the-sharp-simultaneous-order-of-three-multiplicities) gives a growth exponent for large total multiplicity in every entry and a main term with a power saving for large powers dividing every entry.

## First leads in Chebotarev races

[Bailleul’s Problem 9](https://arxiv.org/pdf/2407.03530v1#page=5) asks about first leads against strong bias. [Fiorilli and Jouve, Theorem 2.17](https://arxiv.org/abs/2001.05428v2) give high bias for the dihedral comparison under their GRH and BM, with sharper density estimates under their additional LI. [Bailleul, Hayani and Untrau, Theorems 1.3–1.6](https://arxiv.org/abs/2603.20093v2) treat progression races, including conditional first-lead bounds with effective linear independence. Their [p. 4](https://arxiv.org/pdf/2603.20093v2#page=4) reports Schlage-Puchta’s simultaneous win by $1\bmod q$ under GRH.

[Theorem A](ChebotarevLeads.md) bounds the waiting time for the completely split count to take the lead without independence or a multiplicity cap under its stated Artin hypotheses. [Theorem B](ChebotarevLeads.md#7-a-family-designed-for-a-prescribed-delay) starts from the fusion mechanism of [Fiorilli and Jouve, Theorem 1.1](https://arxiv.org/abs/2012.12245v2). The residue sets encode the desired delay. A positive proportion of the tests have their first win in the selected interval unconditionally. Under H for the constituents of the odd twists, a selection using zero multiplicities gives high bias and recurrent wins for a positive proportion. This result concerns the moving family.

## Growing division fields and decreasing heat time

[Lee, v0.6r2, §§18–19](https://zenodo.org/records/21743631/files/Mixed_Frobenius_Character_Energies_v0_6r2.pdf#page=36) asks how to handle growing torsion level and vanishing heat time. His Theorem 6.3 and Proposition 12.1 give the heat identity and truncation with the full tail. Some shrinking times already follow at fixed field from his uniform estimates. His Theorem 12.3 gives $O(X^{-1}\log^2 X)$ for fixed field and heat under uniform hypotheses. The smaller zero sum visible in his proof of Theorem 10.1 and the separate errors in the proof of Lemma 10.3 explain the smooth $O(X^{-1})$ refinement with uniform control in degree.

Under [Amri, arXiv 2610.36464v2, Conjecture 3.4](https://arxiv.org/abs/2610.36464v2), his Proposition 3.1 combined with Lee's summation already yields the sharp-weight power range. [FrobeniusHeat](FrobeniusHeat.md) tracks degree, ramification and heat together, proves a conditional range without a critical-line hypothesis and gives a separate sampling obstruction. The two ranges leave the transition unresolved.

## Sign changes of the Chebyshev error

[Grześkowiak, Kaczorowski, Pańkowski and Radziejewski, Theorem 1](https://arxiv.org/pdf/2408.10399v2) give the unconditional lower bound $\gamma_1/\pi+1/60$ in our indexing. [Kaczorowski, Theorem 2](https://doi.org/10.4064/aa-45-1-65-74) gives $\gamma^*/\pi$ for the same lower limit, as stated in [Morrill, Platt and Trudgian, (2)](https://arxiv.org/pdf/1910.14203v3#page=2). Here $\gamma^*$ is the least positive ordinate of a zero attaining the supremum of the real parts of the nontrivial zeros, or $+\infty$ if the supremum is unattained.

[The finite argument](PsiChanges.md) takes [Best and Trudgian, Appendix A, Table 2](https://arxiv.org/pdf/1209.3843v3#page=13) in the integer sense of [their (1.1)](https://arxiv.org/pdf/1209.3843v3#page=1). It uses only the exclusion of nonzero relations on the first $100$ positive ordinates with each integer coefficient of absolute value at most $80$. It allows arbitrary relations involving later ordinates. The argument does not settle [Problem 1(c)](https://arxiv.org/pdf/2407.03530v1#page=7).

## Small increments of the Chebyshev error

[Martin’s entry 17, Problem 1(c)](https://arxiv.org/pdf/2407.03530v1#page=7) asks for an infinite lower limit of $W_\psi(T)/\log T$, allowing RH. [Grześkowiak, Kaczorowski, Pańkowski and Radziejewski, Theorem 1](https://arxiv.org/pdf/2408.10399v2#page=1) give the unconditional lower bound $\gamma_1/\pi+1/60$ with $\gamma_1$ the first positive ordinate. The [two-point asymptotic](PsiIncrements.md#1-the-question-and-the-two-conditional-results) requires **both RH and the infinite condition (D)**. The [finite computation of Best and Trudgian](https://arxiv.org/pdf/1209.3843v3#page=12) concerns initial segments and supplies neither premise. The finite target in Problem 1(b) is separate.

Problem 2 asks for methods beyond repeated averaging. Here a conditional normal limit near zero gives a crossing probability for the original error. Counting opposite signs on grids of different offsets relates this probability to the strict sign count.

## Prescribed radical sizes in primitive sums

For $0<x_i\le1$ and $s=\sum_i x_i>1$, [Kane, arXiv:1104.2635v2, 15 September 2014, Theorems 1 and 2](https://arxiv.org/pdf/1104.2635v2#page=2) gives a lower bound $\gg_x N^{s-1}/(\log N)^2$ for primitive signed triples of sum zero with $|A_i|\le N$ and $\operatorname{rad} A_i\le |A_i|^{x_i}$. [Section 5 of RadicalCounts](RadicalCounts.md#proof-of-theorem-1-and-the-strict-cutoffs) gives $\gg_{x,I} N^{s-1}$ with both inequalities strict, $(A_1,A_2,A_3)=(a,b,-c)$, $a,b>0$ and $a/c$ in a prescribed nonempty open interval $I\subseteq(0,1)$.

[RadicalCounts](RadicalCounts.md) also gives $\gg_{x,I} X^{s-1}$ primitive positive sums with $X<c<2X$, $a/c$ in a fixed nonempty open interval $I\subseteq(0,1)$ and all three radicals within constant factors of $X^{x_i}$. This holds for $x\in[0,1]^3$ with $s>1$ and $2(s-1)\ge\max_i x_i$ and in [additional ranges](RadicalCounts.md#theorem-2-further-ranges), including the [diagonal from $6/17$](RadicalCounts.md#corollary-equal-radical-sizes). The [Martin–Simpson abstract](https://personal.math.ubc.ca/~gerg/index.shtml?abstract=TDSLPRAC) gives no defining inequalities for its announced open set. [RadicalLimits](RadicalLimits.md#theorem-1-quantitative-attainment) treats the full limit region under ordinary $abc$.

## Higher roots and local prime ideal counts

[Hayani, Definitions 1.1 and 3.1, Questions 2 and 3](https://arxiv.org/abs/2607.23150v1) studies the first squarefree power where two root counts differ and the first where the induced functions differ. [Chen Jingzhi, Theorems 1.1 and 1.2](https://doi.org/10.5281/zenodo.25683915) realizes each divisor of the first index as an induction index for a given pair, and constructs a metabelian example for every squarefree first index greater than one. Chen's Lemmas 2.1 and 2.2 give the squarefree order decomposition and a separation by coset actions. Equation (2.3) compares root counts within one conjugacy class of the larger group, and the construction in §3 counts roots of the identity using fixed spaces. The stronger condition of [Hayani's earlier Definition 3.1](https://arxiv.org/abs/2404.06804v1) requires a zero count on one side.

[Root tables](RootTables.md) uses a single group for the entire box of integer tables, with a common multiplier even at powers having repeated prime factors. Both sides have roots at every separating index. The paper also gives a criterion for simultaneous first induction indices in a fixed group and realizes compatible equality partitions in symmetric groups. Its size bound concerns the group containing the whole box. It makes no claim about minimum orders for pairs.

For the prime ideal application, [Fiorilli and Jouve, Theorem 1.1](https://arxiv.org/abs/2012.12245v2) treats fusion with unequal square-root counts. [Their tower formula (53)](https://arxiv.org/abs/2001.05428v2) together with [Hayani, (2.2) and Proposition 2.2](https://arxiv.org/abs/2607.23150v1) already supplies the local inversion by taking jumps, and the unconditional leading asymptotic when the first indices agree. The paper applies these identities to prescribed tables, determines the attainable cycle types and ranks at arbitrary residue degree, and controls ramification in a chosen realization. The resulting natural densities refer to values at individual rational primes. For logarithmic densities of simultaneous signs of summatory counts under GRH, Artin holomorphy and the stated independence hypothesis, see [Bailleul and Hayani, Theorem 2.1](https://arxiv.org/abs/2508.04087v3).

## Prime values of binary cubic forms

The closing paragraph of [S. Y. Xiao’s Problem 11 in Hamieh, Kadiri, Martin and Ng](https://arxiv.org/pdf/2407.03530v1#page=5) suggests comparing distinct forms with asymptotically equivalent counts. [Exceptional primes and rigidity](CubicPrimes.md) counts common primes with unrelated representations and characterizes agreement up to finite symmetric difference. These questions concern fixed forms and differ from counting monogenic cubic fields by discriminant.

The cyclic-field bounds use [Evertse, Theorem 1.1](https://arxiv.org/pdf/1008.2268v1#page=2) for large rational approximants and [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604v1#page=2) for nondegenerate solutions in a multiplicative group of tuples. They need no prime-value asymptotic.

The [agreement criterion](CubicPrimes.md#6-a-finite-criterion-for-agreement) uses the positive short-square estimate in [Heath-Brown and Moroz (2002), Theorem 2.1](https://doi.org/10.1112/plms/84.2.257) for each fixed admissible restriction. Their [2004 paper, Theorems 1 and 2](https://doi.org/10.1112/S0024611503014497) treats primitive normalized translates and dilates, with infinitude under the fixed-divisor hypothesis and a short-square formula in the setting of (1.1). No full-range asymptotic or varying-modulus uniformity is used. [Fouvry and Waldschmidt, Theorem 1.1](https://arxiv.org/pdf/2206.03733v3#page=2) bounds common integer values for rationally inequivalent forms. [Stewart and Xiao, Lemma 2.4](https://arxiv.org/pdf/1605.03427v2#page=10) with [(1.8)](https://arxiv.org/pdf/1605.03427v2#page=3) bounds vectors at values with more than one rational automorphism orbit for a single irreducible cubic by $O_{F,\varepsilon}(X^{12/19+\varepsilon})$ in $0<|F(v)|\le X$.

For rational binary forms of degree at least three with nonzero discriminant, [Fouvry and Koymans, Theorem 1.7](https://arxiv.org/pdf/2404.11231v1#page=5) shows that equality of all values on primitive vectors determines the integral class. Their Corollary 1.4 describes equality on all integral vectors under condition (C1), including the index-two restriction in one pair of our examples. Restricting to prime values allows the [seven-class and four-class examples](CubicPrimes.md#8-exact-examples).

## Minimum degrees for higher-root races

[Hayani, Theorems 1.5, 4.1 and 4.2 and Question 1](https://arxiv.org/abs/2607.23150v1) gives the lower bound $8p^2$, a construction using consecutive quaternion groups, and $n_3=96$, $n_5=320$. We read the family on p. 4 with $\gamma=2\iota=2d$ as specified on p. 5. [Jingzhi Chen, Theorems 1.1–1.3](https://doi.org/10.5281/zenodo.25683915) gives the prescribed divisor embedding, identifies the least relative degree with the least group order for $P(2d)$, and disproves Hayani's proposed formula (5.1). Chen's Theorems 4.2 and 4.3 give the values at $17$ and $19$.

[Higher-root minima](HigherRootMinima.md) proves sharpness of Chen's Proposition 4.1 when $e=0$ and $p\ge7$, including $7$ and $31$, and of Hayani's $p-1$ construction at every Fermat prime. At $11$ and $13$ the respective upper bounds $5632$ and $6656$ in Chen's §4.2 are halved by two complements of order $256$. A restriction on all orders below $24p^2$ proves minimality. The bounds concern a single pair. [Root tables](RootTables.md) treats simultaneous prescription and equality patterns in a common group.

## Prime-root counts with equal class sizes

[Hayani, Definition 3.1 and Question 2](https://arxiv.org/abs/2607.23150v1) studies pairs first distinguished at a given squarefree index. For prime index $p$, [Jingzhi Chen, Theorem 1.2](https://doi.org/10.5281/zenodo.25683915) gives the unrestricted minimum $4p$. Equal class sizes appear in the fusion criterion of [Fiorilli and Jouve, Theorem 1.1 and the following remark](https://arxiv.org/abs/2012.12245v2) for square-root counts.

[Prime-root counts](PrimeTables.md) fixes the exponent $pq$, the target order $q$ and the number of distinct counts in a metabelian group. At $L=p$, [Root tables](RootTables.md#theorem-1) already gives arithmetic progressions and logarithmic growth of $\log |G|$ in their length for fixed primes. The new bounds match up to absolute constants as both primes vary. The lower bound counts the possible fixed dimensions and failures of linear equations in the derived subgroup.

## Real moments at simple critical-line zeros

The [problem list of Hamieh, Kadiri, Martin and Ng](https://arxiv.org/abs/2407.03530v1) prints $(k+1)^2$ in item 5, Problem 2, as the power of $\log T$ for the sum of $|\zeta(2\rho)/\zeta'(\rho)|^{2k}$. [Pearce-Crump](https://arxiv.org/abs/2606.12376v2) identifies the misprint immediately after (1.1) and uses $(k-1)^2$ for $k\ge1$. [Ng, Conjecture 1.11, (1.43)](https://arxiv.org/abs/2505.11295v1) predicts $(s/2-1)^2$ for power $s$ in the range $0\le s<3$. The substitution is $s=2k$.

Assuming the Riemann hypothesis (RH) and simplicity of all nontrivial zeros, Pearce-Crump's Theorem 6 gives the corrected lower bound for fixed rational $k\ge1$, and Corollary 7 gives the exponent $(k-1)^2-\varepsilon$ for fixed real $k\ge1$ and every $\varepsilon>0$. Under the same assumptions [Sinha, Theorem 4.4](https://doi.org/10.32469/10355/109524) and Pearce-Crump's Theorem 3 give the lower coefficient $1/(4\pi)$ up to $o(1)$ at $k=1$ for $0<\gamma\le T$. For the derivative alone [Gao and Zhao, Theorem 1.1](https://arxiv.org/abs/2208.06922v1) obtain the lower bound with exponent $(1+r)^2$ for power $2r$, $r<0$, under RH and simplicity. In the inverse moment convention $r=-k$.

[Lamzouri, Theorem 1.1](https://arxiv.org/abs/2610.26841v2) gives an unconditional positive lower proportion of zeros isolated from both neighbors in ordinate. [The moment bound here](SimpleZeroMoments.md) uses separation in the complex plane and imposes a derivative band as well as two-sided bounds on $|\zeta(2\rho)|$. For every fixed real $k>0$ the simple critical-line zeros passing those tests already give the corrected quotient lower bound unconditionally. Extending the ordinary quotient to a sum over all nontrivial zeros requires it to be defined there, for instance by assuming simplicity. The proof gives no leading coefficient for Problem 1 and no upper bound for the full sum.

The methods include a linear combination of zeta and its derivative with a Möbius mollifier, as in [Bui, §2.1](https://arxiv.org/abs/1410.2433v1), and approximation by polynomials on separate blocks of primes, as in [Heap, Radziwiłł and Soundararajan, (1)](https://arxiv.org/abs/1901.08423v1) and [Heap and Soundararajan, §2](https://arxiv.org/abs/2007.13154v1). [Gao, Theorem 1.1](https://arxiv.org/abs/2106.03057v1) treats positive derivative moments under RH. The argument here takes a joint limit with two independent complex shifts under a change of measure, detects a simple zero in that limit and compares the resulting sampling weights with the derivative at the detected zero.

[Maples and Rodgers, Theorem 1.2](https://arxiv.org/abs/1404.3080v2) give an unconditional central limit theorem for linear statistics of zeros at a uniformly sampled height, including counts in intervals of length $2\pi n(T)/\log T$ when $n(T)\to\infty$ and $n(T)=o(\log T)$. For convergence in distribution of the centered measure in a function space dual see [Fan, Theorem 1.5](https://arxiv.org/abs/2612.25550v1). [Theorem 8 here](SimpleZeroMoments.md#9-local-zero-counts-around-the-selected-zeros) gives simultaneous deterministic bounds around each selected simple zero while retaining the derivative moment lower bound.

[Yizhe Sun, Theorem 1.1 (1)](https://doi.org/10.5281/zenodo.25082711) states an upper bound under RH for inverse derivative moments on simple zeros with bounded local repulsion product, for $0<k\le1$. [Section 8](SimpleZeroMoments.md#8-uniform-growth-and-nearby-zeros) gives a lower bound on that family under RH for sufficiently large fixed product cutoff. Only the comparison giving two-sided order on the full product family uses Sun’s upper bound as an input.

[Theorem 9](SimpleZeroMoments.md#10-two-sided-order-under-tests-on-the-zeros-alone) uses the positions of all nontrivial zeros near a center. A disk factorization and a short Dirichlet polynomial give the moment upper bound for the entire family passing the two tests in (71) and the separation test. The result applies without RH for all fixed real exponents on both factors, with a lower bound on choosing the thresholds suitably. It leaves open the contribution from zeros failing these tests.

## The generalized Sun inequality

[SunPoint](SunPoint.md) concerns [Sun's problem](https://arxiv.org/abs/1204.6689v13)
and [Johnston, Leong and Tudzi](https://arxiv.org/abs/2408.04143v3),
Conjecture 1.4. The latter asks for an eventual inequality with the threshold
allowed to depend on $a$. Their Theorem 1.6 treats $a=3$.
[Mossinghoff and Trudgian](https://arxiv.org/abs/2007.14537v2), §5 and Table 1,
report the finite extrema for $a=2$, including the value at 3130.

Sihan Chen's preprints give the [$a=2$ inequality from 3078](https://doi.org/10.5281/zenodo.23575284)
and a [limsup bound for $a\ge3$](https://doi.org/10.5281/zenodo.23575496)
with a parameter-dependent threshold and a large-parameter expansion.
We use specific lemmas from the former and draw on the odd-part expansion
in the latter. The pointwise argument covers $2<a<3$, gives a uniform
threshold and proves the sharp cubic estimate, with the numerical and
analytic inputs listed in the paper. The exact limsup at two remains outside
this result. The comparison uses the linked versions and does not establish
priority.

## Maximizing the generalized Sun profile

[Chen, Theorem 5.3](https://doi.org/10.5281/zenodo.23575496) gives a complete arithmetic expansion of the limsup for large $a$. The statement explicitly distinguishes the expansion from attainment of the exact supremum at a fixed phase. [The maximizing phase](PhasePeak.md) gives the exact absolutely convergent series for every real $a\ge7$. Its proof controls the variation close to phase zero by counting multiples of powers of three in short intervals. The result leaves open smaller parameters including the critical case $a=2$.

## Sparse Picard-rank jumps and Frobenius angles

[Pham, Theorem 1.4(b), (1.6)](https://hexagonmath.org/pdf/2612.09323v2) gives an excess-jump bound which, as a proportion for the two quartics, is $O_X(B^{-1/211}(\log B)^{4/211})$. The [K3 paper](K3SparsePicard/SparsePicard.md) obtains $O_X(B^{-1/40}(\log(2B))^{1/20})$ under its hypothesis (H) by counting only the roots involving the assigned angles. The hypotheses differ. For interval discrepancy, [Amri, Theorem 4.1](https://arxiv.org/abs/2610.36464v2) already gives the dimension power for connected abelian varieties. See the [report](K3SparsePicard/REPORT.md) for scope and limitations.

## Near relations among Frobenius angles

[Dolgopyat and Fayad, Theorem B](https://arxiv.org/abs/1211.4323v3) prove a marked Poisson limit for small divisors with multiplicative coordinate weights. [Dolgopyat, Fayad and Liu](https://arxiv.org/abs/2103.08382v1) treat primitive approximations over a full height range in §9 and give abstract Poisson laws in §2.6. [Björklund and Gorodnik, Theorem 1.10](https://arxiv.org/abs/2201.05116v1) study separated heights. [Aggarwal and Ghosh, Theorems 1.4–1.5](https://arxiv.org/abs/2401.02747v3) treat joint geometric and arithmetic marks at fixed tolerance. The [near-relations paper](RareRelations/PoissonRelations.md) estimates total variation for labeled counts at arbitrary sampling heights, computes the effect of retaining multiples and gives a conditional transfer to K3 prime samples. See [§8](RareRelations/PoissonRelations.md#8-comparisons-and-references) for the comparison and [verification notes](RareRelations/VERIFICATION.md) for search limitations.

## First exceptional classes on self-powers

[White, §4, p. 130](https://www.numdam.org/item/CM_1993__88_2_123_0.pdf) interprets sporadic Hodge classes on powers by bounded group-ring annihilators. [Zarhin, Theorem 1.8](https://arxiv.org/abs/2005.04478v6) establishes finite detection for Tate classes. [Xie, Theorem 1.1](https://doi.org/10.5281/zenodo.25686142) optimizes the first codimension on the original variety in odd prime-power dimension. [First exceptional powers](FirstPower/FirstPower.md) bounds the first self-power itself and realizes an asymptotically matching logarithmic estimate in the Galois family for dimensions that are powers of two. See [§7](FirstPower/FirstPower.md#7-scope-and-sources) and [verification](FirstPower/VERIFICATION.md).

The [follow-up](FirstPower/AllDimensions/Powers.md) bounds the first power for arbitrary dimension using a determinant on a representation of the full group. It removes the restriction to Galois fields in the leading estimate and gives an odd-prime construction. [Saller](https://doi.org/10.5281/zenodo.23293296) studies generation of a defect lattice by Weil characters. [Li](https://doi.org/10.5281/zenodo.25220153) treats finite detection of the Tate conjecture for powers of K3 surfaces. The follow-up also distinguishes the first exceptional power from the earliest power attaining the minimum codimension. See [§7](FirstPower/AllDimensions/Powers.md#7-comparisons-and-sources) and the [verification notes](FirstPower/AllDimensions/VERIFICATION.md).

[Five exceptional Tate polynomials in dimension 27](FirstPower/Dimension27/Dimension27.md) answers the remaining-polynomial question on p. 56 of [Xie, *The first exceptional Tate classes in odd prime-power dimension*](https://doi.org/10.5281/zenodo.25686142). It classifies the five possible generating polynomials when the first exceptional codimension is nine, refines the list by angle rank and, in the Galois case, by the three groups of order 27. The proof combines the nine-triple character reduction with exact finite enumerations and gives explicit sign-row witnesses. This is a downstream classification of the stated setup, rather than a claim that the underlying question or all related Tate-class problems are new. The [verification record](FirstPower/Dimension27/VERIFICATION.md) states the Lean scope, numerical outputs and bounded literature search.

## Low Dedekind zeros in shrinking intervals

[Odlyzko, Open Problem 6.2, p. 132](https://www.numdam.org/item/JTNB_1990__2_1_119_0.pdf#page=15) already reports a GRH zero at height $O(1/\log n)$. [Tsfasman–Vlăduţ, GRH Proposition 5.2](https://arxiv.org/abs/math/0205129) gives qualitative convergence of the lowest height. [Trudgian and Zuniga Alterman, Theorem 1.2](https://arxiv.org/abs/2610.16010v2) prove an unconditional linear count in $[0,0.58]$. [Carneiro–Finder, Corollary 3(ii)](https://arxiv.org/abs/1504.01833v1) bounds gaps using the analytic conductor per degree. [The shrinking-interval paper](LowDedekindZeros.md) counts positive ordinates under ERH, uniformly even for bounded root discriminant. See [the comparison](LowDedekindZeros.md#7-comparisons-and-verification) and [verification record](LowDedekindZerosVerification.md).

[Unconditionally many positive Dedekind zeros approaching the real axis](StripZeros.md) gives a separate unconditional argument. For every number field and $0<T\le1/4$ it supplies an explicit lower bound in $(h,T)$, with $h$ of order $T\exp(-\pi/(4T))/\log(1/T)$. Choosing $T=A/\log\log W$ gives $W^{1-o(1)}$ zeros below $(A+o(1))/\log\log W$ for every $A>\pi/4$, and iterating the estimate gives at least $\log^* W-O_T(1)$ distinct positive ordinates in each fixed interval $(0,T)$. The proof uses positivity of the gamma and prime terms after removing low zeros, a disk-to-strip map, and a finite Taylor taper. It does not use ERH. The [verification record](StripZerosVerification.md) distinguishes the written analytic steps from the finite Lean and Node.js checks. This repository makes no claim that the result is first.

## The highest first zeros in degrees at least two

[Odlyzko's survey, p. 132](https://doi.org/10.5802/jtnb.22) reports the height-14 result. [Trudgian and Zuniga-Alterman, §7.2](https://arxiv.org/abs/2610.16010v2) discuss recovering the assertion for all degrees $n\ge2$. [The three largest first zero heights](FirstHeights.md) gives an elementary comparison after Hadamard factorization, with a lower bound on the number of positive ordinates strictly between $\sqrt8$ and $10$. A second comparison and finite certificates give an exact classification above height six.

[Zhao, §6](https://arxiv.org/abs/2503.15832v2) asks for the least conductor cutoff for a prescribed height. At height six, [Bennett, Martin, O'Bryant and Rechnitzer](https://arxiv.org/abs/2005.02989) already reduce the absolute-height question to a small finite check. Our [comparison](FirstHeights.md#7-comparison-and-verification) explains the distinction. The conductor bound here counts zeros in $1/2<|\gamma|<6$, including for nonreal characters.

## Sharp Dirichlet conductor cutoffs

[BMOR, p. 3](https://arxiv.org/pdf/2005.02989v1#page=3) report 241 as the largest conductor **in their data** without a zero of absolute height at most two. They give $1.2\cdot10^7$ as a sufficient cutoff. [O'Bryant's repository](https://github.com/truculentmath/DirichletCharacters) describes Rechnitzer's precise zeros through conductor 934. [Zhao, §6](https://arxiv.org/pdf/2503.15832v2#page=22) asks for the least cutoff at a given height and gives about $4.1\cdot10^9$ at height one under GRH.

[Sharp conductor cutoffs](DirichletCutoffs.md) uses a reflected rational function to reduce height two to conductors below 1540 and proves the classification with new finite checks. This gives the entire cutoff function from height two onwards. A second test, together with [Platt's Theorems 7.1 and 7.2](https://arxiv.org/pdf/1305.3087v1#page=14), gives the same cutoffs for nonreal zeros. A third gives $3.28\cdot10^9$ at height one unconditionally. The optimal cutoff at height one remains open.

## Separated zeros in short intervals

[Hall and Hayman, Theorem 1 as reproduced by Hayman](https://api.zbmath.org/v1/document/1526500) give a lower bound of order $(\log\log\log t)^2$ for distinct zeta zeros in a fixed interval at height $t$. [Zhao v2, Theorems 1–2](https://arxiv.org/pdf/2511.13898v2#page=4) gives a radius with leading constant $A=\pi(1+2\vartheta)/4$ under a degree restriction and $2A$ under the sole growth condition $X=\log C(t)/m\to\infty$.

[Separated zeros in short intervals](UniformGaps.md) gives $A$ under the latter growth condition with a different secondary term. For zeta in a fixed window the lower bound is $\gg_T\log\log |t|$ with explicit separation in the complex plane. The proof uses a contour integral with factors that suppress whole disks and preserve a sign near the central height. [The verification record](UniformGapsVerification.md) details the sources and limitations of the comparison.

## Butterfly regions and the secondary term for gaps

[Hayman's review of Hall–Hayman](https://api.zbmath.org/v1/document/1526500)
reports a butterfly region for zeta with central half-width
$(\log\log t)^{-\kappa}$ and wing slope $\tan(\pi\alpha/2)$ for
$0<\kappa<\alpha/2$, including some varying parameters.
[The butterfly paper](Butterfly.md) reaches each fixed
$0<\kappa<\alpha<1$ and the scale with exponent $\alpha$ up to a
constant factor. Its outer height bound uses the maximum of the two
terms. It gives a lower bound with Euclidean separation and weights
depending on horizontal position.

For zeta, [Zhao, p. 1](https://arxiv.org/pdf/2511.13898v2#page=1)
quotes the Hall–Hayman radius with denominator $w-\log\log w-32$,
where $w=\log\log\log t$. The new strip bound gives
$w-\log\log\log w-O(1)$ for that denominator and also treats general
degree under the growth condition $X\to\infty$. See the
[verification record](ButterflyVerification.md) for the limits of
the comparison.

## Separated low Dedekind zeros

For fields of growing degree with bounded root discriminant, the parameter $X$ above can remain bounded at height zero. [Separated low zeros of Dedekind zeta functions](SeparatedDedekind.md) instead uses $W=n+\log D$. At the shrinking scale of [the strip estimate](StripZeros.md), it gives $\gg_\delta\log\log W$ separated points and a lower bound for the multiplicity remaining after disk deletions. Different points may have equal ordinates. The argument replaces low poles by hyperbolic cotangents and chooses a positive average of Taylor truncations. The polynomial for one conjugate pair uses the classical degree in [Kepka and Korbelář, Theorem 2.2](https://arxiv.org/pdf/1210.6868v1#page=3).

## Sector signs and the cost of the pole

[Gorbachev, Ivanov and Tikhonov](https://arxiv.org/pdf/1904.11328v1#page=1)
optimize a sign-change radius times bandwidth under positive
definiteness and moment conditions. [Carneiro, Ismoilov and Ramos](https://arxiv.org/abs/2408.01186v1)
treat a bandlimited sign problem with integration against a measure.
[Fourier tests on sectors](SectorTests.md) imposes a sign on the real
part in two complex sectors and one Fourier difference at a shrinking
mesh. The quantity minimized is logarithmic growth on a disk or,
under extra frequency signs, at a specified imaginary point.

For Dedekind zeta functions the construction works for all fields
with $n+\log D$ large. The central width shrinks faster than the
height in the [strip estimate](StripZeros.md), but the wings permit
higher zeros off the line. The count includes multiplicity.
[The comparison in §6](SectorTests.md#6-comparisons-and-limitations)
explains the distinction from the separation results and the scope
of the lower bound for test functions.

## Discrete Fourier signs and the pole

[Sampling Fourier signs at primes](SampledPoles.md) replaces the
half-line sign in [the sector estimate](SectorTests.md) with discrete
samples and an archimedean condition. The logarithmic moment in
that condition controls the integrated error between samples.
[Carneiro, Milinovich and Soundararajan](https://arxiv.org/abs/1708.04122)
use Fourier optimization to study prime gaps. Here the
[Baker–Harman–Pintz interval](https://api.zbmath.org/v1/document/1696343)
gives a sufficiently fine mesh. The counterexample without the
archimedean condition also works for all integer logarithms.

## Tail weights and samples in a progression

[The prime moment paper](PrimeMoments.md) improves on the
logarithmic weight in [SampledPoles](SampledPoles.md) by comparing
a weighted prime measure to Lebesgue measure above a cutoff
depending on the observation point.
[Carneiro, Milinovich, Quesada-Herrera and Ramos](https://arxiv.org/abs/2404.08380)
apply Fourier optimization to the least prime in a progression.
Here the progression specifies which samples of the test have
a sign. The sharp tail order uses only the zeta case of
[the fixed zero-free half-plane input](PrimeMoments.md#1-definitions-and-results).
Growing moduli use the uniform Dirichlet clause. The counterexamples
and the larger sufficient weights are unconditional.

## Omitting sign constraints at arbitrary frequencies

[Logan's extremizer as recorded by Gorbachev, Ivanov and Tikhonov](https://arxiv.org/pdf/1904.11328v1#page=1)
appears in the limit in [Missing Fourier signs](MissingSigns.md).
[Ismailov](https://arxiv.org/abs/2302.05308v4) studies measures of
positivity sets of trigonometric polynomials and almost periodic
functions. Here the exceptional set is measured with prime weights.
A high interval of fixed logarithmic length suffices to cancel
the pole. The [initial omission](PrimeMoments.md#7-a-gap-that-hides-the-pole)
has a different scale. See [§7](MissingSigns.md#7-comparisons)
and the [verification record](MissingSignsVerification.md).

## The pole curve and the measure of a positive set

[Carneiro, Ismoilov and Ramos](https://arxiv.org/abs/2408.01186v1)
solve a last-sign-change problem under de Branges assumptions.
[The pole curve](PoleCurve.md) allows a disconnected, even unbounded
positive set. A partial fraction decomposition reduces a bound on
its total length to single intervals of the same length. Optimizing
the frequency and phase of a cosine weight gives the full sharp
bound up to the [cancellation threshold](MissingSigns.md).
See [the weighted consequence](PoleCurve.md#8-a-weighted-consequence-and-comparisons)
and the [verification record](PoleCurveVerification.md).

## Power weights and the length of the positive set

[Carneiro, Ismoilov and Ramos, Corollary 5](https://arxiv.org/pdf/2408.01186v1#page=8)
give the sharp radius about zero for power weights.
[Ramos, Corollary 7](https://arxiv.org/pdf/2404.07832v1#page=22)
gives a kernel equation for the multiplication problem at any
fixed center. [The length theorem](BesselLengths.md) optimizes
over all locations and allows disconnected positive sets of
finite length. The stability argument uses the same nonnegative
factor for every right endpoint. For powers above two it gives
a sharp lower bound on how far a near-minimizer must move.
See [§8](BesselLengths.md#8-comparisons) and
[the verification record](BesselLengthsVerification.md).

## Positive area on a sphere

[Deikalova (2006)](https://elar.urfu.ru/handle/10995/24601)
gives the order in the degree for both the unrestricted and
the zonal problem. For the one-dimensional weighted problem,
[Tikhanovtseva (2010)](https://www.mathnet.ru/eng/timm664)
already obtained asymmetric exterior intervals in degree two.
[Ismoilov, Corollary 5](https://arxiv.org/pdf/2606.02299v1#page=8)
gives single-cap upper bounds in all degrees.
[The local classification](SphericalCaps.md) tests zonal candidates
against all spherical perturbations of the allowed degree.
For even degrees on $S^d$ with $d>2$ it gives a strict improvement,
a unique optimal pair in the proposed family, and the first
correction to the area gain. See
[§7](SphericalCaps.md#7-comparison-with-earlier-results)
and the [verification record](SphericalCapsVerification.md).

## The same ultraspherical weight for area and mean

[Tikhanovtseva (2010)](https://www.mathnet.ru/eng/timm664)
solves the quadratic problem.
[Kuznetsov and Tikhanovtseva (2012)](https://www.mathnet.ru/eng/timm880)
give a two-root variation, bounds on the number of intervals,
and the cubic solution. [Tikhanovtseva (2014)](https://www.mathnet.ru/eng/timm1049)
gives the order in the degree. The upper estimate there already
contains the limiting constant.
[The all-degree result](WeightedIntervals.md) proves exact
minimality and uniqueness for all real $\alpha>0$. The two-cap
calculation from [the local theorem](SphericalCaps.md) selects
the parameter once all other sign patterns have been excluded.
See [the proof checks](WeightedIntervalsVerification.md).

## Halfspace depth of Dirichlet laws

[Paindaveine and Van Bever, Theorem 2](https://arxiv.org/abs/1705.04974v2)
give the symmetric depth formula for parameters up to one.
Their [Tyler shape depth, Theorem 3.5](https://arxiv.org/abs/1706.00666v4)
includes the unrestricted minimum for real quadratic spherical
harmonics. [Arab, Oliveira and Wiklund, Corollary 7](https://arxiv.org/pdf/2005.08204v4#page=8)
compare the beta probabilities at their means.
[Eriksson, Theorem 1 and Corollary 4](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/)
give the depth for arbitrary positive parameters and classify
critical cuts. This settles the extension asked about in §4 of
the simplex paper. [The conditional moment proof](DirichletDepth.md)
also treats prescribed signs and inertia. The
[expansion at a moving point](DirichletDepth.md#5-moving-the-point)
describes the deepest point for parameters near symmetry.
See the [proof checks](DirichletDepthVerification.md).

## Thresholds for Gaussian trace estimation

[Hallman](https://arxiv.org/abs/2411.15454v1) reduces pairwise
comparisons to modes and inflections of augmented gamma sums.
[Roosta-Khorasani and Székely](https://arxiv.org/abs/1601.04731v1)
give the earlier majorization result for nonnegative weights.
[Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/references/colbrook-transfer-2026-09-11/manuscripts/04_gamma_auxiliary_counterexamples.tex) gave counterexamples to the two auxiliary
upper bounds. Stepaniants proved the relative and absolute
trace inequalities in [RA-12](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-12/solution.md) and [RA-13](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md).
His identities at modes and inflections and the minimum
positive donor are central to the argument.
Using [Kwaśnicki's bell-shape result](https://arxiv.org/pdf/1710.11023v3#page=3),
[the threshold paper](TraceThresholds.md) obtains estimates
for arbitrary augmented pairs with sharp first-order shifts,
and treats signed transfers by using small positive recipients.
See the [proof checks](TraceThresholdsVerification.md).

## Noncentral gamma sums and repeated Gaussian measurements

[Eriksson's centroid theorem](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/) gives the sharp minimum,
equality cases and common-shape quartic stability.
His [standardized envelope](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/) treats signed central
sums of a common shape. The [noncentral norm problem](https://airr.science/papers/ARR-2026-6W48CJEYM39X7RT0/)
has a fixed mean and nonnegative coefficients.
[The skewness comparison](GammaSigns.md) uses a fixed variance,
allows noncentralities and either sign, and compares the whole
survival function with a single central gamma law when the
minimum shape is sufficiently large. The relative expansion
controls competitors arbitrarily close to that law.
See the [literature and verification record](GammaSignsVerification.md).

## Gamma translation kernels and density crossings

[Karlin's central gamma criterion in Khare, Theorem 1.2](https://arxiv.org/abs/2008.05121v2)
and [Yu's noncentral log-concavity theorem](https://arxiv.org/abs/1106.5241v1)
are relevant to the order-three translation result.
[The crossing proof](GammaCrossings.md) uses a positive
remainder in the gamma density equation, two-scale Wronskians
and a reduction from mixtures to pairs. It gives explicit
shape bounds and counts crossings with a fixed gamma law.
For the role of Gaussian smoothing, earlier spectral-cap
bounds and the precise scope of the Lean proofs, see the
[verification record](GammaCrossingsVerification.md).

## Fourth convex order at fixed skewness

[Pang, Theorem 2.1 and (12)](https://arxiv.org/abs/2609.05914v1)
gives a three-moment upper comparison for central Gaussian
quadratics. His chord argument works on the shorter scale
interval in [the fourth-order paper](GammaOrder.md#3-proof-of-the-two-mixture-bounds).
[GammaSigns, (19)](GammaSigns.md#10-the-two-crossings-near-the-mean)
already bounds the fourth moment from above. The Erlang mixture
comparison also gives the lower law, handles linear terms and
yields two attainable endpoints under a shape constraint.
For the relation to moment fitting and Gaussian chaos inequalities
see the [verification record](GammaOrderVerification.md).

## Fifth moments with a lower bound on gamma shapes

[Principal representations](https://arxiv.org/abs/1306.4872v1)
give moment extrema on a prescribed interval.
[Clark](https://arxiv.org/abs/2610.19233v2) uses Gauss quadrature
for gamma fitting of Bessel exit times. In the centered signed
problem, a shape floor constrains the mass at each nonzero scale.
[The fifth moment paper](GammaFifth.md) finds the sharp support
bound, determines which excluded two-node values are recovered
by three terms and distinguishes two cases for the distance across
a gap. See the [verification record](GammaFifthVerification.md)
for the comparison with earlier results on power sums and
higher convex orders.

## Exact matching and total variation for gamma sums

[Riener](https://arxiv.org/abs/1409.0699v2) gives a degree
principle for sparse symmetric constraints. For approximation
by gamma convolutions see [Furman, Kuznetsov and Miles](https://variancejournal.org/article/141992.pdf)
and [Clark](https://arxiv.org/abs/2610.19233v2). The
[compression paper](GammaCompression.md) keeps the shape floor,
can preserve integer multiplicities and gives a uniform total
variation bound over signed inputs. Its lower bound uses a
matrix built from logarithmic derivatives. Compare the
trigonometric moment matrices for Gaussian mixtures in
[Ma, Wu and Yang](https://arxiv.org/abs/2404.08913v2).
The [verification record](GammaCompressionVerification.md)
details the different constraints, metrics and proofs.

## Gaussian coordinate count and higher convex order

[The coordinate paper](CoordinateCompression.md) counts independent
normals with multiplicity. [The previous bound](NoncentralCompression.md)
counts distinct scales. The new sign count controls the actual
coordinate count and also gives extremal laws for all orders.
[Pang, Theorem 2.1](https://arxiv.org/abs/2609.05914v1) gives a
fourth-order gamma envelope for Gaussian quadratic forms.
[Fourth-order comparisons](GammaOrder.md) treat skewness with
linear terms and a shape floor. For higher orders the new extremizers
stay within the fixed shape class. The next moment fills an interval,
whereas [central sums with variable shapes](GammaFifth.md) can have
a gap. See the [verification record](CoordinateCompressionVerification.md).

## Exact fitting with noncentral parameters

[Noncentral compression](NoncentralCompression.md) matches
$2N$ nontrivial cumulants of a centered law with $N$ terms.
An inward movement at a central scale and a noncentral mass
cancel to first order. Their second variation realizes a
signed Hermite interpolation direction, keeping the original
shapes. A squared nodal polynomial rules out another moment
in general, even allowing arbitrary positive fitted shapes.

[Clark](https://arxiv.org/abs/2610.19233v2) uses Gaussian
quadrature for Bessel exit times. The [spectral approximation
project](https://github.com/satoof2/gaussian-quadratic-compression/blob/cedf3300821be2b1d54d004644dad2ae651b6283/docs/proof.md)
uses arbitrary positive real degrees of freedom to approximate
a joint law. [Ahmed et al., §3.5.1](https://arxiv.org/abs/2605.09577v1)
also discuss high-order fitting by gamma mixtures. See the
[verification record](NoncentralCompressionVerification.md)
for the comparison with independent sums, the scope of the
proofs and the search limits.

## Uniform recovery from moments

[Nourdin and Poly](https://arxiv.org/abs/1205.2682v4) analyze
convergence in total variation on Wiener chaos. For a quantitative
bound toward a fixed second chaos target see
[Arras, Azmoodeh, Poly and Swan](https://arxiv.org/abs/1704.01376v2).
[Do and Dao](https://arxiv.org/abs/2611.36890v1) give sharp
moment recovery rates for Gaussian location mixtures.
[Moment stability](GammaStability.md) bounds total variation
between two varying noncentral gamma sums without a common
smoothing kernel. The [verification record](GammaStabilityVerification.md)
compares the hypotheses and distinguishes the mathematical
precision threshold from computational or sampling costs.

## Search scope and limitations

The discriminant comparison uses the four arXiv versions cited above. The dates are version dates. It does not survey all results on discriminant multiplicities or the special case of quintic fields.

The short-interval search covered selected GitHub code, OpenAlex and Crossref results on distinct zeros, poles of Artin quotients and short-interval counts. It included the multiplicity-difference result above.

For the work on prime erasures, compact towers and simultaneous twists, we searched GitHub, OpenAlex and Crossref and compared selected papers on Fourier concentration, refined multiplicity one, spectral multiplicities and extreme values. In particular, the small-prime prescription in Zaman and Zhao predates the twist argument here.

The partial GitHub search included queries such as `"7/9" "cuspidal" "A_7" extension:tex` and `"A7" "GL14" "Chebotarev" extension:md`. A text search of 25 distinct candidate files from the returned hits checked for `GL14`, `matching density`, `776887` and `two 14-dimensional`.

Further searches used GitHub code search and OpenAlex for matching densities in class field towers, prescribed Frobenius conditions, effective multiplicity one and short sums over composite moduli. We inspected selected papers and public source files, including the claims in [langlands-research](https://github.com/arhancanli/langlands-research/tree/4df044874a565374987b75231cb1a359c3b7d993/claims). We did not identify the same combined statements in the material inspected. The search was limited in coverage and establishes no claim of novelty or priority.
