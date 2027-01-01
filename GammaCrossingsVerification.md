# Checking the two tail crossings and three density crossings

[The paper](GammaCrossings.md) contains the analytic proof.
The shape conditions are sufficient. There is no claim of
optimality for the cutoffs on the individual shapes. The
order-three translation-kernel classification in Proposition 2
has its own necessity argument.

## Dependence on earlier work

* [Eriksson, *Sharp centroid cuts for gamma laws and Gaussian quadratics*, Theorem 2](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/)
  is the input placing the two crossings on opposite sides of
  zero when every shape is at least the reference shape. The
  proof of the number of crossings uses equality of means.
* [Eriksson, *Sharp one-sided tails of standardized Gaussian quadratic forms*, §1 and Lemma 3](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/)
  gives a sharp upper envelope for a common central shape and
  uses a convexity proof for Gaussian smoothing of mixtures of
  exponentials. That proof is repeated with attribution in §4.
  It is the second-derivative case of a result of
  [Kwaśnicki, Theorem 3.7](https://arxiv.org/abs/1710.11023v3).
  The latter explicitly allows an atom. Here an increment
  can also have shape two, and the comparison holds against
  one fixed reference at all levels.
* [Hallman, Appendix A.2](https://arxiv.org/abs/2411.15454v1)
  uses augmented densities in variance-preserving transfers.
  [Stepaniants, RA-13, §§1–8](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md)
  gives spectral-cap bounds for central signed sums of common
  shape at prescribed large deviations. See also the
  [trace paper](TraceThresholds.md). The scale condition (2)
  can be asymmetric and incorporates noncentralities. We
  obtain interlacing and a density-ratio statement. We do
  not specify an absolute location for the last crossing
  under (2) alone.
* [Yu](https://arxiv.org/abs/1607.02689v1) and
  [Eriksson, *How often can majorized gamma sums cross?*](https://airr.science/papers/ARR-2026-4N0DT1N5T795YA71/)
  concern majorization of positive weights at fixed sum.
  [The earlier skewness comparison](GammaSigns.md) uses
  centered laws of fixed variance. Its §§9–11 give relative
  asymptotics, sharp first shifts and an eventual crossing count.
  The present proof supplies explicit shape bounds and counts
  the density crossings as well.
* For central gamma translation kernels see the classical
  results and converse in [Khare, Theorem 1.2 and Theorem A](https://arxiv.org/abs/2008.05121v2).
  H. F. Weinberger's [*A Characterization of the Polya Frequency Functions of Order 3*](https://api.crossref.org/works/10.1080/00036818308839439)
  is a prior reference for the general characterization problem.
  We checked the bibliographic record and give the needed
  argument directly. The Bessel expansion is from the
  [NIST DLMF series](https://dlmf.nist.gov/10.2#E2) and
  [product](https://dlmf.nist.gov/10.21#E15).
  [Yu, Theorem 1](https://arxiv.org/abs/1106.5241v1)
  gives the noncentral chi-square log-concavity threshold.
  [Gaunt and Ouimet, Theorems 2.3 and 2.4](https://arxiv.org/abs/2607.09499v1)
  study log-concavity and log-convexity of noncentral gamma
  sums and differences. The minors in §3 use translation of
  one density, with its noncentrality held fixed.

The literature check included selected arXiv, Crossref, AIRR
and GitHub records on gamma convolutions, crossings, bell
shape, finite-order total positivity and Gaussian quadratic
forms. Some OpenAlex and Semantic Scholar searches hit rate
limits. The [Kochar–Xu comparison project](https://github.com/dylanireland/gamma-convolutions-stochastic-orders/tree/20107f37dec0de8a40f2ebe3f6903c32c8313883)
treats right spread and star order, while the
[holonomic gradient project](https://github.com/satoof2/hgm-gaussian-quadratic-forms)
computes joint probabilities. The search is incomplete and
establishes no priority claim.

## Points to check in the proof

1. When all positive coefficients saturate (2), the support
   endpoints may agree. With no normal or negative term,
   the identity $m_i^2/v_i=d_i+\lambda_i^2/v_i$ gives the
   strict difference in density powers unless the laws agree.
   A different equality, $a_i=b$, forces centrality at that
   index. In this case the right tails may share the exponential
   rate. Section 9 separates the polynomial powers before
   using the remaining exponential moment.
2. In (6) a positive second derivative gives a decreasing
   ratio. For a positive scale the translation determinant
   uses increasing $L(x-y_j)$ as $y_j$ increases. On
   reflecting the kernel one reverses both lists. In §6
   reflection also swaps the two increments, reversing the
   derivative and column signs together.
3. The coefficient $2x$ in §5 comes from the endpoint of
   the variable integral. It only enters the constant
   coefficient after removing the exponential. In §6 the
   factor $j$ divides the Wronskian before (10). The last
   certificate has vanishing determinants at $t=0$.
   Approximation handles both exceptional ratios there.
4. Choosing a different pair of gamma components to split
   off in each test is legitimate because §7 first proves
   a result for pairs of the original augmented densities.
   For infinite mixtures the common closed point can be
   an endpoint. Section 7 treats that case even when every
   summand vanishes there. Section 8 uses a separate unused
   kernel to prevent flat intervals after the Gaussian
   regularization is removed.
5. The explicit counterexample at the end of §6 uses positive
   mixing weights chosen freely. The coefficients in (4) have
   additional restrictions. The counterexample therefore
   concerns a proposed strengthening of the smoothing lemma.

## Lean scope

The individual run used Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set MATHLIB_ROOT to the compiled Mathlib checkout. From
the repository root in PowerShell run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaCrossings.lean).Path
~~~

[GammaCrossings.lean](GammaCrossings.lean) has 20 theorems.
The standalone check completed without warnings. The axiom reports
list only propext, Classical.choice and Quot.sound.

| Part | What is checked |
|---|---|
| §§1–2 | Cleared transform identity, nonnegative weights, their sum and the endpoint identity |
| §3 | Curvature polynomial, weak and strict positivity, secant and quotient determinant identities |
| §5 | Positivity of the boundary coefficient and of every higher coefficient for real $j\ge1$ |
| §6 | Sum of squares identity in use, positivity of all four Wronskians for real tilt and $t>0$ |
| §7 | Strict transfer of a weighted inequality, the anchor argument and the finite pair-to-mixture implication with a common negative point |

The probabilistic transforms, Bessel expansion, differentiation,
passage through convolution, existence of the common point,
infinite mixtures, endpoint and crossing arguments are written
proofs. Each Lean Wronskian starts with explicit entries
$H,H',H'',H'''$ from §6. The recurrence check below constructs
the polynomials independently. The repository's general Lake
build is separate from the standalone Lean run.

## Independent finite checks

With Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0 run

~~~text
python GammaCrossingsChecks.py
python -O GammaCrossingsChecks.py
~~~

[The script](GammaCrossingsChecks.py) uses exact arithmetic
and 320-bit Arb balls. It raises on failed comparisons in
both modes. The runs gave identical output.

| Check | Count |
|---|---:|
| Shifted moment constructions, coefficient ranges and quartic certificates | 16, 12, 4 |
| First one-sided coefficients, including the endpoint term | 65 |
| Exceptional polynomial, last determinant, opposed vertex signs | 1, 1, 2 |
| Two-stage counterexample, both polynomial limbs | 2 |
| Strict positive translation minors and linear degeneracies | 291, 9 |
| Negative minors below one, at one, and between one and two | 9, 4, 9 |
| Pointwise checks of the density equation | 54 |
| Gaussian, opposite-scale, small-reference, positive-scale and infinite-series comparisons | 6, 16, 2, 8, 6 |
| Ordered pairs of strict density and tail signs | 224 |
| Ordered signs of the density-ratio derivative | 102 |

For the integer certificates use
$H_{m+1,n}=(t+n+m-1)H_{m,n}-tH_{m,n}'$, from gamma integration
by parts, and compare with the binomial definition. For the
translation determinants evaluate the hypergeometric series
using Arb, removing positive row and column factors. Minors
that should vanish by linearity are required to contain zero
with radius less than $2^{-264}$.

For $Y(d,\lambda)-cY(e,\rho)$ condition on the second term
and the first Poisson count, with integer shapes. At a positive
raw threshold $x$, use Taylor coefficients of
$E\exp((z-1)(x+cY(e,\rho)))$ at zero. The Erlang survival
function takes a partial sum. Densities and their first two
derivatives use consecutive differences. Reflect for negative
thresholds. In the Poisson average the first omitted weight
is below $2^{-210}$ and the subsequent ratios below $1/2$.
The individual coefficients lie in $[0,1]$, so for the first
two derivatives one can charge two and four times the omitted
mass before scaling. The tests of (5) require zero in the
residual with radius below $2^{-172}$.

For positive scales choose their minimum $s$. The sum before
centering is a mixture of $sG_{\sum d_i+K}$. For each scale
$a$ the corresponding factor of the probability generating
function of $K$, with $u=1-s/a$, is

$$
 \left(\frac{1-u}{1-uz}\right)^d
 \exp\left(\lambda\left(\frac{(1-u)z}{1-uz}-1\right)\right).
$$

This follows by substitution into the Laplace transform.
The omitted probability is below $2^{-200}$. Unit-scale gamma
densities of shape at least one are bounded by one by splitting
off an exponential. Use the difference of two adjacent
densities for their derivative at the shapes tested.

For the infinite examples take shapes two and scales $r^i$,
$i\ge0$, with $r=1/2,-1/2,-1/3$. At the first 128 scales use
the simple and double pole coefficients of the finite transform.
For $v=2/(1-r^2)$ the omitted normalized centered sum has
first absolute moment at most $|r|^{128}$. The truncated
survival, density and density derivative in normalized
coordinates have Lipschitz bounds $\sqrt v,v,v^{3/2}/|r|$.
For the last bound put one derivative on each of the first
two Erlang densities and use the supremum and integral norms
of their derivatives. The scale-one derivative has both
norms at most one. These bounds enclose the infinite series
without taking a formal limit in the partial fractions.

The sign comparisons certify ordered sample points. Exclusion
of further zeros is part of the analytic argument.
