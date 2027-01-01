# Checking skewness, tail crossings and stability

[The paper](GammaSigns.md) gives analytic proofs. It uses no
arithmetic hypothesis or numerical assumption. The comparison
at the mean holds for every positive shape floor. The global
two-crossing theorem assumes a sufficiently large floor. The
argument here gives no numerical cutoff. The subsequent
[translation-kernel proof](GammaCrossings.md) supplies one
and also counts the density crossings.

## What was known

* [Lluis Eriksson, *Sharp centroid cuts for gamma laws and Gaussian quadratics*, v1](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/),
  25 December 2026, Theorem 2, already gives the full minimum
  and equality cases in (1), including different shapes,
  noncentralities, an independent normal and countably many
  terms. Corollary 11 gives the Gaussian minimum. His Lemmas
  6–9 use compactness, stationarity and decoupling on the
  central slice. His Theorem 10 gives dimension-free quartic
  stability for fixed common shape. His (16) contains the two
  probability terms for noncentrality and residual variance
  in our (13) when $e=0$. His squared distance to the cone
  in the Gaussian case is $1-(\max(u,0))^2$ in the notation
  of §12. Near $u=1$ it is asymptotic to our squared distance
  $2(1-u)$, so the sharp local lower coefficients agree.
* [Zirun Nie, *Sharp total variation bounds at fixed Gaussian affinity and first moments of quadratic polynomials*, v1.0](https://github.com/GhoulRabbit/gaussian-affinity-total-variation/tree/v1.0)
  also uses level-set moment equations for noncentral gamma
  sums. See Lemmas 2.3 and 7.2, Proposition 2.4 and Theorem
  7.1 for the absolute first moment problem. A balanced pair
  can minimize the first absolute moment. The sign problem
  excludes that pair. For Stein characterizations of gamma
  combinations see [Arras, Azmoodeh, Poly and Swan, Theorem 2.2](https://arxiv.org/abs/1709.01161v2).
* [Segura, (15), (16), (28) and (29)](https://arxiv.org/abs/1406.6106v1)
  imply the one-variable monotonicity used in §5. For central
  variables the [Dirichlet comparison](DirichletDepthVerification.md)
  discusses the earlier probability bounds.
  [Veraar, Proposition 3.5](https://arxiv.org/abs/0803.0727v2)
  bounds the probability that a Gaussian Hilbert norm exceeds
  its root mean square. [Choudhary and Kuchibhotla, Theorem 1](https://arxiv.org/abs/2606.25441)
  study concentration on short intervals for Gaussian quadratics
  with linear terms, including infinite series.
* [Azmoodeh, Eichelsbacher and Knichel, Theorem 1.3](https://arxiv.org/abs/1902.02658v1)
  compare a smooth probability metric to a maximum of third
  and fourth cumulant discrepancies on the second Wiener chaos
  for a fixed gamma target. Here the statistic is a single
  discontinuous test at the mean and the comparison uses
  only third moments. [Pang](https://arxiv.org/abs/2609.05914)
  uses a gamma difference matching three moments to bound
  expectations for convex second derivatives.
* [Eriksson, *Sharp one-sided tails of standardized Gaussian quadratic forms*, v1](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/),
  Theorems 1–2 and the general form in §1, determines an upper
  envelope over finite **central** signed sums of a common
  shape at nonnegative standardized thresholds. His
  [*Sharp tails of noncentral Gaussian norms and gamma sums*, v1](https://airr.science/papers/ARR-2026-6W48CJEYM39X7RT0/),
  Theorem 2.1, optimizes outer tails of nonnegative sums with
  fixed expectation. The comparison in §§9–11 uses both
  signs, a fixed variance, arbitrary larger shapes and a
  **fixed** gamma reference throughout the line. It counts
  the crossings with each individual competitor. Its remote
  argument uses exponential tilting, including the change of
  noncentralities. For the central variance transfer compare
  [Hallman, Appendix A.2](https://arxiv.org/abs/2411.15454v1)
  and [the trace paper and sources](TraceThresholdsVerification.md).
* [Yu](https://arxiv.org/abs/1607.02689v1) and
  [Eriksson, *How often can majorized gamma sums cross?*](https://airr.science/papers/ARR-2026-4N0DT1N5T795YA71/)
  treat majorized positive weight vectors with equal sums.
  Equal variances and centering impose different constraints.

The additional results here include (2) uniformly for
$d_0\ge\delta>0$, the two limiting ratios in Theorem 2, the
singular directional losses, the relative expansion (14),
the two crossings with sharp first displacements (18), and
the constrained optima (22)–(25). The slice proof keeps
the Poisson counts and obtains a triangular system of four
covariances. The mathematical arguments are included in the
paper, including for the known baseline.

Searches covered arXiv, Crossref, the AIRR catalog and selected
GitHub repositories and readmes. Topics included noncentral
gamma sums, quadratic Gaussian polynomials, halfspace depth,
centroid cuts, probability at the mean, cumulant stability,
trace estimation, crossings and stochastic orders. The
[Kochar–Xu project](https://github.com/dylanireland/gamma-convolutions-stochastic-orders)
considers the right spread and star orders. The
[two-spectra project](https://github.com/dIHlHIb/two-spectra-cfar)
concerns a false-alarm probability under two separate spectral
constraints. Some OpenAlex and Semantic Scholar queries were
rate limited. This search was incomplete and establishes no
priority claim.

## Analytic checks

1. At a regular cut, the derivative in the Poisson intensity
   includes the change of the centering term. This is the
   $-a_i\mu$ term in §3. The count identity in (7) applies
   to a test of $Y_i$ with the other coordinates fixed. No
   identity there is applied to a test also depending on
   $N_i$. The two scales in (9) act on the same density
   derivative when the two indices are interchanged.
2. At a singular cut, integrating the radial density against
   $1/R$ is permissible for $s>1$. For $s\le1$ the zero-count
   event produces the leading loss, and the rest is $O(t)$.
   The coefficient depends on the positive side of the angular
   distribution when $s<1$ and on its density at zero at $s=1$.
3. In (11) the bounded density used to estimate the signed
   convolution comes from fixed indices already in the
   truncation, outside the selected group. The independent
   omitted tail can have arbitrarily small variance.
4. In §9 varying the interpolating parameter rescales shapes
   and intensities together. Inequality (17) extracts $g$
   **before** estimating the Fourier integral. At derivative
   order five the bound at infinity is $O(g|u|^{-8})$.
   Integrability after division by $|u|$ at zero follows
   from the displayed $|u|^2$ factor.
5. In §11 the two extra exponentials have tilted variance at
   most $2b^2V_0$ because their scales lie between the extreme
   base scales and zero. They need no shape lower bound.
   For strictness, first obtain the weak comparison for the
   whole class by approximation. A strict local increase at
   equality would then exceed that bound. Common left regions
   of probability one contribute no sign changes.
6. In (23) a negative largest eigenvalue forces every squared
   eigenvalue to be at least $s^2$. This is the source of the
   integer part. The lower constant in (24) occurs in dimension
   one at $u=-1$. The upper constant occurs with the two
   scaled eigenvalues $\sqrt3/2,-1/2$. The relative error in
   (14) permits either extremum in (25) even when $D$ varies
   with $m$.

## Lean

[GammaSigns.lean](GammaSigns.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to the compiled Mathlib checkout and run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaSigns.lean).Path
~~~

All 33 theorem declarations compiled without warnings. Their
axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`.

* The slice lemmas check the four-covariance system, group
  rigidity from the variance equation, the radial contradiction,
  the strict reciprocal tangent error and the posterior
  inequality.
* The stability lemmas include the skewness and fourth moment
  identities, the branch comparison after the logarithmic
  substitution, the score estimates in §§9–10, the polynomial
  for (14) and the factorization giving $2\sqrt2-3$.
* `moment_envelope` proves (19) for arbitrary finite sets
  from the two pointwise score inequalities and the signed
  first moment bound. It handles both the case of a weight
  above $p$ and the case of no such weight.
* The distance lemmas check the single-coordinate energy
  comparison, the negative-eigenvalue inequalities and the
  sharp constant calculations. The last two theorems check
  the rational intensity derivative and the tilted curvature
  sign from the three density bounds.

The conditional moment hypotheses, compactness, probability
identities, Taylor and Fourier estimates, tilt and support
arguments, and applications to Gaussian samples are written
proofs. The full probabilistic theorems have no Lean
formalization here.

## Independent finite checks

Run [GammaSignsChecks.py](GammaSignsChecks.py) with Python
3.12.10, python-flint 0.9.0 and FLINT 3.6.0.

~~~text
python GammaSignsChecks.py
python -O GammaSignsChecks.py
~~~

Both modes gave identical output using exact fractions and
320-bit Arb balls. The script raises on failure in either
mode. These checks verify specific instances and comparisons.

| Test | Count |
|---|---:|
| Ordered central and noncentral tails | 12 and 72 |
| Single shifted square against normal tails | 6 |
| Leading probability, skewness and residual coefficients | 12 each |
| Two Poisson mixtures on a beta cut, and reflections | 7 each |
| Raised-shape identities and radial conditional means | 216 and 214 |
| Directional losses on singular cuts | 4 |
| Regular mixed signs and fixed-variance derivatives | 24 each |
| Geometric infinite series with sign and third moment bounds | 4 |
| Relative expansion and shift constraints | 15 each |
| Crossing brackets and remote tails | 30 each |
| Parallel and perpendicular distance coefficients | 8 each |
| Sample comparisons and pairs of large-sample ratios | 16 and 3 |
| Nonnegative and negative largest eigenvalue cases in (22)–(23) | 6,713 and 494 |
| Both constants of (24) | 7,207 |

For Poisson mixtures the first omitted weight is at most
$2^{-222}$, or $2^{-166}$ for two counts, and subsequent ratios
are below $1/2$. Each omitted mass is bounded by twice its
first weight. On the cone the ratio of the two gamma variables
to their sum gives a beta integral. For the equal-shape
directional test take $t=2^{-64}$, $d=1/8,1/4,3/8,1/2$,
$H=2D_1-1$ and $s=2d$. The square $H^2$ is beta of shapes
$1/2,d$. On $H>0$ the radial loss has cutoff $ts/(t+H)$.
The code brackets it on a geometric partition of $[2^{-76},1]$,
bounds the missing interval by its probability and charges
at most $\Pr(-t<H<0)$ for gains. The result lies within
ten percent of the leading term.

For regular cuts take one positive integer-shape term with
noncentrality and three independent negative terms. Conditional
on the latter, the threshold for the first term is a positive
random variable $V$. The Erlang formula uses the coefficients
of $E\exp((z-1)V)$, obtained from its logarithm. Raising the
integer shape by two gives the augmented density. Taking its
second derivative uses three consecutive coefficients.
The independently differenced probability uses intensity
step $2^{-44}$ and fixed variance, with absolute tolerance
$2^{-77}$.

For the infinite sums the scales are $r^j$ starting at $j=0$
for $r=-1/2,-1/3,1/4,1/2$. Exact partial fractions at the
first 132 scales give a sum of signed exponential tails.
Shift the finite threshold by $\pm2^{-77}$ and allow the
Chebyshev bound for the remaining centered series. Each
resulting probability interval has width below $2^{-70}$.

The large-shape checks use $d=64,256,1024$ with a normal, two
opposite Erlangs, a shape perturbation and two intensity
perturbations. The opposite Erlangs are evaluated by
conditioning on the subtracted term and expanding a finite
Erlang tail. The bracket endpoints are
$\pm1+bL\pm6b^2$ with the second sign varied at each root.
The remote tests are at $-6,6$. The relative remainder inside
the parentheses in (14) is below $12b^4$ on these examples.

For repeated samples a Gaussian term in the kernel gives
an Erlang tail integrated against a normal. With perturbation
$\epsilon Z$ at unit gamma scale the tilted truncated moments
have mean parameter $d-\epsilon^2$ and variance parameter
$\epsilon^2$. Integration by parts gives the recurrence in
`repeated`. For (22)–(24) the script enumerates multisets of
one to four scaled eigenvalues in $[-1,1]$ on grids of step
$1/k$, $1\le k\le7$. At each spectrum it suffices to put
all remaining linear energy into one coordinate at a time
because the objective is affine in that allocation. The two
examples attaining (24) also give the independent test of
(25), with relative tolerance $1/d$.
