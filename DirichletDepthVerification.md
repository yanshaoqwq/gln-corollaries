# Checking the Dirichlet halfspace results

[The paper](DirichletDepth.md) gives written proofs. It uses no
arithmetic or computational hypothesis. The results below separate
the literature comparison, the formal implications and the
independent finite checks.

## Comparisons

* [Lluis Eriksson, *Sharp centroid cuts for gamma laws and Gaussian quadratics*, v1](https://airr.science/papers/ARR-2026-1598PK68ZV86TVZ5/)
  appeared on 25 December 2026. Theorem 1 gives the depth, the
  equality cases and a stronger bound in terms of the total
  shape of the top level. Corollary 4 gives the critical cuts,
  Hessian signatures and exclusion of further local extrema.
  Together these cover the classification in our Theorem 1.
  Theorem 2 there also covers our affine gamma comparison (11)
  and allows noncentralities, a Gaussian component and countably
  many variables. Our first version missed this source.
  Eriksson follows a fractional linear path of normals and
  integrates a square on the simplex. Here (5) uses a radial
  cutoff to obtain mixed moments. The prescribed-sign problem
  in (2) fixes the available indices on each side. Moving the
  point in §5 gives the local depth and median results.
* [Paindaveine and Van Bever, v2](https://arxiv.org/abs/1705.04974v2)
  prove the symmetric depth formula for normalized iid positive
  variables with concave distribution function. For the gamma
  family this covers common shape at most one. Their proof of
  Theorem 1 also gives the center for the other common shapes.
  Page 10 discusses the failure of the stochastic ordering and
  asks about extending Theorem 2 above one. The slice argument
  in [§§2–4](DirichletDepth.md#2-conditioning-on-a-cut) works
  for arbitrary positive shapes, including unequal ones.
  [Section 5](DirichletDepth.md#5-moving-the-point) gives a
  local answer to the separate question about other locations.
  It leaves open a general formula at arbitrary locations.
* [Arab, Oliveira and Wiklund, v4, Corollary 7](https://arxiv.org/pdf/2005.08204v4#page=8)
  already give the beta monotonicity. The proof in the paper
  also controls the intermediate cuts on a three-coordinate path.
* [Andreev and Yudin, Theorem 2](https://www.mathnet.ru/eng/tm419)
  give the real spherical minimum in ambient dimension three.
  The general real value is already in the simplex result with
  shape $1/2$ and the
  [Tyler shape depth paper, v4, Theorem 3.5](https://arxiv.org/abs/1706.00666v4).
  The inertia refinements allow both signs and a kernel. The
  equality cases concern the optimizing halfspaces. Uniqueness
  of a deepest shape matrix is a different assertion.
* [Roosta-Khorasani, Székely and Ascher, v2, Theorem 2](https://arxiv.org/pdf/1404.0122v2#page=6)
  give the needed supremum of the cdf below the mean for
  nonnegative weights and identical gamma laws. Continuity gives
  that case of (11). The real central Gaussian case corresponds
  to shape $1/2$ with an adjustment of scale.

The search included arXiv, Crossref, Semantic Scholar, Math-Net.Ru,
zbMATH and GitHub repository descriptions and readmes. Terms
included halfspace depth, Tyler shape depth, simplex, Dirichlet
distribution, positive values of harmonic polynomials and
exceedance of the mean. A citation search for the simplex
paper led, among other results, to work on ordered simplex caps
and on betting. The
[betting repository](https://github.com/mathdiscoveries/horizon-law-for-undefeated-horse-race-bets)
cites the simplex result in a different setting.
OpenAlex rate limited searches. Some Semantic Scholar requests
also reached rate limits. A subsequent search of the AIRR
catalog located the classification cited above. Coverage
remains incomplete.

## Proof checks

* The threshold for the beta integral stays strictly between
  zero and one for a fixed active sign pattern, locally uniformly
  in the coefficients. No smoothness is needed at a zero
  coefficient. Removing inactive coordinates preserves the
  centering relation.
* In (5), taking a delta in $a\cdot Y$ introduces a radial
  factor $1/R$. The cutoff in $R$ ensures that even for
  $s\le1$ the proof never integrates $1/R$ down to zero.
  The derivative of the cutoff contributes to the factor $s$.
* One can apply (4) and (5) to the grouped variables directly.
  Each total has the sum of the shapes in its group. Variations
  constant in each group are allowed, and the grouped law is
  again Dirichlet. The closed slice is the closure of its relative
  interior, since the mean has all coordinates positive.
* In (6) the coefficient scale has been fixed. The path in §4
  at $t=0$ differs from that normalization by a positive factor.
  Rescaling the entire path by its reciprocal preserves the
  second derivative of the mass.
* In (7) the choice of $b$ changes the quadratic term. The
  constraint removes the common shift, and (9) is the solution
  of the resulting weighted least-squares problem. The local
  assertion about all minimizers uses compactness in the space
  of directions. For the analytic median, this argument is
  applied at the symmetric law where every vertex minimizes.

## Lean

[DirichletDepth.lean](DirichletDepth.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
With the compiled checkout in `MATHLIB_ROOT`, run from the
repository root

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\DirichletDepth.lean).Path
~~~

There are 22 checked theorems. Each `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`. The run had no warnings.

* The first seven theorems include `two_groups`, which derives
  the exclusion of a third group from the first variation,
  slice identity, simplex moment constraints and the stated
  full-support implication.
* The next nine check the beta score, Hessian algebra and signs,
  the path parameters, strict increase from the derivative
  hypotheses, and comparisons of vertex and face values.
* The final six check the coefficient in (8), the constrained
  square completion with unique optimizer and the injectivity
  of the linearized median equations.

The probability laws, conditional moments, integration by parts,
existence of derivatives, analytic implicit function arguments
and the transfer to quadratic forms are written proofs.

## Independent finite calculations

Run [DirichletDepthChecks.py](DirichletDepthChecks.py) with
Python 3.12.10 and python-flint 0.9.0 (FLINT 3.6.0).

~~~text
python DirichletDepthChecks.py
python -O DirichletDepthChecks.py
~~~

For **integer shapes** the tests use rational arithmetic.
To explain the method let $s=\sum\alpha_i$ and
$M(t)=\prod_i(1-a_i t)^{-\alpha_i}$, the moment generating
function of $\sum_i a_iY_i$ near zero. Its partial fractions
are signed multiples of transforms of positive or negative
scaled Erlang laws. Hence the probability of a positive value
is the sum of all coefficients at positive scales. Equivalently
take the sum of residues at the positive knots of

$$
 z^{-1}M(1/z)=z^{s-1}\prod_i(z-a_i)^{-\alpha_i}.
$$

Indeed $z^{k-1}/(z-a)^k$ has residue one. This works for repeated
knots. To get the density of $a\cdot D$ at zero when all knots
are nonzero, shift every knot by the negative threshold and
change the residue variable back. Differentiating the tail
with its sign reversed replaces $z^{s-1}$ by $(s-1)z^{s-2}$.
Inserting $D_i$ into a density integral raises shape $i$ by
one with factor $\alpha_i/s$. Applying this twice yields the
mixed moments independently of (5).

For **one isolated vertex** the script integrates directly in
simplex coordinates. Let $p$ be the shape there, $w_j$ the
other shapes, $q=\sum_j w_j$, and $t_j\in(0,1)$ the intercepts
along its edges. Rescale the other coordinates by $t_j$.
Write $h_k$ for the coefficient of $z^k$ in
$\prod_j(1-t_j z)^{-w_j}$. Expanding the distinguished
density factor and using Dirichlet integrals gives the mass

$$
 \frac{\Gamma(p+q)}{\Gamma(p)\Gamma(q+1)}
 \left(\prod_j t_j^{w_j}\right)
 \sum_{k\ge0}\frac{(1-p)_k}{(q+1)_k} h_k ,
$$

with rising factorials. The coefficients are computed by
logarithmic differentiation. With $T=\max t_j$ and first
omitted index $k>p$, a bound on the absolute tail of the sum is

$$
 \frac{|(1-p)_k|T^k}{k!(1-T)}.
$$

This follows before integration from the pointwise binomial
series on $[0,T]$ and the ratio bound $T$. The script uses
320-bit Arb arithmetic and adds the tail bound to the enclosure
when it falls below $2^{-175}$. It compares the results to beta
integrals at the undeformed cuts and also to exact residues
where applicable.

Both Python runs gave identical output, including the following
counts. Some cuts occur under more than one test.

| Test | Count |
|---|---:|
| Rational comparisons of bounds and equality conditions | 1,796 |
| Rational slice densities and stationarity tests | 868 |
| Exact mixed moment identities (5) | 7,164 |
| Symmetric differences for the Hessian (6) | 36 |
| Beta grid points, including reflection checks | 169 |
| Direct simplex integrations | 171 |
| Comparisons of (7)–(9) at three tilt scales | 81 |
| Strict improvements at nonzero optimal first-order tilts | 24 |
| Comparisons of simplex integration and exact residues | 36 |

For (6) the step is $2^{-32}$ and the absolute tolerance is
$2^{-48}$. For (7)–(9) the step is $2^{-34}$, with tolerances
$2^{-47}$ for first differences and $2^{-43}$ for quadratic
coefficients. These differences check finite instances.
The Taylor remainders as the step tends to zero and the
general extremal results follow from the paper.
