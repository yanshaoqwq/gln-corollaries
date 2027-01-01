# Verification of the pole curve

The four results in [PoleCurve.md](PoleCurve.md) have written
proofs. Lean checks selected steps. The finite computations
are independent tests of identities and constants.

## Analytic dependencies

* Theorem 3 is an inequality for bandlimited functions on the
  line. It and Corollary 4 need no prime estimates. The case of
  a single interval at the critical length, and the strict bound
  at small frequencies in §4, use the elementary lattice argument
  in [MissingSigns, Lemma 3](MissingSigns.md#3-the-sign-of-a-bandlimited-limit).
* Theorems 1 and 2 use the edge representation, spatial
  confinement, local convergence of sampling measures and
  compactness argument from [MissingSigns, §§2–4](MissingSigns.md#2-three-facts-about-the-edge).
  Formula (18) uses the uniform arithmetic discrepancy from
  [PrimeMoments, Lemma 5](PrimeMoments.md#3-a-smoothed-comparison-with-the-prime-measure)
  at the actual evaluation point. Weak convergence on bounded
  intervals would be insufficient for this step.
* With all primes and the larger tail weight the proof is
  unconditional. The lighter prime weights use a fixed
  zero-free half-plane, for the zeta function or uniformly
  for Dirichlet functions as indicated in the table.
  [OpenAI, The Quasi-Riemann Hypothesis, Theorem 1.1, p. 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf#page=4)
  supplies the corresponding statements with real part greater
  than $7/8$, allowing principal poles at one. We take these as
  upstream inputs and have not independently checked that proof.
* The upper examples use the test in
  [SectorTests, Proposition 2](SectorTests.md#1-growth-on-a-disk-and-at-the-pole)
  and the smoothing and exterior estimates in
  [MissingSigns, §6](MissingSigns.md#6-placing-the-interval-and-attaining-the-slope).
  Its [finite tests](MissingSignsChecks.py) compare the two
  Gaussian representations for the earlier family. Here we
  use a different spatial kernel (3) and check its Fourier
  transform separately.

## Points checked in the proof

1. In (6) the reciprocals have residues of the opposite sign.
   A zero at a left endpoint removes the pole of $1/D$.
   At the right endpoint the zero of $1/D$ raises the
   multiplicity in $Q$ by one. The uniform quotient bound
   gives convergence of (7) in the norm needed for both
   integration and a supremum in frequency.
2. In (11) a nonzero mode of the periodization can land exactly
   at frequency one. Continuity and the support condition force
   the transform to vanish there. Both inequalities
   $nx\le1\le(n+1)x$ are used, one for the quadrature and the
   other for matching the weight. In Corollary 4 only the first
   is required.
3. In §4 the argument in (10) comes from a logarithm on the disk.
   For the middle range $J>0$ and continuity alone would allow
   a higher turn of the phase. The mean over $\beta$ fixes the
   turn. For the small frequencies the estimate of the argument
   uses the disk of radius $e$ about one in (14), which avoids
   zero. The exact rational inequality (16) also has a separate
   Lean certificate.
4. In (21) the contribution of the residual to the modulus is
   bounded by its negative signed integral plus twice its
   positive integral. Several translated limits could contribute
   with unrelated phases. The individual bounds can be summed
   before taking the supremum. For the equality argument the
   first limit has a positive set of fixed positive length.
   If it uses less than the entire length, strict decrease gives
   a common improved bound even for all subsequent limits.
5. The claimed uniformity in (2) is for the absolute error on
   the closed interval. The result at the right endpoint uses
   the cancellation threshold. Theorem 2 concerns fixed interior
   budgets on the decreasing part of the curve.

## Lean

[PoleCurve.lean](PoleCurve.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
With the compiled checkout in `MATHLIB_ROOT`, run from the repository root

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\PoleCurve.lean).Path
~~~

The 15 theorems cover passage of a norm inequality through a
summable decomposition, the sign of a single rational factor,
the central ratio, the coefficient recurrence, the quadratic
expansion and several sine and positivity estimates in (13),
the polynomial minorant and (16), and the elimination and equality
calculations for (21). All 15 report only `propext`, `Classical.choice`
and `Quot.sound`.

The construction of the infinite decomposition, existence and
Fourier properties of the quadrature, the remaining analytic
bounds on the phase, the entire-function uniqueness proof,
the prime estimates and the limiting arguments are on paper.
The default Lake target does not load this file.

## Finite checks

Run [PoleCurveChecks.py](PoleCurveChecks.py) with python-flint
0.9.0. With CPython 3.12.10, FLINT 3.6.0 and 192-bit Arb/Acb,
both commands

~~~text
python PoleCurveChecks.py
python -O PoleCurveChecks.py
~~~

give

~~~text
exact rational decompositions 42
normalized cosine moments 22
positive phase sines 5515 tangencies 10
extremal transforms 45
~~~

* Exact rational tests include 17 intervals and gaps as small as
  $10^{-12}$. They check the two residue sums, signs, the product
  identity and the average of the individual factors.
* The polynomial is computed backwards from the recurrence.
  Direct complex ball integration of its reciprocal squared
  modulus on the circle checks the normalized moments through
  order $n$ for $n=1,2,3,5$ with $c=1/2,3/10$.
* The imaginary part in (12) is tested over six degrees,
  including frequencies shared by adjacent ranges and phases
  away from zero. Both polynomial choices at $x=1/2$ are
  checked at the predicted equality.
* The two analytic pieces of $K_u$ on the positive axis are
  integrated against the cosine and compared with (3), using
  a product of two sinc functions to remove the singularities.
  The values of $u$ include both endpoints and a point within
  $\pi/2^{16}$ of the critical value. All zero residual checks
  require enclosure of zero and absolute value below $2^{-76}$.

## Literature check

The [comparisons in §8](PoleCurve.md#8-a-weighted-consequence-and-comparisons)
identify the related sign radius and positivity set results.
Searches in OpenAlex, Crossref, arXiv and GitHub used combinations
of sign uncertainty, de Branges spaces, Logan, bandlimited
functions, positivity sets, measures and trigonometric polynomials.
Some requests timed out or hit rate limits. Two thesis downloads
returned web pages and were excluded.

Recent checks included [Fourier inequalities and sign uncertainty II](https://arxiv.org/abs/2611.08224),
[discrete sign uncertainty](https://arxiv.org/abs/2612.12000)
and [positive quasimodular forms](https://arxiv.org/abs/2608.15415).
These concern Fourier eigenfunctions, discrete constants or
higher-dimensional sign radii. GitHub comparisons included
[the discrete formalization](https://github.com/seewoo5/discrete-sign-uncertainty),
[polynomial approximation rates](https://github.com/wzm924/polynomial-approximation-fourier-sign-uncertainty)
and [optimization constants](https://github.com/teorth/optimizationproblems).
We did not locate the curve (5) with arbitrary positivity sets
or (2) for prime samples in this material. These checks do not
establish priority.
