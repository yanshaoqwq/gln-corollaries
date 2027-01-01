# Verification of the missing sign bounds

Theorems 1 and 2 of [MissingSigns.md](MissingSigns.md) are written
proofs. This record describes external inputs, the parts checked in
Lean, and reproducible finite tests. No numerical output is used to
prove an asymptotic or a sharp constant.

## Analytic inputs and cross-checks

* The disk lower bound enters through
  [PrimeMoments, (6)](PrimeMoments.md#2-the-edge-and-its-positive-maximum).
  The narrower rectangle used here has a constant depending on its
  fixed margin. The margin is sent to zero only after taking limits.
* The arithmetic inputs to the representation and to translated
  test integrals are [PrimeMoments, (9)](PrimeMoments.md#3-a-smoothed-comparison-with-the-prime-measure)
  and [(15)](PrimeMoments.md#4-recovering-the-strip). The sign
  restriction in that paper is first used for the domination
  at (18). Reusing (18) with missing samples would be invalid.
  Here the finite positive mass first gives absolute convergence
  at the pole. For the translated interval estimate one must use
  a smaller ramp than for (15), adjusting the admissible modulus
  constant accordingly.
* The all-primes row with the larger weight is unconditional.
  For the two rows with the double logarithm we use the statements
  concerning $\zeta$ and Dirichlet $L$-functions, respectively,
  in [OpenAI, The Quasi-Riemann Hypothesis, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf#page=4).
  As in the [prime moment verification](PrimeMomentsVerification.md)
  these are upstream inputs. We have not independently verified
  their proofs. The Lebesgue row requires no prime distribution
  estimate.
* In the limit argument, the weak-star compactness is in the
  spatial variable on a fixed compact interval. An upper bound
  on the positive mass alone would not exclude several widely
  separated limits. The extraction following (17) uses the sum
  of the absolute masses and a uniform derivative bound.
  Weak convergence on fixed intervals alone would not yield the
  uniform approximation on the unbounded edge. Formula (12) uses
  the discrepancy at the actual observation point for this step.
* The normalization in (14) is $L^{-1}\int V=(2\pi/L)v(0)$.
  The endpoint slopes of $H$ have magnitude $A^2/2$.
  The factor $1/2$ in the limiting transform comes from taking
  the supremum of the complex edge. Both endpoints are counted.
  In §5 the projection avoids only the other positive components,
  so the argument works also for a central component longer than
  one period. The order of limits in (5) matters.
* The two shifted Gaussian terms have opposite translations
  in frequency. Formula (22) includes both exponential factors.
  The support of the unsmoothed spatial function is strictly
  inside the edge for each fixed construction. Its distance to
  the sector boundary need not be uniform as the target length
  tends to the threshold.

## Formal checks

[MissingSigns.lean](MissingSigns.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the repository root with `MATHLIB_ROOT` set to the compiled
checkout, run

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\MissingSigns.lean).Path
~~~

The file has 14 theorems. It proves the measure inequality for
meeting almost every residue, the sign-length bound for a general
period with a given lattice sum, and a unit-period version directly
from Mathlib's Poisson summation. The latter uses the real part of a
continuous complex function with locally summable translate norms,
vanishing transform at nonzero integers in Mathlib's $2\pi$
convention, null zero set of the real part and nonnegative real
integral. The file also checks the boundary lattice, the algebra
of two independent folded equations, two endpoint estimates
including the signed error absorption, and identities and signs
used in the construction. The reported axioms are only
`propext`, `Classical.choice` and `Quot.sound`.

The analytic hypotheses for the particular limits, Fourier series
uniqueness, compactness and extraction, the asymptotic arguments
and construction as entire functions are proved on paper.
The default Lake target does not check this separate file.

## Finite checks

Run [MissingSignsChecks.py](MissingSignsChecks.py) with
CPython 3.12 and python-flint 0.9.0.

~~~text
python MissingSignsChecks.py
python -O MissingSignsChecks.py
~~~

Both modes gave the following output with CPython 3.12.10,
FLINT 3.6.0 and 192-bit Arb/Acb.

~~~text
cosine transforms 72 endpoint derivatives 3
periodized sums with one-sided tail bounds 54
two-way Gaussian checks including tails 10
slope brackets 24
prime masses, including both reduced classes mod 3 18
~~~

* Direct cosine integration of the overlap formula for the convolution
  is compared to the squared sinc sum, including removable points.
  A separate differentiated integral checks the endpoint slope.
* Three periods and two support sizes are used for (14). For
  $|s|\ge\max(2\sigma,u)$, (20) and
  $\widehat\phi(s)=2\sigma\cos(sD/2)/(\sigma^2-s^2)$ give
  $|\widehat K(s)|\le8\sigma/s^2$. On the omitted lattice tail
  $|t+nL|\ge |n|L/2$. Summing both tails beyond $N=4096$
  bounds the deficit by $64\sigma/(L^2N)$, with known sign.
* For (21) and (22) the checks integrate in the spatial variable
  and independently invert in frequency at $R=1$.
  With $t=s+\epsilon T$ and $d=1/2-\epsilon\Im z$, the exponential
  has real exponent $-Td+\epsilon dt-t^2/T\le -t^2/(2T)$.
  The script encloses each tail beyond $Z=\sqrt{240T}$ with
  the bound $\|K\|_1(T/Z)e^{-Z^2/(2T)}$ before normalization.
  The residual balls for the transform identities contain zero
  and have absolute value below $2^{-70}$.
* The slope checks use both signs of the deficit at four sizes
  and three edge widths. The norm lies between the value at
  $D/2$ and the triangle inequality bound. A sieve through
  $500000$ checks the masses of six sample intervals for all
  primes and the two reduced classes modulo three. These are
  finite examples only.

## Literature and search limits

We searched OpenAlex, Crossref, arXiv and GitHub for combinations
of sign uncertainty, positive sets of bandlimited functions,
Logan's problem, logarithms of primes, sampling, and Fourier
optimization. Some API requests were rate-limited or timed out.
We compared the [statement of Logan's problem A](https://arxiv.org/pdf/1904.11328v1#page=1),
the [de Branges measure problem](https://arxiv.org/pdf/2408.01186v1#page=3),
[Ismailov on positivity sets](https://arxiv.org/abs/2302.05308v4),
[Ismoilov on trigonometric sign radii](https://arxiv.org/abs/2606.02299)
and [Xu on regularity in Fourier sign uncertainty](https://arxiv.org/abs/2612.29909).
The last concerns regularity for simultaneous sign constraints
on a function and its transform. See [§7](MissingSigns.md#7-comparisons)
for the other distinctions.

The GitHub checks included the descriptions in
[Fourier sign problems](https://github.com/SlatPat/fourier-sign-problems-supplement),
[optimization constants](https://github.com/teorth/optimizationproblems)
and [the Cohn–Elkies refactoring](https://github.com/seewoo5/cohn-elkies-refactor).
We did not find the weighted prime threshold, its two-sided slope
and complex edge rigidity together in the material inspected.
These checks do not establish priority.
