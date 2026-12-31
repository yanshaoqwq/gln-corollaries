# Verification of the butterfly and strip bounds

[Theorem 1 and Corollary 2](Butterfly.md) are written proofs under the
Euler product, completion, order and reflection assumptions in §1.
They require no hypothesis on zero locations, conjectural reciprocity
or numerical list of zeros. The constants for the butterfly can depend
on its fixed angle. The counts are of separated complex points or of
zeros with multiplicity as specified in each statement.

## Proof checks

* In (5) the two half-residues at $a_\rho$ and $-a_\rho$ have the
  same sign. At zero they combine into one residue. In (7) the area
  integral is subtracted. The terms from shifting the two constants
  add on the imaginary axis. No symmetry of ordinates about $t$ is
  used.
* The estimate (8) uses the odd part before taking absolute values.
  Bounding the original two simple fractions separately near the
  centre for a distant pole would lose a power of its distance.
* The second hyperbolic cosine in (10) keeps the active set away
  from the boundary by enough to fit between the **straight** wings
  at large horizontal distance. The factor cost in (13) is integrated
  in angle, even for repeated or coincident representatives.
* The change from the constant background to (15) takes place on
  angular intervals avoiding all factor zeros. The derivative of the
  interpolation is bounded independently of the number of intervals.
  Only its first derivative occurs in the estimate for the Cauchy
  transform. The derivative of the other cutoff is supported where
  $0\le g\le1/16$. The upper bounds in (18) and (20) thus use
  different regions.
* At an active zero in a deleted disk the relevant distance is at
  most **twice** its radius because the representative may differ
  from the centre. The estimate for the angular denominator uses
  (10). The negative allowance in (24) also applies at all inactive
  points, and absorbs the full sum in (8) with its multiplicities.
* In the butterfly at $T_b$, $B$ is constant when no disks are
  removed. The wider exclusion in §7 is asserted only in this case.
  The strip cost on the axis is logarithmic in $1/h$ and requires
  $B$ at least a large multiple of $1+\log\log(e/h)$.

## Lean

[Butterfly.lean](Butterfly.lean) was checked with Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to the compiled Mathlib directory. From the
repository root run

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\Butterfly.lean).Path
~~~

The fourteen declarations in namespace `Butterfly` report only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

| Declarations | Scope |
|---|---|
| `boundary`, `straight_wing` | Hyperbolic boundary equation and implication from the angular margin to the straight wing inequality. |
| `factor`, `translation` | Complex contractivity of the half-plane factor and translation of the exponential weight. |
| `transition`, `bulk`, `angle_margin` | Lower bounds in (17) and on the main interval, and the argument margin in (15). |
| `rational_estimate`, `background` | Explicit lower bound for the real part of the rational reciprocal in (15). |
| `odd_kernel`, `far_pair` | Odd part of a pole plus a constant, and pointwise bound when the pole is far away in (8). |
| `gains`, `absorb`, `band` | Comparison of exponents, absorption of the weighted error and the scalar rotation estimate in §7. |

The module is checked separately from the default Lake targets. In
particular it does not formalize Hadamard factorization, Cauchy–Green,
the integral estimates, the construction of the smooth cutoffs or the
complete counting theorem.

## Independent numerical examples

[ButterflyChecks.py](ButterflyChecks.py) was run in both modes below
with CPython 3.12.10, python-flint 0.9.0 and FLINT 3.6.0. It uses
192-bit working precision and explicit exceptions. Reproduction needs
no network access after installation.

~~~sh
python -m pip install python-flint==0.9.0
python ButterflyChecks.py
python -O ButterflyChecks.py
~~~

* There are 168 straight-wing comparisons. For seven values of $p$
  from $1.01$ to $50$, the program checks the hyperbolic boundary,
  bisects the angular root of $g$ and tests both sides of it at large
  horizontal coordinates. Another 339 samples test the lower bounds
  for the two backgrounds, including the edge $|\xi|=2/h$ in the
  rational case.
* The 45 product samples include axes and points close to the angular
  boundary. The program checks vanishing at the representatives and
  their reflections, as well as three products each with 2048 repeated
  distant centres.
* For the Riemann zeta function, 40 comparisons use 29 positive
  ordinates below 100 computed by Acb, their negatives, and the Arb
  count at 100. Power series give the completed logarithmic derivative
  independently. At each test point the difference between (5) and
  its truncation is less than $4h^2 |z|$ times the real part at $3+it$
  after subtracting the known poles there. Indeed for an omitted zero
  $|\gamma-t|>3+2h|z|$, its real part contribution at $3+it$ is at
  least $1/(\gamma-t)^2$, and the paired kernel is bounded by
  `far_pair`. Some centres coincide with zero ordinates.
* A finite rectangular contour tests the sign of the correction
  in (18). For evaluation point $w$ the integrand is
  $(H_+(f(\zeta))-1)/(J(\zeta)(w-\zeta))$. Multiplication of the
  counterclockwise integral by $iJ(w)/(2\pi)$ should recover
  $H_+(f(w))-1$ inside and zero outside. Both vertical ends are
  retained. The nine residuals contain zero with modulus below
  $2^{-65}$. Quadrature also checks the signs and relative sizes of
  three pairs of main and central quadratic integrals with repeated
  representatives on the main segment.
* A separate Cauchy–Green model uses an even polynomial in $z$ plus
  $c|z|^2$ on a disk of radius $R$. The area term divided by $\pi$
  for a pole at $a$ is $c(R^2-|a|^2)$ for an interior point and
  zero outside, by circular integration. For the transfer of constants
  $+1,-1$ on the two half-disks it is $4cR^3/(3\pi)$. Direct boundary
  quadrature gives both residuals containing zero with modulus below
  $2^{-65}$. The model includes a pole of multiplicity nine at zero.

These finite experiments check identities and sample estimates. They
do not compute the smooth correction on the whole plane or certify a
numerical threshold for the asymptotic statements.

## Literature search

For [Hall and Hayman](https://doi.org/10.1515/crll.2000.075) we
checked the [journal issue](https://www.degruyterbrill.com/journal/key/crll/2000/526/html),
[Hayman's review](https://api.zbmath.org/v1/document/1526500)
and [Zhao's account, p. 1](https://arxiv.org/pdf/2511.13898v2#page=1).
The full journal article was unavailable to us. The range for the
butterfly in the comparison comes from the review. We used Zhao v2,
§1.2, Theorems 1–2 and Remark 2 for the general setting and gap
comparison.

Searches included the zbMATH query for butterfly in 11M, citation
lists for Hall and Hayman, and selected records from arXiv, OpenAlex,
Crossref, Semantic Scholar, DataCite, Hexagon and GitHub. Queries
included distinct zeros in small regions, Hall and Hayman, butterfly
regions and gaps between zeros of $L$-functions. The GitHub checks
included selected public repository descriptions and READMEs. Some
services timed out or limited queries. We found no matching weighted
deletion estimate in the material examined. The search is incomplete
and establishes no claim of priority or peer review.
