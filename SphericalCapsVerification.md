# Checking local minima of positive area on a sphere

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/SphericalCapsVerification.md)

[The paper](SphericalCaps.md) gives written proofs of Theorems 1–3.
They use no arithmetic conjecture. We use probability area, hence
all numerical gains below are fractions of the entire sphere.

## Scope of the comparison

We checked the formulations in
[Ismoilov, v1, pp. 7–8](https://arxiv.org/pdf/2606.02299v1#page=7)
and the earlier papers in [§7](SphericalCaps.md#7-comparison-with-earlier-results).
The 2006 Ural paper and the 2010, 2012 and 2014 Russian texts
are especially relevant. The first already treats the full
minimum up to constants. The others concern the weighted interval
problem. For example, Theorem A of the 2012 paper records the
asymmetric quadratic optimizer, whose two roots have product
$-1/(d+1)$ in our notation.

Searches included arXiv, Math-Net.Ru citation lists, the Ural
Federal University archive, Crossref, Semantic Scholar and GitHub
repository searches for combinations of Yudin, Taikov, spherical
caps, harmonic polynomials, nonnegativity and zero mean. The
searches were selective. OpenAlex access was rate limited.
We did not identify the same full-space local classification
or the flux identity (9) in the sources inspected. This is no
claim of priority.

## Written proof checks

* In §3 the tilted factor may come from a multiple root.
  After dividing out one copy the quotient has fixed sign
  almost everywhere in the thin band. The added polynomial
  is odd in one transverse coordinate. Renormalizing does
  not affect its signs.
* In §4 the choice of $s$ fixes the averaged trace at $b_s$.
  Thus only one regular trace average needs to be recovered
  from quadrature. The other nodes move with the comparison
  profile. Positivity in a strip at a double node is tested
  twice, first on a scale larger than the perturbation and then
  on the perturbation scale itself.
* The polar contribution for $S^2$ includes the displacement
  of the center of a disk. Its coefficient in (18) uses a
  one-sided bound, including for perturbations whose disk is
  empty. In particular replacing the pole by an ordinary
  latitude would change the kernel in (21).
* For the higher angular modes the interpolation nodes used
  at the two ends differ. Omitting the opposite end both
  decreases the absolute cross coefficients and adds a
  positive diagonal. The polar linear mode is included in
  the rotation kernel.
* In §6 the analytically optimized gain uses the moving
  polynomial $Q_s$, and refers to family (1). The classification
  has a zonal hypothesis on the candidate. No symmetry hypothesis
  is imposed on the perturbations.

## Lean

[SphericalCaps.lean](SphericalCaps.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
With the compiled checkout in `MATHLIB_ROOT`, run from the repository root

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\SphericalCaps.lean).Path
~~~

The file reports the axiom dependencies of 22 theorems. The
algebra behind the speed and flux signs in §2 is formalized.
Given continuity, endpoint data and the indicated derivative signs,
`selection` proves existence and uniqueness of the interior
crossing and strict minimality on the closed parameter interval.
Other results check the mean determinant, the strip inequality,
the polar disk calculation, the regular boundary expansion and
the finite sums and kernel conditions in §5. `left_curvature`
checks the endpoint simplification in §6. `trial_gain` uses the
mean value theorem to turn a uniform error in the linearized
derivative into an absolute error in the gain.

The Jacobi inputs, integration and harmonic decomposition,
compactness, passage from the positive strips to limiting
inequalities, and asymptotic estimates remain written proofs.

## Independent finite checks

Run [SphericalCapsChecks.py](SphericalCapsChecks.py) with
CPython 3.12.10, python-flint 0.9.0 and FLINT 3.6.0.

~~~text
python SphericalCapsChecks.py
python -O SphericalCapsChecks.py
~~~

Arb precision is 288 bits. The finite tests use explicit failures
that remain active under optimization. Printed decimal values are
rounded for display.

* For $d=2,3,4,5,7,10,16$ and $1\le n\le8$ the script solves
  rational moment systems for 63 normalized polynomials. Roots
  are certified by disjoint sign brackets and a degree count.
  There are 45,968 brackets including the repeated bisection
  steps. For $d>2$ the script differentiates the actual node
  polynomial implicitly and brackets a balance point in an
  interval shorter than $2^{-170}$. It uses interlacing to
  enclose the nodes throughout that interval. It checks strict
  area improvement in all 48 cases by regularized incomplete
  beta integrals. Uniqueness uses §2.
* Across 112 profiles the script checks 1,064 quadrature moments.
  It computes the energy from derivatives of the original
  polynomials at simple and double roots, before interpolation
  or completion of squares. It tests a complement to scaling
  in angular degree zero, a complement to rotations in degree
  one, and every coefficient in each higher degree. Interval
  elimination gives 2,268 strictly positive pivots in 651 matrices.
  Residual checks for identities, including 112 rotation tests and
  448 mixed terms, require an enclosure containing zero inside
  $(-2^{-40},2^{-40})$. These enclosures check consistency.
  The identities themselves use the proof.
* For (25) a separate computation uses Jacobi function values.
  With $d=3,4,7,10$ and $n=16,32,64,128,256$ it checks the
  **explicit** parameters $u=1$ and $u=1+\kappa q/\alpha$.
  The right outer branch is identified by positivity of all
  $U_j$ through $j=n$, which suffices by consecutive interlacing.
  Each right boundary is bracketed to width below $2^{-105}$
  before interval rounding. In all 20 tests, both
  $(\mathcal G(1)-\alpha/(\alpha+1))/q$ and the further gain
  in $\mathcal G$ divided by $q^2$ have positive enclosures
  of radius below $2^{-30}$. The script prints their ratios
  to $\kappa/2$ and $\kappa^2/(2\alpha)$ respectively.
  These finite tests do not establish a limit.

## Reproduction results

The separate Lean invocation passed with no warnings. Each of the
22 axiom reports listed only `propext`, `Classical.choice` and
`Quot.sound`. The repository default `lake build` also passed
(67 jobs). It does not include this separate module. The two
Python runs produced identical output. As a check on normalization,
at $d=3$, $k=8$ the area saved at the balanced pair is about
$2.68571653\cdot10^{-6}$ of the sphere. At $d=3$, $n=256$
the two ratios for the explicit parameters were about $1.01177$
and $1.02354$.
