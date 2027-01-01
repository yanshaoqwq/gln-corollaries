# Verification of the noncentral gamma moment bounds

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/NoncentralCompressionVerification.md)

[The paper](NoncentralCompression.md) has written proofs. It uses
no arithmetic conjectures. The maximum guaranteed order with $N$
terms is $2N+1$ for centered inputs. The mean is fixed, so these
are $2N$ potentially nontrivial matched entries. A normal counts
once. The optional weighted bound in Theorem 2 uses a second
extremum for even $n$ and does not promise the individual caps.

## What the argument needs

* Formula (1) uses a Poisson mean of $b/x^2$ for $x\ne0$. For
  one normal coordinate the corresponding noncentral chi-square
  parameter is twice this mean. The limit at $x=0$ has variance
  $2b$. Independence and centering are used in (6).
* For finite input the variance bounds the free parameters.
  A minimum exists with the individual shapes fixed. At a central
  scale the inward displacement and positive mass both start
  at order $t$. The first variations cancel for every choice of
  speed. Dividing by $t^2$ therefore gives a polynomial in time
  and the parameters. The Jacobian used for the implicit function
  theorem is the parameter Jacobian of this **divided** map.
  The value column at zero suffices even with no slope column there.
* For infinitely many slots the shape floor forces the original
  scales to tend to zero. The segment constraint controls every
  fitted tail uniformly for $p_j$ with $j>0$. Lost variance can
  be assigned to a zero scale. If the limiting nonzero locations
  exhaust the term budget, the active indices eventually lie in
  a fixed finite set and no variance can be lost. Lattice
  preservation follows by using original slots and adding their
  shapes at collisions.
* The lower bound in (9) uses a polynomial vanishing to second
  order on the fitted locations. It allows arbitrary positive
  fitted shapes. The dimension argument for the weighted bound
  uses countability of the allowed shapes.
* The first total variation assertion invokes
  [GammaStability, Theorem 1](GammaStability.md) with zero error.
  The explicit base in (5) uses a separate capped construction
  and the Fourier proof in §5. The uniform exponential lower
  bound uses [GammaCompression, §6](GammaCompression.md) with
  budget $2N$. These probability arguments are written proofs.

## Lean scope

Use Lean 4.34.1 with [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set the environment variable MATHLIB_ROOT to that checkout with
its compiled dependencies. From the repository root run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\NoncentralCompression.lean).Path
~~~

[NoncentralCompression.lean](NoncentralCompression.lean) passed
without warnings. Its 28 theorem reports list only propext,
Classical.choice and Quot.sound. The default Lake build is separate.

| Declarations | Scope |
|---|---|
| delta_ne through hermite_top | Nodal division, double-root kernel and Hermite top coefficient via the ordinary interpolant |
| signed_direction, inward_slope, kernel_without_zero_slope | Signed coefficient identity for $Xf$, inward sign and the kernel with just a value condition at zero |
| central_first through interior_direction, central_speed, central_jacobian, interior_jacobian | Algebra of the two variations, feasibility of a signed speed and the two local kernel tests |
| moving_first, central_path, interior_path | First and second derivatives at time zero for arbitrary polynomial $f$ given a primitive with derivative $dXf$ |
| square_vanish through obstruction | Formula (9) on monomials and the strict square-test inequality on arbitrary finite sets of unequal sizes with positive input weights |
| frequency, stationary, gaussian_base | Frequency identities, stationary equation and the cubic specialization |

The formalization leaves the probability model, compactness,
implicit function theorem application, infinite limit, dimension
argument and analytic estimates to the written proof.

## Independent finite checks

Run the [standard library script](NoncentralCompressionChecks.py)
with Python 3.12.10.

~~~text
python NoncentralCompressionChecks.py
python -O NoncentralCompressionChecks.py
~~~

Both modes raised no exceptions and produced identical output.
Checks use explicit exceptions and exact rational arithmetic.

| Check | Count |
|---|---:|
| Centering and cumulants recovered from conditional moments | 36 and 396 |
| Signed pair versus one-term fit, including fourth-order failure | 20 |
| Full Hermite systems and slope coefficients | 24 and 108 |
| First-order cancellation and feasibility signs | 210 each |
| Divided changes and Jacobian ranks | 882 each |
| Obstruction polynomial against noncentral and central fits | 144 |
| Frequency conversion, split equation and cubic bracket | 79, 316 and 1 |
| Chebyshev powers and generating series | 984 and 41 |

The script conditions on the Poisson variable, expands a rising
factorial in its powers and uses the Poisson moment recurrence.
It centers the resulting raw moments and inverts the triangular
moment-cumulant recursion through order twelve. At zero it uses
normal moments. This route avoids assuming (6) in the test data.

For two through seven nodes the script solves the full Hermite
system by elimination, then substitutes the actual parameter
paths into (6) modulo $t^3$. Centered differences give the exact
parameter derivatives because the quadratic coefficient has
degree at most two in each speed. The tests cover positive,
negative and mixed sets, with or without a zero location.
They check the starting system for the implicit function theorem.
They do not trace a finite-time solution curve. The Fourier checks
test identities and the bracket $0.5436890126<\rho_{1/2}<0.5436890127$,
without computing a uniform total variation constant.

## Literature comparison and search limits

* [Ahmed et al., §3.5.1](https://arxiv.org/abs/2605.09577v1)
  review the [Liu–Tang–Zhang approximation](https://api.crossref.org/works/10.1016/j.csda.2008.11.025)
  using a standardized noncentral chi-square and the higher-order
  [Lindsay–Pilla–Basak method](https://api.crossref.org/works/10.1023/A:1004105603806)
  using a **mixture** of gamma laws. Our output is an independent
  sum. We checked that review and the Crossref records.
* [Clark](https://arxiv.org/abs/2610.19233v2) gives an $N$-factor
  rule matching $2N$ cumulants of a Bessel exit time.
  [Bailly et al.](https://arxiv.org/abs/2609.17880v2) give
  Gamma-Stein bounds for Satterthwaite's one-gamma approximation
  to positive sums. [Koide's posted source](https://api.figshare.com/v2/articles/35216110)
  (DOI 10.6084/m9.figshare.35216110.v1) treats absolute moments
  and concentration or density, including noncentral quadratic
  forms. We compared the deposited TeX with the Figshare record.
* The [spectral compression proof at cedf330](https://github.com/satoof2/gaussian-quadratic-compression/blob/cedf3300821be2b1d54d004644dad2ae651b6283/docs/proof.md)
  applies Gaussian quadrature to the eigenvalue counting measure
  with unrestricted positive real weights. It gives a common rule
  for projections and rectangles of a joint law. Here the fitted
  scales may acquire noncentral parameters, the shape list stays
  fixed before aggregation and the target is one centered law.
* [Riener's degree principle](https://arxiv.org/abs/1409.0699v2)
  and the [central compression paper](GammaCompression.md)
  provide context for minimizing another moment on a compact
  fiber. The central construction has no mass variable supplying
  the second-order variation (8). Ordinary quadrature already
  explains the order for central inputs with free fitted shapes.

The searches covered arXiv, OpenAlex, Crossref and GitHub
repositories, including terms for noncentral chi-square
approximation, moment matching, quadratic forms and gamma
quadrature. A Semantic Scholar request returned HTTP 429.
The Figshare web landing page returned HTTP 202 with an empty
body on recheck. The linked API record and DataCite metadata
were accessible, and the local TeX matched the repository's
file checksum. All linked external targets above returned
HTTP 200 with matching identifiers or titles on 2027-01-01.
These checks did not identify the same fixed-shape theorem
in the selected material. They do not establish priority.
