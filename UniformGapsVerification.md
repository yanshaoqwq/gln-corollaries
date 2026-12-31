# Verification of the separated-zero bound

[The paper](UniformGaps.md) proves Theorems 1 and 2 on paper under the
Euler product, order, archimedean and reflection hypotheses of §1. It
uses no zero-location conjecture, numerical zero database or result
from the recent reciprocity projects. The separation in Theorem 1 is
Euclidean. The result allows different zeros at a common ordinate and
places no upper bound on the multiplicity of a particular zero.

## Analytic checks

* Reflection in the critical line is sufficient even for nonreal
  characters. The constant in the real part of the Hadamard expansion
  vanishes on that line. The difference formula for the full complex
  logarithmic derivative cancels its constant separately. An area
  integral controls the two horizontal sides together.
* Each factor of the disk product has modulus at most one on the
  strip. The four factors associated with one centre pair as conjugates
  on either axis. At a zero on the critical line the logarithm has
  only an integrable singularity. The average cost per centre on
  $[T/4,T/3]$ is at most $4(1+\log 144)<24$.
* The scale test includes a centre exactly when $v_j>b/2$. Since
  $\tau<h/2\le b/2$, every deleted disk reaching $|y|>b$ has a factor.
  At points in that disk with $|y|>b$ in the critical strip and the
  rectangle, the factor saves $1/(2S)$ against a bound of $S$.
  Points at $|y|=b$ are already covered by the sign inequality.
* The two constant path integrals have opposite orientations and
  opposite constants. Together they give $W/(2\pi)$ times the
  imaginary-axis integral in (13). Only the kernel is moved onto
  that axis. Poles there do not obstruct this step.
* The estimate holds for every prescribed family of disks, including
  overlapping disks. The greedy construction uses the same parameters
  $d,h,\tau$ throughout, with fewer than $d$ disks allowed. This
  gives the separation in (1).

## Lean

The [Lean file](UniformGaps.lean) uses Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to the compiled checkout, then run from the
repository root in PowerShell.

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\UniformGaps.lean).Path
~~~

All eleven theorems are in the namespace `UniformGaps`.

| Lemmas | Scope |
|---|---|
| `total_charge`, `choose_scale`, `inner_radius` | Sum over dyadic scales, choose a common scale, and bound it below. One may pad a shorter list of distances with zeros. |
| `factor_bound`, `angular_cost`, `total_phase` | Compare squared moduli and bound the scalar estimates for individual and accumulated changes of argument. |
| `rotated_sign`, `bulk_quadratic` | Prove the rotated quadratic sign and the lower bound on the main segment. |
| `disk_cost` | Deduce inclusion of the centre's factor and bound the product of its modulus bound with $S$. |
| `count`, `packing_cost` | Rearrange the final contour inequality and check the numerical exponents giving separation. |

The printed axiom lists contain only `propext`, `Classical.choice` and
`Quot.sound`. The default `lake build` targets are separate. The module
does not formalize the analytic estimates, complex argument integrals,
Jensen's inequality, residues or either complete theorem.

## Independent finite examples

[UniformGapsChecks.py](UniformGapsChecks.py) was run with CPython
3.12.10, python-flint 0.9.0 and FLINT 3.6.0. To reproduce in a clean
environment run

~~~sh
python -m pip install python-flint==0.9.0
python UniformGapsChecks.py
python -O UniformGapsChecks.py
~~~

The checks use explicit exceptions. They remain active under optimization.
After installation no network access is needed.

* Five exact rational examples give first admissible dyadic indices
  $0,8,97,272,14$. These include equal distances, zero distances,
  and distances at successive powers of two.
* The [Arb and Acb](https://flintlib.org/doc/acb.html) examples use
  192-bit working precision. For $T=1/j$, $4\le j\le256$, and
  $d=0,1,2,10,100,1000$, the 1518 pairs check the disk radius, central
  subtraction, horizontal margin, exponential bounds and separation
  exponents. The right edge uses $\vartheta=0,1/3,1$.
* Six disk boundary tests at $T=1/4$, $d=1$ use 33792-bit arithmetic
  for the coordinates to retain a displacement of size $\tau$.
  The tests require a nonzero kernel value of modulus less than $1/2$.
  Another 288 samples check the central sign, with additional tests
  of the strip bound and vanishing at selected centres.
* The 180 pairs of completed logarithmic derivatives cover the Riemann
  zeta function and five primitive nonreal Dirichlet characters.
  Power series of the underlying functions give the logarithmic
  derivatives on both sides independently. Reflection residuals
  contain zero with modulus below $2^{-90}$.
* A finite meromorphic model has multiple zeros, reflection in the
  critical line, an imaginary additive constant and no conjugation
  symmetry about the real axis. Direct complex ball quadrature checks
  the residue sum and the transfer of the two constants separately.
  Both residuals contain zero with modulus below $2^{-60}$. This
  experiment uses moderate contour and kernel parameters to check
  the identities. It does not simulate the large thresholds in (1).

These are finite tests of the formulas. No sample is needed as a
premise of the written proof.

## Literature comparison

The comparison in §6 uses [Zhao v2, §1 and Theorems 1–2](https://arxiv.org/pdf/2511.13898v2#page=3)
and [Wang v2, Theorem 1.2](https://arxiv.org/abs/2609.07918v2).
For [Hall and Hayman](https://doi.org/10.1515/crll.2000.075) the
distinct-zero formula was checked against the statement of Theorem 1
reproduced in [W. K. Hayman's review, Zbl 0967.11035](https://api.zbmath.org/v1/document/1526500).
We did not obtain the full journal text and make no comparison with
every region treated there.

The search also covered selected arXiv records, citation lists,
OpenAlex, Crossref, zbMATH, DataCite, Hexagon and GitHub results for
gaps, distinct or separated zeros, short intervals and low zeros.
Some queries timed out or were rate-limited. We found no matching
uniform disk-deletion estimate among the materials inspected. The
search is incomplete and establishes no priority claim.
