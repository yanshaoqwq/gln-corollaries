# Verification of the separated low Dedekind zeros estimate

The proof in [SeparatedDedekind.md](SeparatedDedekind.md) uses the
standard order-one completion of the Dedekind zeta function, the
Hadamard product and nonnegative coefficients of its negative
logarithmic derivative to the right of one. It assumes no Riemann
hypothesis or new reciprocity theorem. The result concerns distinct
complex points with positive imaginary part. Several can have the
same ordinate.

## Checks on the written argument

* Subtracting a copy of the hyperbolic cotangent for every occurrence
  of a zero removes the full residue at a multiple zero. The nearest
  translate is at distance $4a$ vertically. Since $4a\ge3T$, the
  translates stay outside the strip. At the centre the regularized
  function is odd even if the original logarithmic derivative has a pole.
* The Taylor coefficient comparison uses the germ at $b$. Only the
  regularized function must admit the expansion up to $r$. The Cauchy
  estimate uses the interior circle of radius $1/(1+E)$ and the exact
  ratio $1-E$. This avoids any need for pointwise control at the ends
  of the strip.
* The sign in (10) follows from subtracting the replacement from $F$
  before applying $1-128\,d^2/ds^2$. Both second derivatives agree on a
  function of $s-\rho$. Three factors at a root of the weight polynomial
  suffice independently of the zero multiplicity.
* For small $mp$ the comparison (12) includes both reflected points.
  For the other prescribed centres the polynomial cancels the right
  contribution to the error in (16). The left contribution is cancelled
  as well if $x\le a$. For $x>a$ the Cauchy bound there uses positivity
  and normalization of all coefficients of $Q$, independently of its
  degree. The singular expression (16) is never used at $\rho=c$.
* The disk estimate uses the Lipschitz bound on the segment between the
  zero and the disk centre, entirely inside the closed critical strip.
  The averaging rule depends on the prescribed centres. The bounds for
  the other zeros hold for every length used in that rule.

## Lean replay

[SeparatedDedekind.lean](SeparatedDedekind.lean) uses Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to that compiled checkout. Run the following from
the repository root in PowerShell.

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\SeparatedDedekind.lean).Path
~~~

The file prints axiom lists for 18 theorems in the namespace
`SeparatedDedekind`. They contain only `propext`, `Classical.choice`
and `Quot.sound`.

| Lemmas | Scope |
|---|---|
| `cut_identity`, `weighted_cut`, `reflected_main` | The finite geometric identities and the reflected cancellation after clearing denominators. |
| `coefficient_signs`, `factor_root`, `triple_root` | Coefficient signs with the angle bracket given, the root at unit radius, and multiplication of the first three Taylor coefficients. |
| `second_ratio`, `euler_bound`, `third_ratio` | The rational identity for the second derivative, the degree bound for a polynomial and the resulting scalar estimate in (13). |
| `phase_margin`, `one_term`, `both_sides` | The phase error, single-term inequality and two-side sign implication. |
| `total_charge`, `choose_scale`, `degree_budget` | The dyadic estimate, the choice in (15), and the scalar budget in (18). |
| `gamma_coefficient`, `disk_loss`, `final_count` | The coefficient comparison after summation by an integral bound, the disk error and final rearrangement. |

The default `lake build` checks other modules. The analytic continuation,
series differentiation, estimates from complex analysis, global
construction of the weights and full theorems are written arguments.

## Numerical tests

Run [SeparatedDedekindChecks.py](SeparatedDedekindChecks.py) with
CPython 3.12.10 and python-flint 0.9.0. The tested FLINT version is
3.6.0. The script raises explicit exceptions on failure.

~~~sh
python -m pip install python-flint==0.9.0
python SeparatedDedekindChecks.py
python -O SeparatedDedekindChecks.py
~~~

The results in both modes were identical.

* Five rational scale tests returned $0,19,138,454,26$. The Arb and
  Acb tests at 512-bit precision checked the numerical margins for
  $T=1/j$ with $4\le j\le256$.
* In 300 examples the program expanded the corrected hyperbolic
  cotangent directly in $z$ and compared it with the second-order
  expansion of the geometric truncation in $\rho$. Differences
  contained zero with modulus below $2^{-260}$. The test includes
  $\rho=c$, points at the two strip boundaries and heights $0,a,T$
  up to sign.
* It differentiated log gamma series for both shifts, checking 256
  coefficients, and tested 225 paired signs at lengths $M,M+1,3M$
  using binary summation of the finite geometric series.
* At $T=1/4$ the program used 1536-bit arithmetic for two full
  weighted averages with $M=74235$. The two weight polynomials have
  degrees 11511 and 315 and respectively 64 and 10 nonzero
  coefficients. The first uses both reflected factors and the second
  only the right factor. The direct reflected averages had modulus
  below $2^{-120}$ although the right term at length $M$ alone
  exceeded $2^{30}$ in modulus in both examples.

The pole positions are test inputs. The checks do not estimate a
particular field's zero count or replace any analytic step of the proof.

## Literature search

We checked [Odlyzko's question](https://doi.org/10.5802/jtnb.22),
[Trudgian and Zuniga-Alterman v2](https://arxiv.org/abs/2610.16010v2),
[Zhao v2](https://arxiv.org/abs/2511.13898v2) and the earlier
[strip estimate](StripZeros.md) and [uniform gap bound](UniformGaps.md).
The nonnegative-coefficient construction is classical for one pair,
as recorded by [Kepka and Korbelář](https://arxiv.org/abs/1210.6868v1).
The comparison concerns its use in a weighted truncation and the
resulting estimates for arbitrary disk deletions.

The search included selected arXiv records, OpenAlex and Crossref
results, citation lists and GitHub repositories for low or distinct
zeros, the approach to the real axis and bounded root discriminant.
Some DataCite, Semantic Scholar and zbMATH requests timed out or were
rate-limited. No matching general disk estimate was located in the
material inspected. This limited search establishes no priority claim.
