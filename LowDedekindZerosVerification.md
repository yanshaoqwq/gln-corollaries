# Verification of the shrinking-interval estimates

The [paper](LowDedekindZeros.md) is a conditional written argument. The
analytic estimates, application to entire families of fields, and Artin
hypotheses are outside the Lean file. No claim of priority or independent
peer review is made.

## Reproduce the checks

Use Lean 4.34.1 and a built checkout of
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
with its dependencies, and Node.js 22.14.0. The optional Lean file is
separate from the default Lake build. Run from this repository in PowerShell.

```powershell
$env:MATHLIB_ROOT = 'C:\path\to\mathlib4'
.\FirstPower\verify.ps1 -File ..\LowDedekindZeros.lean
node .\LowDedekindZerosChecks.cjs
```

Alternatively, run `lake env lean /absolute/path/to/LowDedekindZeros.lean`
from the pinned Mathlib checkout. The Node check uses built-in modules and
[the repository's zeta data](PsiCertificate/ordinates.json). It needs no
package installation.

## What was checked

[Lean source](LowDedekindZeros.lean) compiled without warnings. Each of
the 12 axiom reports listed only `propext`, `Classical.choice` and
`Quot.sound`.

| Lemmas | Scope |
| --- | --- |
| `sine_quotient`, `inner_dilation` | Sine quotient and the bound for the square root expression defining $H$ on $0\le x<1$. The removable endpoint is taken by continuity in the paper. |
| `profile_deriv`, `profile_monotone`, `profile_bounds` | Derivative, monotonicity and two-sided inequality for $4L_0/\pi$ in the $w$ variable in (6). |
| `prime_sign`, `gamma_gap` | Algebraic comparisons given the indicated hypotheses on transform values. |
| `cubic_difference`, `cubic_midpoint`, `cubic_abs`, `cubic_positive` | Second difference and midpoint inequalities for the two cubic functions in (13). |
| `count_transfer` | Combining a lower bound for the total with an upper bound in terms of the count and a central penalty. |

The Fourier identities, positive uniform constants, contour formula, infinite
sums and limiting assertions are written steps. The axioms of the arithmetic
inputs do not occur in these local lemmas.

[Node source](LowDedekindZerosChecks.cjs) first compares four analytic
transforms with Simpson integration on $[-256,256]$ at eleven frequencies
each, including zero, the support boundary for (6), and exterior frequencies.
The largest absolute residual was $2.016\cdot10^{-8}$ rounded up.
It samples the spatial and frequency signs at $R=8,32,128$, four dilations
up to $0.9999$, four centres per dilation and three values of $\lambda$ in
the exact-ratio test. Both signs and transform comparisons passed.

A separate calculation compares the two sides of (10) for
$\mathbb Q$ and $\mathbb Q(i)$. It uses $a=3/4$, $\eta=0.0005$
and centres $t=0$, $6.0209489046976$ and $14.1347251417$ respectively
at the three scales. These test the identity at finite parameters,
independently of the asymptotic range. The computation includes the
conductor, the two real gamma shifts, the pole evaluations at complex
arguments and the prime powers through $e^R$. At $2^k$ the quadratic
character contributes zero. The maximum discrepancies are shown to
two significant figures.

| $R$ | Absolute residual for $\mathbb Q$ | Absolute residual for $\mathbb Q(i)$ |
| --- | --- | --- |
| 8 | $3.5\cdot10^{-10}$ | $5.4\cdot10^{-9}$ |
| 10 | $1.3\cdot10^{-10}$ | $2.3\cdot10^{-9}$ |
| 12 | $6.2\cdot10^{-11}$ | $1.1\cdot10^{-9}$ |

The zero side uses 256 approximate Riemann ordinates. For the additional
factor $L(s,\chi_{-4})$ the program searches for sign changes of the
rotated Dirichlet beta function through height 200 and bisects the
brackets. It uses Euler acceleration and a truncated Stirling expansion
for the phase. This test does not certify completeness of the zero lists,
truncation errors, or continuum inequalities. All numerical results use
floating point.

## Sources and search coverage

The [comparisons](LowDedekindZeros.md#7-comparisons-and-verification)
distinguish fixed windows, first zeros, asymptotic families, and gap bounds
depending on the conductor per degree. For the project inputs we matched
the local declaration files to the cited raw GitHub revisions. The Git
blob identifiers were `f6bed7af5853dd363e17084382ad94a6ee6f7b09`
for the ERH file and `5fce885445240d6c0f0cdb621c71ea8cbc56a400`
for the GLₙ challenge file. This checks which statements were used.
We did not rebuild the upstream proof packages.

The 31 December 2026 search included this repository, arXiv, OpenAlex,
Crossref, Hexagon and selected GitHub repositories. Queries included
“Dedekind zeta” with “low lying zeros”, “short intervals”, “gaps between
zeros”, “Odlyzko” and “Tollis”. We checked the reported versions of
[Trudgian and Zuniga Alterman](https://arxiv.org/abs/2610.16010v2)
and [Kala](https://arxiv.org/abs/2401.10936v1), the 71 results returned by
[Hexagon for Dedekind zeta](https://hexagonmath.org/search?q=Dedekind+zeta&per_page=100)
at the level of titles or search snippets, selected GitHub READMEs and
[the paths in a recent public research tree](https://github.com/arhancanli/langlands-research/tree/9d569482de38c87e41b7910e94dc4992d2e855f7).
Direct Zenodo queries returned HTTP 403. Coverage there was limited to
indexed records from other services. GitHub full-text coverage was also
incomplete. No matching uniform shrinking-interval count was identified
in this sample.
