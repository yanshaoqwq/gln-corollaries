# Verification of the sampled pole estimates

[SampledPoles.md](SampledPoles.md) gives written proofs of the
sampling bound, the perturbation and the strip enlargement result.
The arithmetic specialization uses an unconditional prime gap
theorem. No Riemann hypothesis, new reciprocity theorem or
numerical assumption is used.

## Dependencies and checks on the arguments

* [The sector estimates](SectorTests.md) supply the disk growth
  obstruction and the original strict test. The disk proof at
  radius $R/2$ only needs the moment in its equation (6) for
  $m=1$. In the new proof $\log 2$ supplies this moment in place
  of the old sample at one. The strict margin (16) comes from
  the construction in §4 of that paper before discarding the
  negative main term.
* We used the interval $[x-x^{0.525},x]$ for sufficiently large
  $x$ as recorded in [the zbMATH review of Baker, Harman and
  Pintz](https://api.zbmath.org/v1/document/1696343), Zbl 1016.11037.
  The proof works with any fixed power saving on the gap. The
  prime gap result is an input. We checked the statement in the
  review and did not independently verify its proof.
* The harmonic comparison is applied only on rectangles where
  the real part has fixed sign. Integration by parts in the
  cutoff argument for (12) requires no global derivative bound.
  The logarithmic moment transfers to the real part on both
  edges. Absolute Fourier inversion there is a conclusion of
  the positive-part estimate and Gaussian inversion at zero.
* In Theorem 2, $R$ and the desired pole value are fixed before
  choosing the bandwidth $U$. The translation is chosen last.
  It can be very large. The explicit formula requires decay for
  each test, with no uniform constant required in the translation.
  The perturbation changes both archimedean terms. Equation (8)
  quantifies this cost when the pole value is zero.
* In Theorem 3 the enlarged strip enters twice. In the upper
  bound it permits two horizontal derivatives on the original
  edge. In the construction the new edge moves to $B+1/U$ but
  the pole is still at $iB$ and the sampling frequencies are
  unchanged. Only polynomial dependence on $B+1/U$ occurs in
  the integration by parts bound.

## Lean

[SampledPoles.lean](SampledPoles.lean) uses Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to that compiled checkout. From the repository root run

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\SampledPoles.lean).Path
~~~

All ten printed axiom lists contain only `propext`, `Classical.choice`
and `Quot.sound`.

| Declarations | Scope |
|---|---|
| `kernel_lower`, `log_gap` | Lower estimate for the digamma kernel and passage from relative gaps to log gaps. |
| `decreasing`, `edge_comparison` | The ODE implication from $m''\le k^2m$ and $m'(0)=0$ to $m(y)\le m(0)\cosh(ky)$, via two derivative comparisons. |
| `cosine_gap`, `sample_bound` | The minimum of the uniform and Lipschitz bounds, and (13) for a finite real sum. |
| `recover_pole` | The scalar step from a positive-mass bound to the pole estimate. |
| `boxes`, `translate_sign`, `target` | The finite pigeonhole step for six boxes per coordinate, the sign given an angular error at most $\pi/3$, and the exact scalar correction. |

The harmonic averaging identity, infinite integrals, simultaneous
phase reduction, analytic construction and main theorems remain
written mathematics. The standalone file is checked separately
from the default Lake build.

## Ball arithmetic

[SampledPolesChecks.py](SampledPolesChecks.py) uses CPython 3.12.10
and python-flint 0.9.0 with 192-bit Arb and Acb arithmetic. It needs
no external files. The two runs gave identical output.

~~~sh
python -m pip install python-flint==0.9.0
python SampledPolesChecks.py
python -O SampledPolesChecks.py
~~~

* There are 54 ODE comparisons with the harmonic model
  $\Re(1/(c^2+z^2))$ for $R=1,3,8$, $c/R=1,3,11/20$,
  interval centres $0,R,8R$ and heights $R/4,R/2$.
  Direct quadrature of the horizontal segment and the boundary
  correction in the ODE gives residual balls containing zero
  with modulus below $2^{-84}$. The rational function here is
  harmonic in the test strip. It is only a model for §3.
* There are 120 finite Fourier subtractions with signed atomic
  weights, checking the minimum in (13).
* For the perturbation we used $R=1$, $B=1/2$, $U=2$, $X=281$
  and $K(t)=(\sin(t/4)/(t/4))^4$. This finite model has a
  piecewise cubic Fourier transform instead of a smooth bump.
  Convolving four uniform distributions on $[-1/4,1/4]$ gives
  $\widehat K(u/2)/2$ equal to $\pi/3$ times $4-6u^2+3u^3$
  on $[0,1]$ and $(2-u)^3$ on $[1,2]$, extended evenly and
  zero beyond the support.
* Five inversions on the edge at $x=0,1,37,X-1,X$ give the
  three translated kernels with errors containing zero of modulus
  below $2^{-84}$. The pole value exceeds $0.999999$. The
  transform is strictly negative at $\log n$ for $2\le n\le7$,
  zero at all remaining integer samples $n\ge8$ by support,
  and positive at $\pi/X$. For enlargements $1/2,1/16,1/1024$
  the central term exceeds $\exp(-2\delta)$ and the two
  translates change it by less than $10^{-6}$ at the old pole.
* For the perturbation alone both $A_\mu$ are below $-10$.
  The computation includes the constant term and the integral
  on $[1/1024,2]$. Elsewhere the integrand is nonpositive,
  since the multiplier $1-2\cos(Xu)$ is at least $-1$ and
  the nonnegative unshifted transform is largest at zero.

These examples test specific identities and inequalities. They
do not verify the asymptotic thresholds or the sector sign for
a complete test.

## Source comparison

We searched selected results from arXiv, OpenAlex, Crossref,
zbMATH, Hexagon and GitHub repository and README searches for
Fourier sign uncertainty, positivity in the explicit formula,
sampling at prime logarithms, extremal tests, harmonic functions
in strips and prime gaps. We checked Omar's paper on low zeros
and minimal discriminants and the introduction of Carneiro,
Milinovich and Soundararajan on Fourier optimization and prime
gaps. The paper states how these topics enter the comparison.
Selected GitHub descriptions included
[finite sign uncertainty](https://github.com/seewoo5/discrete-sign-uncertainty)
and [Gaussian explicit formulas](https://github.com/QuantQJ/weil-gaussian-lean).
The search was partial. Several queries failed or returned
unrelated results. We make no priority claim.
