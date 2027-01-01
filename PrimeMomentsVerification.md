# Verification of the prime moment bounds

[PrimeMoments.md](PrimeMoments.md) gives written proofs of
Theorems 1–4. The Lean file proves integral comparisons and
auxiliary results. No numerical claim is used as a premise of
a theorem.

## Inputs and scope

* The unconditional row of Theorem 1 uses the classical
  Vinogradov–Korobov zero-free region for the Riemann zeta
  function. Theorem 2 uses its growth bound. We checked the
  statements of [Bellotti, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2306.10680v1#page=2)
  for $1/2\le\sigma\le1$ in the growth bound and $|t|\ge3$
  in both statements. No specific numerical constants are needed.
* **Z** is any fixed zero-free half-plane to the left of one
  for $\zeta$. Only the growing modulus result uses **D**,
  the uniform version over Dirichlet characters. We checked
  [OpenAI, The Quasi-Riemann Hypothesis, Theorem 1.1, p. 4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf#page=4)
  at revision 0364b3e06d1c3b91010358658966a9ae79491f15.
  Its Dirichlet clause includes $\zeta$ and allows the principal
  pole. We use the assertion for $\Re s>7/8$ as an upstream
  hypothesis. We have not independently verified the proof.
  No stronger zero-free half-plane, RH, GRH or Hecke clause
  is needed.
* [SectorTests, §2](SectorTests.md#2-the-lower-bounds)
  gives the disk obstruction. The moment on $[1,R]$ suffices
  in its proof with scale $R/2$. For the counterexamples we
  use its Proposition 2, with the quantitative exterior margin
  given in [SampledPoles, §7](SampledPoles.md#the-lower-bound-on-the-enlargement).
  Its exponent $A$ ranges over a bounded set, so a common larger
  decay exponent can be used in a lower bound for the margin.
  The rectangle estimate and the translation construction are
  from [SampledPoles](SampledPoles.md). No prime gap theorem is
  needed here.

## Checks on the arguments

* The factor $1/z$ in (10) comes from Lebesgue measure on
  $[0,\infty)$. The factor $\varphi(d)$ in (2) cancels the
  denominator in character orthogonality. Higher prime powers
  must be removed in their own residue classes.
* Formula (12) starts strictly inside the absolute convergence
  region. On shifting, only the compensated transform is
  continued past the imaginary axis. The lower bound on
  $\Re w$ is allowed to decay at infinity in the unconditional
  row. The far part of (13) is integrated separately.
* The modulus factor in (11) is absorbed at high cutoffs.
  The extension to arbitrary twists in (14) uses positivity
  at zero. Bounding each character separately at this step
  would introduce an unwanted modulus dependence.
* The large-$X$ case of (16) uses the unweighted tail in (6)
  for the term $e^{C\lambda}$ in (17). This keeps the coefficient
  of $N_W$ independent of $\lambda$. No a priori supremum or
  absolute inversion on the edge is assumed. The pole limit
  in (18) comes after bounding the damped sums.
* Theorem 2 needs only an upper estimate on the real part in
  (21). The exterior sign and the three positive coefficients
  allow that direction. This argument controls a positive real
  maximum and does not bound the entire complex modulus.
* In Theorem 3 first fix $R$ and let $T$ tend to infinity along
  a subsequence. At the endpoint only the kernel mass constant
  in the central range must be uniform in $R$. In Theorem 4
  the new packet is confined to $m\le R|u|\le5m$. Its
  log-frequency gap separates the class $-1\bmod d$ from
  the packet whenever $\log(d-1)>5m$.

## Lean

[PrimeMoments.lean](PrimeMoments.lean) was checked with Lean
4.34.1 and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to that compiled checkout. From the repository
root run

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\PrimeMoments.lean).Path
~~~

All 14 printed axiom lists contain only `propext`, `Classical.choice`
and `Quot.sound`. The default Lake build is separate.

| Declarations | Scope |
|---|---|
| `ramp_nonneg`, `ramp_vanish`, `ramp_order` | Order properties of the piecewise linear cutoff. |
| `dominated_phase`, `discrepancy_difference` | The integral inequality (14) for two positive measures and a norm-bounded vector phase, given the zero-frequency bound and area bound. |
| `moving_bound`, `pole_domination` | The comparison in (18) for a general positive measure, with the sign only from the lower cutoff onwards. |
| `test_multiplier`, `signed_tail`, `shifted_tail`, `zero_fraction` | Angular identity, one-sided tail inequality, shifted argument bounds and sign of a zero term. |
| `weight_split`, `recover_both`, `two_bands` | Scalar steps in (17), the combined absolute error bound and the two translated support intervals. |

Integrability hypotheses for the comparisons, analytic continuation,
contour shifting, limiting arguments, arithmetic inputs, the
sinc transform and the main theorems remain written mathematics.

## Ball arithmetic

[PrimeMomentsChecks.py](PrimeMomentsChecks.py) uses CPython 3.12.10,
python-flint 0.9.0 and FLINT 3.6.0 at 192 bits. It uses no input
files. The ordinary and optimized runs gave the same output.

~~~sh
python -m pip install python-flint==0.9.0
python PrimeMomentsChecks.py
python -O PrimeMomentsChecks.py
~~~

* 30 transform checks compare finite quadrature on $[H,2H]$
  plus the exact exponential tail with $k_H$, and test the
  low-frequency bounds. The transform residual balls contain
  zero and have modulus below $2^{-80}$.
* 33 checks compare Acb series for Dirichlet logarithmic
  derivatives with direct sums of primes and higher prime
  powers through $4096$ for all reduced classes modulo
  $1,3,5,8$ at heights $0,-3,11$. These test the character
  combination in (10) at $1+\Re z=7$ in absolute convergence.
  Each error is below the elementary tail majorant obtained
  by integrating $\varphi(d)(\log x)/x^7$ from $4096$.
* 48 comparisons in (14) enumerate every prime on the support
  of the ramp difference, with $\epsilon=1/8$ and $2U\le8$.
* 12 checks of the exact two-exponential multiplier before
  (7) use a Gaussian on the real line. For $s\ge40$ the
  integrand has modulus at most $2\sqrt{2\pi}e^{-s^2/18+s/2}$.
  The exponent has derivative below $-3$. Adding this tail
  enclosure after quadrature gives residual balls containing
  zero with modulus below $2^{-80}$. The Gaussian here only
  tests inversion.
* The packet is normalized at the pole for $m=4,10,20$.
  There are 108 exterior sample checks of the cosine and
  sinc estimates in scaled coordinates. These finite points
  do not certify the continuous exterior inequality.

## Literature checks

We searched selected OpenAlex and Crossref results, GitHub
repositories and README text for logarithmic derivatives, sign
sampling, prime logarithms and Fourier optimization in progressions.
We compared the items cited in [§8](PrimeMoments.md#8-comparisons)
and selected results including
[Li and Zhao](https://arxiv.org/abs/2404.17250),
[Leong](https://arxiv.org/abs/2405.04869),
[Quesada-Herrera](https://arxiv.org/abs/2411.05095) and
[Liu](https://arxiv.org/abs/2610.12234).
Leong's smaller logarithmic exponents for the reciprocal concern
$1/\zeta$, a different quantity from (19). Liu studies a stronger
fixed half-plane. Its numerical improvement is unnecessary here.
Some search requests were rate limited and some preprint files
were inaccessible. The comparison is partial and makes no claim
of priority.
