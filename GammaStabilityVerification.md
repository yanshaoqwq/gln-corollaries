# Checking total variation recovery from moments

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaStabilityVerification.md)

[The paper](GammaStability.md) gives written proofs of three
theorems for signed centered noncentral gamma sums with a shape
floor and a possible normal term. It needs no arithmetic hypotheses.
The bounds hold for two varying laws. In particular neither law
needs to have a fixed number of scales.

## Comparisons with earlier results

* [Nourdin and Poly, Theorem 3.1](https://arxiv.org/abs/1205.2682v4)
  treat convergence in distribution in a fixed finite sum of
  Wiener chaoses to a limit of positive variance. They obtain
  total variation convergence and a bound in terms of the
  Fortet–Mourier distance. Their separate
  [second chaos paper](https://arxiv.org/abs/1205.2684v3)
  discusses finite cumulant criteria for specified targets.
  There is a published erratum to the latter (DOI
  10.1214/ECP.v17-2383). We checked its bibliographic record
  but could not retrieve the correction text. We do not use
  any claim from that paper. For a finite combination of
  centered chi-squares as target see also
  [Azmoodeh, Peccati and Poly, Theorem 3.1](https://arxiv.org/abs/1409.5551v1).
* [Arras, Azmoodeh, Poly and Swan, Corollary 2.1](https://arxiv.org/abs/1704.01376v2)
  give a second Wasserstein distance bound for approximation
  of a specified finite target in the second chaos using a
  polynomial discrepancy and cumulant differences. The constant
  can depend on the target. For a different question about
  quadratic polynomials, [Assaad, Theorem 6.3](https://arxiv.org/abs/2608.12492v2)
  gives a finite cumulant criterion for membership in a class
  of weak limits. We allow arbitrary linear terms in both
  polynomials, and compare their laws in total variation.
* [Do and Dao, Theorems 4.5 and 4.10](https://arxiv.org/abs/2611.36890v1)
  analyze recovery of Gaussian location mixtures using moments
  of a mixing law with an exponential bound on its squared
  norm. They obtain sharp exponential rates, including a sharp
  order in dimension one. The common Gaussian kernel plays
  an important role there. Here an independent normal can be
  absent or have vanishing variance, and even a single gamma
  summand has no such squared exponential bound. Our rate
  statements are up to constants in the exponent and include
  errors in every entry of the data.
* The [compression paper](GammaCompression.md) constructs a
  particular central fit with a good total variation bound
  by keeping the largest scales. Its [verification record](GammaCompressionVerification.md)
  compares Padé approximations and gamma quadrature rules.
  The present argument does not require a selected fit, and
  treats noncentral terms. In particular a single small violation
  of a moment constraint can matter differently here than in
  exact quadrature. The [fourth-order paper](GammaOrder.md)
  compares the same laws under a fixed third moment for tests
  with convex second derivative.

We checked the repository and selected arXiv, Hexagon, GitHub,
OpenAlex, Crossref and Stack Exchange results for combinations
of moment matching, total variation, quadratic polynomials,
Wiener chaos, gamma convolutions and finite cumulant criteria.
Some queries gave no usable records, timed out or were limited.
These comparisons do not establish priority.

## Proof checks and conventions

**Precision.** All errors in (2) are entrywise absolute errors
after the stated scaling, with a common budget. Both lists
have uniformly bounded entries for fixed $D$. For $M$ use §2.
For $A$ use Cauchy's inequality on the circle of radius $3/2$
for $U_F$. Thus a budget $\delta$ corresponds to
$\log_2(1/\delta)+O_D(1)$ bits of absolute precision per entry.
This does not measure the complexity of computing moments,
total coding length of optimally chosen observations or sample
size. For $\delta=0$ and finitely many moments we use the
usual inverse polynomial identities for moments and cumulants.

**Threshold.** Choose $u=3/2$ and $D=1/2$. The script brackets
$c_0$ in $(0.0758,0.0759)$ and $(0.0379,0.0380)$ for $p=1,2$.
At a given frequency the two lists can have disjoint large
scales. This is the factor two in (9). A double zero covers
the first derivative on a noncentral atom. Below the threshold
the interpolation bound on the logarithms goes to zero even
before characteristic function decay is used. Equation (15)
then uses that decay once. The integration in (14) needs the
factor $t^2$ near zero. In the high bands the phase corrections
can differ between the two laws. Only the low bands estimate
the modulated difference itself.

**Lower bounds.** On the grids in (17) the first unmatched
power sum of the cosines has difference $m/2^{m-2}$. This
follows by retaining the two extreme Fourier modes in
$\cos^m\theta$. For (22) the small grids keep enough variance
that at the testing frequency the normal multiplier is at least
$\exp(-r^2s^2)$, with $r^2=Dm/2$. The common gamma multiplier
loses at most another exponential in $m$. In contrast the
data errors have the factor $(\epsilon/\sqrt m)^m$ up to
an exponential. Formula (20) interpolates between the two
precision regimes. It controls both finite lists and the
fixed frequency interval, with the additional limit $n$
on the exponent only for the finite lists.

## Lean scope

Use Lean 4.34.1 with MATHLIB_ROOT set to the compiled
[Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the repository root run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaStability.lean).Path
~~~

[GammaStability.lean](GammaStability.lean) passed without
warnings. Its 16 public theorems report only propext,
Classical.choice and Quot.sound. The default Lake targets
are separate.

| Results | Scope |
|---|---|
| mode_sum, grid_match | For a primitive root of order $m$, equality of all grid power sums of order below $m$ for arbitrary nonzero starting phases, in the algebraic cosine coordinates $(z+z^{-1})/2$ |
| one_grid_product, two_factors, grid_product | Product formula from the polynomial of the roots of unity and its two-factor consequence when $4$ divides $m$ and the initial phase has $m$th power equal to either sign |
| cancel_pole, double_zero | Polynomial divisibility and degree in (10), value and derivative at repeated roots |
| factor_bound, kernel_identity | Real factor inequality and resolvent identity for the derivative term |
| degree_budget, exponent_reserve | Degree and exponent comparisons (9)–(11), (15) under their stated inequalities |
| log_tangent, log_lower, one_decay | Both scalar logarithm inequalities and the single-atom lower bound in (8) |
| weight_room, log_threshold | Weight slack for $M_j$ and the exponential upper threshold from (8) |

The identifications with probability laws, concentration of
the frequency estimates, Markov and Fourier estimates,
summation, analytic continuation bounds and recovery rates
are written proofs. The grid results are algebraic and assume
the primitive root and phase conditions.

## Independent finite checks

With Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0 run

~~~text
python GammaStabilityChecks.py
python -O GammaStabilityChecks.py
~~~

[The script](GammaStabilityChecks.py) uses exact rational
arithmetic and real and complex balls at 640 bits, raised to
4096 bits for the small differences. A failed check raises
an exception in either mode. Both runs gave the same counts.

| Check | Count |
|---|---:|
| Exponent brackets | 2 |
| Scaled cumulant inequalities, decay bounds, phase derivative bounds | 3200, 400, 1200 |
| Binomial cancellations for central and noncentral data | 306 |
| Pole cancellation, quotient, coefficient norm, resolvent difference | 54 each |
| Large-scale zeros and derivative zeros | 104, 52 |
| Small-interval values and derivative bounds | 868 each |
| Grid powers, first unequal powers, products | 1680, 20, 160 |
| High-frequency separation for (17) and (19) | 80 each |
| Small differences for (19) in $M$, $A$, band samples | 1720, 1800, 320 |
| Strict first differences for (19) in $M$ and $A$ | 40 each |
| Separation for (22), first unequal entries and small differences | 120, 240, 960 |

The interpolation checks use even and odd binomial lists with
identical power sums below the binomial order. The Poisson
means are a fixed multiple of the shapes. These lists are
tested before variance normalization. The script computes the
full difference directly from the simple and double poles
and independently from the residual on small scales alone.
It checks function values and derivatives at the large scales.

For the grid tests the nodes are computed as cosines of rational
multiples of $\pi$. The powers are compared with the constant
Fourier coefficients and products with the closed formula.
The small ordinary moments are computed by the recursion for
the exponential of the log transform, including the common
term. The tests for (22) use $v=0,e^{-3m},e^{-m},1/m,1/2$
and $D=1/10,1/2,1,3$. The bound with constant four in the
finite test is only a sample check. The proof allows a constant
depending on $D$. Strict comparisons certify the tested
inequalities, while overlap or enclosure of zero checks
consistency only.
