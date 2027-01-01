# Checking the gamma compression bounds

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaCompressionVerification.md)

[The paper](GammaCompression.md) concerns independent gamma
terms with real scales and a possible independent normal.
All three theorems have written proofs. They use no arithmetic
assumptions. The upper bounds are for central gamma terms.
The lower bound also allows noncentral terms in the fit with
the cost specified in §6.

## Comparisons

* [Riener, Theorem 2.6(2) and Corollary 2.7](https://arxiv.org/abs/1409.0699v2)
  give a degree principle. For the unweighted finite fiber with
  powers $2,\ldots,n+2$, it already gives a point with at most
  $n+2$ distinct coordinates, counting zero if it occurs.
  Extremizing a further power sum and using a Vandermonde
  matrix are familiar arguments. We exploit the missing first
  power to get $n+1$ **nonzero** values, allow arbitrary fixed
  positive weights, handle the signs at the caps and restore
  the constraints after truncation. The integer examples show
  exactly when a signed cap can require another value. The
  argument in §2 instead varies the shapes and counts the
  normal. The [fifth moment paper](GammaFifth.md) treats that
  question in more detail for $n=3$.
* For positive generalized gamma convolutions, see
  [Furman, Kuznetsov and Miles, §§3–4](https://variancejournal.org/article/141992.pdf)
  on fitting by Padé approximation to a logarithmic derivative,
  with exponential convergence of Laplace transforms on compact
  subsets of the cut plane. We checked the bibliographic record
  and later accounts of the earlier work of Furman, Hackmann
  and Kuznetsov (DOI 10.1016/j.insmatheco.2019.10.003), without
  checking that full text. For a related quadrature method for
  Lévy processes with completely monotone jumps see
  [Hackmann and Kuznetsov, Theorems 1 and 2](https://arxiv.org/abs/1404.0597v2).
  They use hyperexponential processes and obtain exponential
  convergence of Laplace exponents on compact sets.
  [Laverny et al., Theorem 3.2.1](https://arxiv.org/abs/2103.03200v3)
  give exponential decay of Laguerre coefficients under their
  well-behavedness condition.
* [Clark, Theorems 1.1 and 1.2](https://arxiv.org/abs/2610.19233v2)
  constructs the unique positive $N$-term gamma approximation
  matching the first $2N$ cumulants for a Bessel exit time.
  His bounds include a geometric rate for distribution functions
  and a superexponential rate for transforms on compact sets.
  Here the input varies over a whole class, signs can differ
  and a fixed shape list can enforce integral degrees of
  freedom. We bound total variation. We use the decay from
  both the retained factors and the residual variance, and a
  common translation before applying Plancherel.
* [Ma, Wu and Yang, §4.1.1](https://arxiv.org/abs/2404.08913v2)
  compare ranks of trigonometric moment matrices in lower bounds
  for Gaussian **location mixtures**. For the gamma **sum**
  we use a divided difference of two logarithmic derivatives.
  A local polynomial Markov inequality recovers their difference
  from the characteristic functions without bounds on the
  moments of a fit. Translation cancels in the matrix. Each
  double pole costs at most two dimensions.

We searched selected arXiv, Hexagon, GitHub, OpenAlex, Crossref
and Stack Exchange records on power sums, quadrature with weight
constraints, approximation of gamma convolutions, moment matching
and distances between laws. Some queries timed out, returned
no usable records or were rate limited. This comparison does
not establish priority.

## Scope and boundary checks

The fixed-shape count concerns the number of different scales.
For integer shapes in units of $D$ it need not bound the sum of
the multiplicities. At a repeated scale one can move an individual
term in §3. Alternatively a whole group can be moved together.
The sharpness arguments even allow a fit to change the total
multiplicity. In the limiting argument for the signed cap a
vanishing node of unbounded multiplicity can leave a nonzero
second power sum. The exceptional term in the dimension count
accounts for exactly that possibility.

For the upper error bound, the transform difference has a
factor $q^{k+2}$ before differentiation. Removing only $q^k$
leaves $h q^2$ to absorb in $H(q)^h$. This also absorbs its
square from differentiating the integral in (15). The linear
phase in §5 works simultaneously on the two frequency halves
because $\theta'$ is even. Without the translation a phase
derivative of order $N$ near the maximum would lose a power
of $N$ in this estimate.

In §6 the interval for the Markov bound has length $1/(2m)$,
and the degree bound $2m$ gives the factor
$2(2m)^2/(1/(2m))=16m^3$. The modulus ratio of the denominator
is at most $e$ on each such interval. The second term in the
quotient rule costs at most $2m S$. For the last step, use
$\|Bv\|_2\ge\|v\|_2/(\sqrt{17m}\,C^N)$ and the minimum weight
$1/(4m)$. This gives the denominator $68m^2 C^{2N}$ in (22).
The two exponential bases in the paper need not be sharp.

## Lean scope

Use Lean 4.34.1 with MATHLIB_ROOT set to the compiled
[Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the repository root run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaCompression.lean).Path
~~~

[GammaCompression.lean](GammaCompression.lean) passed without
warnings. Its 23 public theorem reports list only propext,
Classical.choice and Quot.sound. The default Lake targets are
separate.

| Results | Scope |
|---|---|
| jac_factor, jac_nonsingular | Factorization and invertibility for arbitrary consecutive powers starting at any integer at least two |
| leading_sum through descend_power | Interpolation and all the directional derivatives at (9), for any number of distinct nonzero nodes and positive shapes |
| positive_cap, negative_cap | Inward directions at the positive cap and, with odd $n$, at the negative cap |
| cap_obstruction | No single small location with integer multiplicity given the two rescaled inequalities in the four-scale example |
| change_variable through logH_bound | Frequency substitution and derivative, logarithmic derivative of $H$ and $\log H\le-2q^2$ |
| profile_derivative through peak_value | Global maximum under the stationary equation and its value under (2) |
| gram_entry, gram_double, cost_rank | Single and double pole identities and rank bound for any given sum of outer products |
| floor_weight, rational_step, lower_bound | Minimum weight, arithmetic combining derivative bounds and last inequality from (20) and the spectral comparison |

Compactness, implicit function arguments, sharpness in general,
the convolution and Fourier arguments, Markov's inequality,
conditioning of the interpolation matrix and the probabilistic
statements are written proofs.

## Independent finite checks

With Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0 run

~~~text
python GammaCompressionChecks.py
python -O GammaCompressionChecks.py
~~~

[The script](GammaCompressionChecks.py) uses rational arithmetic
and 512-bit real and complex balls. It raises exceptions on
failure in both modes. The counts agreed.

| Check | Count |
|---|---:|
| Jacobian, derivative of the mass in (7), endpoint signs | 156 each |
| Directional derivatives | 1404 |
| Two large coordinates and excluded multiplicity | 4 each |
| Binomial power sums, Chebyshev cancellations | 192, 16 |
| Logarithm remainder and transform bound | 64 each |
| Characteristic function envelope | 128 |
| Root brackets, chi-square specialization, quadratic majorant | 6, 1, 1194 |
| Gram entries, inverse row bounds, determinants | 1014, 104, 13 |
| Shifted noncentral entries and minor tests | 1578, 18 |

* For (7) solve the differentiated equations by rational
  elimination and compute the primitive independently by
  polynomial multiplication. Both caps occur in all 156 tests.
  For the explicit cap obstruction use the actual values of
  $p_2-p_4$ to bound the small mass and then the possible
  multiplicity at four different scales.
* For (14) compare the direct logarithms on even and odd
  binomial groups with the integrated power series. Before
  integration, factor $\mathrm i^j$ out of each coefficient
  of the Chebyshev sum, with the mass $h$ included. The two
  successive recurrences with lag two multiply that series by
  $(1-q^2)^{-2}$. The absolute coefficient at index $j$ is at
  most $2h(j+1)^2$. After integration the tail beyond $R=128$
  is bounded by
  $16h q^{R+3}(R+2)/(1-q)^2$. The tests compare directly with
  that bound, including $q=1/8$. The extra precision matters
  at this smallest value.
* For (21) the determinant for the positive example can be
  calculated independently by the Cauchy determinant formula.
  Since $s_i=u_i$, its value is
  $\prod_j p_j\prod_{i<j}(u_i-u_j)^4/\prod_{i,j}(1+u_i^2u_j^2)$.
  The rational result and the complex ball computation overlap,
  with a strictly positive real part. For the noncentral test
  differentiate the uncentered logarithm directly. Use one
  noncentral and one central scale, normal variance and shifts
  zero and $10^{30}$. A principal minor of order four has
  negative determinant, and the full determinant of order at
  least five encloses zero. Enclosure of zero and ball overlap
  check consistency only.
