# Checking the fourth-order comparisons

[The paper](GammaOrder.md) gives a written proof for every
positive shape floor, including countable sums. It uses no
arithmetic hypotheses.

## Relation to earlier work

* [Pang, Theorem 2.1 and (12)](https://arxiv.org/abs/2609.05914v1)
  already compares centered real Gaussian quadratics with a gamma
  difference under fourth convex order. After dividing his quadratic
  form by $\sqrt2$, the comparison has the same $m$ as in §1,
  scales $\pm\sqrt2$ and shapes $(1\pm m)/4$. One can apply
  his chord argument on $[-B,A]$ as soon as the coefficients
  have been localized. Cubic calls meet his growth assumptions.
  Thus the central Gaussian upper comparison has a short route
  from existing work. Also [GammaSigns, (19)](GammaSigns.md#10-the-two-crossings-near-the-mean)
  gives the upper fourth moment, with its $p=\max(A^2,B^2)$.
* The additional issues are the lower extremum, the effect
  of a linear term and the shape constraint on **both** laws.
  Section 3 compares a mixture of two Erlang laws at fixed mean
  with its two limiting choices of scale. This yields extremizers
  within the original class. Sections 5–7 give the diameter,
  its equality cases and two explicit ordered paths. Even the
  first path stays within two Gaussian coordinates when $D=1/2$.
* [Denuit, Lefèvre and Shaked, Theorem 3.2](https://files.ele-math.com/articles/mia-01-56.pdf)
  give the truncated moment characterization. For more on process
  comparisons using jump measures see [Bergenthum and Rüschendorf](https://arxiv.org/abs/math/0703793v1)
  and [Criens](https://arxiv.org/abs/1606.04993v6). The integral
  interpolation in §4 is related to Pang's proof. We give the
  positive measure explicitly to settle strictness. We make no
  priority claim for general transfer principles or the distance
  formula for a single ordered pair.
* [Zhang, Shen and Wu, §§2.2–2.3](https://arxiv.org/abs/2005.00905v2)
  discuss the Hall–Buckley–Eagleson fit and the
  [Liu–Tang–Zhang method](https://api.crossref.org/works/10.1016/j.csda.2008.11.025).
  We used their account of the latter and checked its bibliographic
  record. Their strict inequality $c_3^2>c_4c_2$ corresponds here
  to $m^2>h$ for the genuinely noncentral branch. Section 7
  verifies the shape floor for feasible data, includes the boundary
  case and continues in convex order using a second, oppositely
  signed central term. For formulas for moments of gamma differences
  see [Forrester](https://arxiv.org/abs/2309.09516v2).
* [Galatan, Theorem 1.2](https://hexagonmath.org/2612.04540v1)
  gives a Gaussian lower comparison for unshifted absolute moments
  above two on each homogeneous Wiener chaos, via truncated
  squares of the absolute value. This covers, in particular,
  the normal lower bound on the central second chaos at zero
  skewness. Here the tests include translations and the
  comparison depends on the prescribed skewness. In (5) one
  can mix the first and second chaoses. See also Eriksson's
  repositories on [upper moments](https://github.com/lluiseriksson/upper-gamma-chaos-khintchine/tree/aee796fbb5f2a14d2d5c0680169757f202de1e10)
  and [lower exponents](https://github.com/lluiseriksson/gamma-chaos-khintchine/tree/00ee03a6401eb85e422050d54613fd67b3a5b89a)
  for central sums with common shape and unrestricted skewness.

The search included selected arXiv, Hexagon, AIRR, OpenAlex,
Crossref and GitHub records on quadratic forms, gamma
convolutions, higher convex orders and moment matching.
[Ireland's gamma comparison](https://github.com/dylanireland/gamma-convolutions-stochastic-orders/tree/20107f37dec0de8a40f2ebe3f6903c32c8313883)
concerns right spread and star order with positive coefficients.
Some searches timed out or hit rate limits, particularly on
OpenAlex. Coverage is incomplete and establishes no priority.

## Details worth checking

1. The weights in (7) are variance weights. The Poisson parameter
   is the mean of the added gamma shape. For the conventional
   noncentral chi-square, it is **half** the noncentrality.
2. The scale derivative in (10) holds the conditional mean $2c$
   fixed. On the lower boundary the factor $1-u^2$ cancels
   before taking the derivative in $c$. The proof only
   differentiates the inverse on the open interval.
3. In (16) the weight integrates to $1/12$. Combining this with
   $\int D_1=3(h_U-h_L)$ gives the mass in (17). The fractional
   variables can have shapes below $D$. They are used only in
   the proof of the transfer. A strictly positive lower bound
   for the density on a neighborhood, followed by continuity
   of $D_3$, is important for tests with atoms in $g^{(4)}$.
4. Near zero the two extreme cubic calls differ strictly for
   $|m|<1$. The strictness argument there applies separately
   to any law distinct from an endpoint. It yields uniqueness
   of the diameter pair without assuming comparability of two
   arbitrary interior laws.
5. The normalizations of the two paths differ. In (21) the
   positive term uses the minimum shape with variable Poisson
   parameter. In (24) it has variable shape and zero Poisson
   parameter. The latter construction uses the freedom to vary
   the shapes in (1).

## Lean scope

Set MATHLIB_ROOT to the compiled
[Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the repository root in PowerShell run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaOrder.lean).Path
~~~

[GammaOrder.lean](GammaOrder.lean) passed with Lean 4.34.1 and
no warnings. Its 31 public theorems report only propext,
Classical.choice and Quot.sound. The default Lake targets are
a separate build.

| Part | What is checked |
|---|---|
| §§1–2 | Endpoint identities, weight and scale inequalities, combination of the two Erlang formulas |
| §3 | Derivatives, monotonicity, supporting line, upper chord, localization of all effective scales, finite weighted comparison for every nonnegative strike |
| (12)–(13) | Summand identities and the lower quadratic remainder with constant $8/9$ |
| §§5–6 | Normalized width, path moment identity, derivative of the positive call given the implicit equation and its differentiated form, strict sign |
| §7 | Parameter inequalities and moment identity for one term, cleared central moment identity, combination of two chord bounds |

In particular, **sandwich** uses the explicit excess functions,
a finite index set and the displayed constraints on weights,
scales and moments. The reflected application is by the same
theorem with signs reversed. The identification of these functions
as expectations, existence of the parameters, countable limits,
transform argument, support and equality proofs, metric statements,
construction of the paths and the shifted-power obstruction are
written mathematics.

## Independent finite checks

With Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0 run

~~~text
python GammaOrderChecks.py
python -O GammaOrderChecks.py
~~~

[The script](GammaOrderChecks.py) uses exact arithmetic and
320-bit Arb balls. Both modes produced identical counts. Failed
comparisons raise an exception in either mode.

| Check | Count |
|---|---:|
| Multivariate polynomial identities | 5 |
| Rational moment bounds and overlapping inverse brackets | 600 each |
| Effective scales inside the localized interval | 3264 |
| Single-term fits, junctions and central fits | 84, 4, 210 |
| Moment overlaps through degree three | 400 |
| Strict shifted even-moment comparisons | 1800 |
| Matching on the first path | 20 |
| Strict adjacent cubic-call comparisons on that path | 78 |
| Poisson remainder ratio conditions | 89 |
| Off-path cutoff conditions | 34 |
| Off-path strict cubic-call sandwiches for $D=1,1/2$ | 17 each |

For the rational tests bisect both $f$ and $A^3-B^3$ on a
rational parametrization of the quarter circle. Test all the
$c_i$ against the **inner** bounds for $[-B,A]$. The moment tests
use the cumulants $(j-1)!(d+j\lambda)a^j$ of each centered term for
$j\ge2$, with the normal variance added at $j=2$. The five
floors are $1/7,1/2,1,5,100$. The even orders run from four
through fourteen, at three shifts. Ball overlaps are consistency
checks only. Strict comparisons require disjoint ordered bounds.

For (21) take $D=1$. Condition on the Poisson count and integrate
out the negative exponential. At a positive remaining argument $z$
and negative scale of magnitude $s>0$, the expected positive
cube is

$$
 z^3-3sz^2+6s^2z-6s^3+6s^3 e^{-z/s}.
$$

Integrate this against the positive Erlang term using upper
incomplete gamma functions. Bound the omitted Poisson probability
from count 160 by a geometric series and use Cauchy–Schwarz
with the full shifted sixth moment. Use the normal integral at the
normal endpoint. At zero strike for the symmetric Laplace endpoint
the positive third moment is $3s^3$.

For the tests away from this path, use a centered exponential
minus two independent centered gamma terms, allowing noncentrality.
For raw threshold $a\ge0$, positive scale $r$ and uncentered
sum $V$ on the negative side, the call equals
$6r^3 e^{-a/r}\mathbb E e^{-V/r}$. At $D=1/2$, evaluate (5)
directly. Integrate the shifted square by recurrence on the two
normal tails. For the upper law use polar coordinates, so that
the uncentered variable at angle $\theta$ is an exponential
multiplied by
$w=\sqrt2(A\cos^2\theta-B\sin^2\theta)$. For a nonnegative raw
cutoff $c$, the conditional call is $6w^3e^{-c/w}$ on $w>0$ and
zero otherwise. In the first quadrant it is decreasing.
Right-endpoint sums give sufficient lower bounds for the upper
law. All these tests are finite examples independent of the
transfer in §4.
