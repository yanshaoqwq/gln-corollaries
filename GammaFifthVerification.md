# Checking the fifth moment range

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/GammaFifthVerification.md)

[The paper](GammaFifth.md) treats independent centered gamma
terms with either sign, variable shapes above a common positive
floor, and an optional independent normal. All theorems have
written proofs. They use no arithmetic assumptions.

## Relation to earlier work

* The extremal principle for ordinary moments on an interval is
  classical. See [Dette and Schorning, §2, Lemma 2.1](https://arxiv.org/abs/1306.4872v1)
  on principal representations for Chebyshev systems. Once the
  endpoints of the actual support are known, the cubic inequalities
  in §2 of the paper are elementary instances. The constraint
  $\mu\{x\}\ge x^2$ can invalidate both the putative upper endpoint
  and intermediate Gauss rules. It is not preserved by arbitrary
  mixtures. Even knowing sharp outer endpoints leaves the question
  of gaps open.
* [Acevedo, Blekherman, Debus and Riener, Theorem 2.4](https://arxiv.org/abs/2303.09512v2)
  describe the boundary of the Vandermonde image of the probability
  simplex. Here the saturated case involves consecutive power sums
  starting at the **second** power of signed coordinates. We also
  allow unsaturated atoms and a normal term. The proof finds a
  partially removable atom and uses a residual extremum, even
  though the residual can fail the original mass constraint at
  the chosen atom.
* [Clark, Theorems 1.1 and 1.2](https://arxiv.org/abs/2610.19233v2)
  gives an exact $2N$-cumulant gamma fit and approximation rates
  for Bessel exit times. His positive scale measure is weighted by
  the contributions to the mean. Our centered setting uses variance
  weights, admits negative scales and constrains each fitted shape.
  The purpose of §7 is to quantify failure of the ordinary Gauss
  solution under this last restriction. We make no priority claim
  for fitting cumulants by quadrature.
* [Denuit, Lefèvre and Shaked, Theorem 3.2](https://files.ele-math.com/articles/mia-01-56.pdf)
  give the truncated moment characterization of higher convex
  orders. We also checked the bibliographic record for
  [Denuit, De Vylder and Lefèvre](https://api.crossref.org/works/10.1016/S0167-6687%2898%2900053-5)
  on extremal distributions. We did not check the full text of that
  paper. For the integral interpolation compare
  [Pang, Theorem 2.1 and (12)](https://arxiv.org/abs/2609.05914v1)
  and [the previous fourth-order result, §§4–5](GammaOrder.md#5-strictness-and-the-diameter).
  The previous result also treats noncentral terms and already
  gives the upper bound in (5). Here we restrict to central terms
  and fix the fourth moment as well. The new support bound (11)
  allows comparison with attainable extremizers. Strictness and
  the distinction between the two possible gap boundaries matter
  for the distance statements.

We searched selected arXiv, Hexagon, Crossref, OpenAlex, GitHub
and Stack Exchange records on quadratic forms, gamma sums,
moment spaces, power sums, higher convex orders and quadrature.
Some queries were rate limited, timed out or gave no usable
records. These comparisons do not establish priority.

## An independent gap proof

For $m=91/125$ and $h=337/625$, the left side minus the last
quantity in (10), multiplied by $15625$, factors as

$$
 (5x-3)(5x-4)(625x^2-35x-12).
$$

The last factor is positive for $x>1/5$, so every such scale
belongs to $[3/5,4/5]$. Its mass $w$ satisfies

$$
 w(37/35-x)\ge x^2(37/35-x)
 =144/875+(x-3/5)(4/5-x)(x+12/35).
$$

The sum of the left sides over **all** atoms is $288/875$ and
all contributions are nonnegative. An atom in $(3/5,4/5)$ thus
forces every other atom to be at most $1/5$. For this atom $x$,
integrate $(X-1/5)(X-x)\ge0$ to get $x\le41/55$.

If $4/5$ is absent, the support is therefore bounded above by
$41/55$. Integrating $(41/55-X)(X-1/5)^2$ gives $k\le13793/34375$.
If $4/5$ occurs, its minimum mass already accounts for the entire
expectation of $(X-3/5)^2$, so all other mass is at $3/5$. Then
$k=1267/3125$. The excluded interval has length $144/34375$.
Theorem 1 gives the exact lower boundary of the gap. This
independent argument uses only inequalities that also work for
countable data. The Lean proof uses finite sums.

## Lean scope

Use Lean 4.34.1 with MATHLIB_ROOT set to the compiled
[Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
From the repository root run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\GammaFifth.lean).Path
~~~

[GammaFifth.lean](GammaFifth.lean) passed without warnings.
Its 28 public theorems report only propext, Classical.choice
and Quot.sound. The default Lake targets are separate.

| Results | Scope |
|---|---|
| Data, upper and lower bounds | Finite weighted moment identities, (10) for each index, cubic bounds given a support bound |
| isolated_value and isolated_fit | Direct gap proof above, with an example at the isolated value |
| rem_max and jump_identity | Endpoint maximum for the remaining mass inequality and the sign identity at (20) |
| residual_variance through fifth_derivative | Residual determinant and the algebra in (14), (18), (19) given differentiated constraints, including the bounds on the two velocities |
| critical_derivative, critical_bound, endpoint_min | Chain rule for $C$, its derivative bound, and the global endpoint minimum from the derivative signs and continuity |
| Data.penalty and Data.strict_penalty | Identity in (27) given two moment equalities and strict inequality for scales strictly outside $[l,r]$ with positive variance |
| gauss_polynomial, triple_moments, no_two_terms | (28), the four raw sums for $(1,4,5)$, and impossibility of every two-node solution of those moment equations with the floor |

For **no_two_terms** the inputs are two real scales $u,v$ and
masses $a,b$ satisfying $a\ge u^2$, $b\ge v^2$ and moments
$42,190,882,4150$ in degrees zero to three. This allows zero as
a scale and also allows a zero weight. The proof eliminates one
node, localizes the smaller root and contradicts its mass bound.

The existence of the parameters, the support arguments in
generality, extraction of the interior atom, construction and
differentiability of the path, continuation of $2z-e>0$, the
probabilistic transfer, equality cases, compactness, metric
claims and the small-scale asymptotics are written proofs.

## Independent finite checks

With Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0 run

~~~text
python GammaFifthChecks.py
python -O GammaFifthChecks.py
~~~

[The script](GammaFifthChecks.py) uses rational arithmetic and
320-bit Arb enclosures. Both modes produced the same counts.
Failed comparisons raise exceptions even in optimized mode.

| Test | Count |
|---|---:|
| Table rows with distinct outcomes, six-place rounding checks | 3, 12 |
| Rational instances of the atom inequalities | 2500 |
| Support bounds, outer moment bounds, Gauss fits and costs | 600 each |
| Cases using the corrected upper cap | 33 |
| Inadmissible Gauss fits with strict penalty | 96 |
| Residual comparisons, strict and saturated | 86, 10 |
| Partial fraction mass checks | 10 |
| Erlang moment overlaps, strict next moments | 26, 5 |
| Strict fourth-power and fifth-power call comparisons | 388, 97 |

For the table we bracket $a_0,l,r,c$ by sign and solve $J(z)=h$
with strict endpoint signs in small intervals specified in the
script. With $P=1-z^2$ and $M=m-z^3$, invert the first two
conditions of (8) by

$$
 A-B=2\sqrt P\sin\!\left(\frac13\arcsin\frac{M}{P^{3/2}}\right),
 \qquad A+B=\sqrt{2P-(A-B)^2}.
$$

We check the branch inequalities, all three moment equations by
overlap and the rounding by strict enclosure. For the rational
samples we solve the two orthogonality equations directly, select
a scale between the Gauss nodes when the small shape fails, and
solve (15) without computing $B_p$ first. In the ten equality
cases we check the two remaining signed scales and their masses
exactly. Ball overlap by itself is a consistency check.

For the distributional tests take $D=1$ and divide the following
centered sums by $\sqrt{12}$ for unit variance. A pair denotes
a signed scale and an integer shape **before** this division.
Use the law with terms $(-\sqrt2,2),(1/\sqrt2,16)$ and its
reflection as two ordered fits. Between them test both the
symmetric pair $(\pm1,6)$ and the symmetric four-term law with
$(\pm\sqrt2,1),(\pm1/\sqrt2,8)$. These last two laws also
match through degree five, with the pair giving the Gauss fit.

Expand the uncentered rational moment generating function in
partial fractions. A term $(1-az)^{-j}$ with $a>0$ contributes
at nonnegative raw threshold $y$ the normalized call

$$
 a^r e^{-y/a}\sum_{l=0}^{j-1}
 \binom{r+l}{l}\frac{(y/a)^{j-1-l}}{(j-1-l)!}
$$

of order $r$, before multiplication by the partial fraction
coefficient. Negative poles only contribute on the other
half-line. For $y<0$ use the reflected law and the whole
shifted moment. We compare at all 97 half-integer strikes from
$-24$ to $24$ on the centered unscaled laws. This computation
uses neither the transform interpolation nor the order theorem.
