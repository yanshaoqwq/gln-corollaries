# Checking the trace thresholds

[The paper](TraceThresholds.md) gives written proofs. The analytic
input about bell-shaped densities is given below. The paper
has no arithmetic or computational hypothesis.

## Which comparisons are being made?

The numbering here is that of
[Eric Hallman, *Extremal bounds for Gaussian trace estimation*, v1](https://arxiv.org/abs/2411.15454v1).
Use rate one after absorbing the rate into the coefficients.
Write $h$ for the largest permitted absolute scale and $v$
for the variance of the original sum, before adding two
exponentials.

| Question in Hallman | Result here |
|---|---|
| [Conjecture 1](https://arxiv.org/pdf/2411.15454v1#page=9), mean one | The mode lower bound $1-h$ holds. The upper bound $1+h$ fails. The coefficient in $1+2h$ is sharp. |
| [Conjecture 2](https://arxiv.org/pdf/2411.15454v1#page=10), centered | The inflection bound $h+\sqrt{v+h^2}$ fails. The replacement $3h+\sqrt{v+h^2}$ has sharp first-order coefficient for signed spectra. |
| [Conjecture 3](https://arxiv.org/pdf/2411.15454v1#page=11), relative error | Both comparisons in Theorem 6 hold for $\epsilon\ge 2/(nr)$ with $n$ probes and effective rank $r$. |
| [Conjecture 4](https://arxiv.org/pdf/2411.15454v1#page=11), absolute error | Both comparisons in Theorem 7 hold for $\epsilon\ge h+\sqrt{v+h^2}$ with $h=2\lVert A\rVert_{\rm op}/n$, $v=2\lVert A\rVert_{\rm F}^2/n$. |

The first two questions concern all choices of the augmented
pair. In the last two questions the final spectral vector is
specified. Choosing a smallest positive donor throughout the
positive part of a path to that vector gives the improvement.
For signed spectra there is also a preliminary transfer to
fresh positive coordinates with small scales. The
[examples below the cutoffs](TraceThresholds.md#5-smaller-cutoffs-along-paths-to-the-extremizer)
concern one-sided comparisons. The optimal threshold for
a sum of two tails need not follow from those examples.

## Inputs and related work

The first version missed three manuscripts in *Open Problems
in NLA*, all dated 11 September 2026. All four conjectures in
the table have earlier answers there, using the mode estimate
below for the lower inequality in Conjecture 1.

* [Matthew J. Colbrook, Propositions 2.1 and 3.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/references/colbrook-transfer-2026-09-11/manuscripts/04_gamma_auxiliary_counterexamples.tex)
  disproves the auxiliary upper bounds. His four shape-$1/2$
  variables at scales $1,1,1/2,1/2$ yield the augmented law
  $G_3+E/2$. Our three exponentials give $G_4+E/2$.
* [George Stepaniants, RA-12, Lemmas 2–4](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-12/solution.md)
  bounds the mode between the mean minus the largest scale
  and the mean minus the smallest. This gives the lower bound
  in Conjecture 1, using the endpoint mode for total shape at
  most one. He chooses the smallest positive donor, proves the
  capped comparison and passes to a single gamma by subdivision.
  These are also the main steps for Conjecture 3 here.
* [Stepaniants, RA-13, §§3–8](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/65c865e13754b1687ab3794ab22db9cd8550304c/randomized-and-low-rank-approximation/RA-13/solution.md)
  proves Conjecture 4, including signed one-sided comparisons.
  His equation (6) is our (7), with measure weights $d_iD_i$
  and any missing mass at zero. His path transfers from a group
  of equal minimum negative scales, joining groups when they
  meet. Our path uses fresh positive recipients of small scale.
  Both proofs finish the positive part by the minimum donor rule.

The questions pursued in §§3–5 here include the sharp
first-order shifts for unrestricted pairs in (9), actual
transfer reversals and sharpness of the individual-tail
cutoffs in (11) and (12). The formal and numerical checks
below concern the present proofs.

* [Roosta-Khorasani and Székely, Theorem 1](https://arxiv.org/abs/1601.04731v1)
  study majorization for nonnegative weights. Their upper
  cutoff there is $(2\alpha+1)s/(2\beta)$ with $s$ the sum
  of the unscaled weights. Our upper cutoff for general
  transfers uses the scale cap. The smaller cutoff for a
  specified extremal vector uses the donor restriction.
* [Hallman, Theorems 2 and 4 and Appendices A.1–A.2](https://arxiv.org/pdf/2411.15454v1#page=9)
  gives the mode and inflection approach and the two transfer
  identities. [Sections 3–5](TraceThresholds.md#3-two-derivative-identities-at-an-extremum)
  obtain explicit estimates from weighted sums of the changes
  in density or slope under exponential convolution. The
  reference to Hallman's Lemmas 1 and 2 concerns his general
  partial orders. Our paths to the extremal matrices and
  the limiting gamma comparisons are constructed directly.
* [Kwaśnicki, Corollary 1.2](https://arxiv.org/pdf/1710.11023v3#page=3)
  covers the smoothed sums via the assertion there about
  infinitely divisible distributions. The Lévy density on
  each side, multiplied by distance from zero, is a finite
  positive sum of decreasing exponentials. The Fourier
  representation allows a change of drift and normalizing
  constant. We use the implication from these parameters to
  weak bell shape, and smoothness after Gaussian convolution.
  There is no assumption of log concavity on signed sums or
  on the gamma densities of shape below one.
* [Yu](https://arxiv.org/abs/1607.02689v1) studies a single
  crossing for two sums of iid gamma variables under ordinary
  majorization. The single-crossing property can fail below shape
  one. Tail inequalities restricted to specific thresholds
  and the extremal-vector paths allow all positive shapes.
  [Zhang](https://arxiv.org/abs/2612.24559) studies the
  worst spectrum for Gaussian tests in randomized clipping.
  The tests there have a different payoff from a tail event.

Searches included arXiv, Crossref, selected citation results
and GitHub repository and README searches for the paper,
gamma convolution modes, inflections, majorization and
Gaussian trace estimation. Among the public repositories
inspected, [two-spectra-cfar](https://github.com/dIHlHIb/two-spectra-cfar)
uses separate constraints on two exponential sums, and
[gamma-convolutions-stochastic-orders](https://github.com/dylanireland/gamma-convolutions-stochastic-orders)
considers the right spread and star orders. Some citation
queries were rate limited. The reference to RA-13 in
[Eriksson, §1](https://airr.science/papers/ARR-2026-1AHZ4KQ8HJ8SYBHX/)
led to the NLA collection cited above. The search is incomplete.

## Proof details to check

1. The second added variable in the counterexample is at
   scale one. The scale $1/2$ belongs to the original third
   variable. For Conjecture 1 divide all scales by $5/2$.
   For Conjecture 2 subtract only the original mean.
2. At the most negative slope the quantities $D_i$ in (7)
   are nonnegative because averaging increases this negative
   minimum, and division is by a negative number. The
   Gaussian term in the identity for their sum has a
   nonpositive sign. At the mode the corresponding term
   is also nonpositive.
3. In the sharper inequalities of Lemma 2 the sums of the
   weighted deficits must equal one and two. This is why
   the proof uses the unsmoothed identities on the positive
   support. The added pair increases total shape by two
   even if the original shapes are very small.
4. For negative-to-positive transfers, the total variance
   is fixed while the mean changes. The transform in the
   second line of (8) incorporates the moving center.
   For each strict threshold a finite number of new
   coordinates suffices. The cap comparison is independent
   of their number, and continuity gives the endpoint.
5. In the passage to the gamma comparator the sum of the
   shapes at the full scales converges to $m/h$ in (11)
   or $v/h^2$ in (12). The shape of the last partial
   position is at most $d/N$. Its variance is at most
   $dh^2/N$.

## Lean

[TraceThresholds.lean](TraceThresholds.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to the compiled Mathlib checkout and run

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\TraceThresholds.lean).Path
~~~

There are 26 checked theorems with no warnings. Each
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

* The first five differentiate the explicit density expression
  twice and check both derivative signs and the strict
  inflection cutoff comparison. The expression itself is
  derived by convolution in §2 of the paper.
* The next eight include the sign and mass constraints
  from the two derivative equations, elimination of the
  density-to-slope ratio, the mode and curvature bounds
  and the sharper bounds with a smallest donor.
* The next ten check the rational transform identities,
  transfer signs, cap and threshold inequalities, the
  existence of sufficiently many small recipients, trace
  parameters and algebra of the two sharpness examples.
* The last three prove finite compression, including the
  strict decrease of the number of unfilled positive
  coordinates. The theorem `compress` takes the
  one-transfer inequality for an arbitrary functional as
  a hypothesis. Its output preserves total mass, respects
  the cap and has at most one interior coordinate.

The distributional identities, the analytic arguments
behind the derivative hypotheses, the limiting operations,
the asymptotic expansion and application to random matrices
are written proofs. The file does not formalize the full
probabilistic statements of the four conjectures.

## Independent finite checks

Run [TraceThresholdsChecks.py](TraceThresholdsChecks.py) with
Python 3.12.10, python-flint 0.9.0 and FLINT 3.6.0.

~~~text
python TraceThresholdsChecks.py
python -O TraceThresholdsChecks.py
~~~

Both runs gave identical output. The tests use rational
arithmetic and 320-bit Arb enclosures. For integer shapes
the script expands $\prod_a(1-az)^{-d_a}$ in partial
fractions at each scale, after combining repeats. Each term
is the transform of a scaled Erlang variable multiplied by
a signed coefficient. For a nonnegative threshold only
positive scales contribute to the survival probability.
Reflection handles negative thresholds. At rational scales
the coefficients are exact and the first three Taylor
coefficients of the transform are checked separately.

At the fixed-mean threshold $351/100$ replace the equal pair
by $(1+t,1-t)$. For fixed variance use the rational rotation

$$
 \left(\frac{1-t^2+2t}{1+t^2},\frac{1-t^2-2t}{1+t^2}\right)
$$

at centered threshold $17/6$. With $t=1/256$ the certified
upper-tail decreases lie in $(3.014,3.015)10^{-8}$ and
$(1.761,1.762)10^{-8}$, respectively. The code checks
$t=1/1024$ and $1/4096$ as well. It also tests three
distances below each of the individual-tail cutoffs with
$h=1$, $d=1$ and three full scales in the limit.

For positive scales and fractional shapes the script uses a
separate expansion at the smallest scale $c$. For
$D=\sum d_i$ it mixes $cG_{D+j}$ with weights generated by

$$
 \prod_i(c/a_i)^{d_i}
             (1-(1-c/a_i)z)^{-d_i}.
$$

Logarithmic differentiation gives a positive recurrence.
The remaining mass is bounded by $2^{-156}$ before stopping.
For signed tests with two positive unit scales, combine
their shapes to an integer and condition on the sum at
scale $-1/2$. The Erlang tail then gives a finite sum of
exponentially tilted gamma moments. The steps in the
symmetric differences for (8) are $2^{-32}$, with absolute
tolerance $2^{-47}$ after the parameter change for the
rational rotation.

For (9) the two test vectors consist of two unit scales
and either eight half scales or six negative unit scales.
Their shifts are $5/4$ and $5/2$. Densities are computed by
positive series or finite sums. In the positive case the
ratio of successive terms is
$x(A+j)/((j+1)(A+B+j))$ for shapes $A,B$ at scales $1,1/2$.
Once the first omitted term is below $2^{-215}$ and the
ratio below $3/4$, the tail is bounded by $2^{-213}$.
For opposite signs the binomial expansion is finite.
Each derivative with respect to the threshold lowers a
unit-scale shape by one and subtracts the original density.
The tests bracket the two predicted locations within $3/s$
for $n=16,64,256,512$. The asymptotic error in general is
proved in the paper.

| Check | Count |
|---|---:|
| Explicit density and derivative values | 12 |
| Reversals above the two proposed upper thresholds | 6 |
| Reversals below individual-tail thresholds for capped sums | 9 |
| Rational transform coefficients | 2,523 |
| Signed comparisons with the capped and single gamma bounds | 984 each |
| Nonnegative comparisons with the capped and single gamma bounds | 417 each |
| Positive mixture comparisons with each bound | 247 each |
| Independent mixture and partial fraction comparisons | 70 |
| Tilted signed comparisons and partial fraction checks | 12 and 3 |
| Symmetric differences at fixed mean and fixed variance | 72 each |
| Signed tail curvature checks | 72 |
| Smallest-donor mode and inflection tests | 64 each |
| Mode and inflection shift tests | 16 each |
