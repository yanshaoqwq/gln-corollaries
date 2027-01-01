# Verification of the length theorem for power weights

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/BesselLengthsVerification.md)

[BesselLengths.md](BesselLengths.md) gives written proofs of
Theorems 1 and 2. Neither result assumes an arithmetic hypothesis.

## Inputs and proof checks

* The sign intervals enter through the two residue identities in
  [the pole paper, §2](PoleCurve.md#2-trading-many-intervals-for-one).
  In the present weighted setting, (6)–(7) justify the two series
  in norm. The norm near zero requires care for either sign of
  the exponent. For positive exponents we absorb a short
  interval to bound the softened norm. For negative exponents
  local integrability of the power is needed in division.
* [Carneiro, Ismoilov and Ramos, v1](https://arxiv.org/abs/2408.01186v1)
  supply the de Branges space, norm conversion, basis formulas
  and factorization cited in §3. Lemma 10 uses the weight
  $|E|^{-2}$. Lemma 16 compares it to the power at infinity,
  and $E$ has no real zeros, so $Q$ meets the hypothesis near
  zero too. The factor $U$ need not be real. Inner products use
  the same rescaled norm throughout.
* In (12) a node at the point of division is harmless because
  the other factor vanishes there. The preceding node carries
  the largest multiplier. At every other node the multiplier
  is bounded away from that maximum uniformly in the grid.
  Applying this to one common $U$ is important in §5.
  For two very close right endpoints the pointwise error
  estimate alone would be insufficient. Subtracting the
  endpoint kernel gives an additional factor $|x-b|$.
* The comparison starting at $q_0=0$ uses a limiting
  Wronskian. In (20) the reference gap is between zeros of
  $J_\nu$ and the phase correction vanishes at those zeros.
  In (5) the translation is applied to the product $wF$.
  Bounds on $\|F\|_w$ by themselves do not compare a
  translated unweighted tail to that product.

## Lean

[BesselLengths.lean](BesselLengths.lean) uses Lean 4.34.1 and
[Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
With the compiled checkout in `MATHLIB_ROOT`, run from the repository root

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\BesselLengths.lean).Path
~~~

The 16 theorems check the following steps.

* The spectral estimate (13) for summable probability masses,
  (14) given the endpoint expansion, selection of an endpoint,
  the bound for the sum of deficits, and the bound on the other
  residues given their separation in deficit.
* Conversion of a kernel correlation to a distance estimate,
  the inner product cancellation used after (18), and recovery
  of the left endpoint from the residue and remainder bounds.
* The derivative in (16) given differentiability and the phase
  equation, two sign tests, the Wronskian derivative, the
  algebra in (10), the lower envelope of the coefficient in
  (20) and the length excess in the perturbation of §7.

All 16 report only `propext`, `Classical.choice` and `Quot.sound`.
The default Lake target does not include this module. The entire
function arguments, analytic basis and factorization inputs,
existence of the phase, comparison and asymptotic arguments,
and the full stability theorem remain written proofs.

## Finite checks

Run [BesselLengthsChecks.py](BesselLengthsChecks.py) with
python-flint 0.9.0. With CPython 3.12.10, FLINT 3.6.0 and 192-bit
Arb, the commands

~~~text
python BesselLengthsChecks.py
python -O BesselLengthsChecks.py
~~~

give

~~~text
orders 18 indexed positive zeros 180
rotated gaps and derivatives 270
large consecutive pairs 24
kernel integrals 108 two-component examples 5
~~~

1. For each indicated order $\nu$ and $\nu+1$ the first five
   positive zeros are enclosed with radii below $2^{-100}$.
   Up to $1/16$ the normalized alternating series starts with
   a strictly dominant positive term. On $[x,x+h]$ with
   $h=1/8$, two zeros of $y=\sqrt t J_\eta(t)$ would force
   $\pi^2\le h^2(1+1/(4x^2))$ by integrating the equation
   against $y$ between the zeros and using the Dirichlet
   Poincaré inequality. The check excludes this throughout
   the mesh. All signs used in bisection are strict. The two
   decimal examples at $p=1$ are bracketed at five places.
2. Additional grids use $B_\nu/A_\nu=1/2,1,2$. For these
   the isolation of a root between the indicated nodes uses
   the strict phase increase from §3. The tests compare
   the corresponding gaps to their adjacent critical values
   and compute the phase derivative using adjacent Bessel
   orders. Large pairs check both ends of the oscillation
   in (20) at three distances for each of four orders.
   Only adjacency of the large pair is needed and certified,
   using the same zero separation estimate. No index is
   asserted for those pairs.
3. Independently of the zero search, the script forms truncated
   power series for $A_\nu(xt),B_\nu(xt)$ with geometric tail
   enclosures and integrates the products against $t^p$ on
   $[0,1]$. It compares the result with

$$
 \int_0^1 t^p\bigl(A_\nu(xt)A_\nu(yt)+B_\nu(xt)B_\nu(yt)\bigr)\,dt
 =\frac{A_\nu(x)B_\nu(y)-B_\nu(x)A_\nu(y)}{y-x}.
$$

This identity follows by differentiating the numerator with
$x,y$ replaced by $xt,yt$ and multiplying inside the derivative
by $t^p$. At zero the boundary term is $O(t^{p+1})$.
The right side is evaluated by hypergeometric functions.
The tests include orthogonal nodes on either side of zero.
All zero residual checks require containment of zero and
absolute value below $2^{-70}$. The final five examples
bound the discarded length in §7 for $\delta$ down to $2^{-60}$.
These finite checks do not prove the assertions for all orders.

## Literature search

See [§8](BesselLengths.md#8-comparisons) for the direct
comparisons, in particular
[Ramos, Corollary 7](https://arxiv.org/abs/2404.07832v1).
Related material checked in the SISSA dissertations includes
[Ramos, Corollaries 5.7 and 6.4](https://iris.sissa.it/bitstream/20.500.11767/146590/3/thesis_last_corrections_antonioramos.pdf#page=133)
and [Ismoilov, Corollaries 2.5 and 3.5](https://iris.sissa.it/bitstream/20.500.11767/152870/1/Extremal%20Problems%20in%20Fourier%20Analysisand%20Applications%20to%20Number%20Theory.pdf#page=65).
The latter application to Yudin's question concerns the
surface measure of positivity sets on a sphere. The PDF links
worked for the comparison. Subsequent requests to SISSA
sometimes returned an access challenge.

Searches of arXiv, Crossref, OpenAlex and GitHub included
terms for sign uncertainty, Logan, Bessel spacings, homogeneous
de Branges spaces, orthogonal kernels and positivity sets.
Other comparisons include [weighted embeddings](https://arxiv.org/abs/2304.06442v1),
[trigonometric polynomials](https://arxiv.org/abs/2606.02299v1),
[Fourier sign regularity](https://arxiv.org/abs/2612.29909v1)
and the project descriptions for [Fourier frames](https://github.com/joaquimortega/MR1923965)
and [point evaluation](https://github.com/joaquimortega/MR4802989).
Some queries timed out or hit rate limits, including requests
for citing papers. We did not find the combined length
classification and stability results in the material examined.
This limited search establishes no priority.
