# Checking the minimum for ultraspherical weights

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/WeightedIntervalsVerification.md)

[The paper](WeightedIntervals.md) is a written proof. It uses
classical facts about Jacobi polynomials and real analysis.
No arithmetic conjecture or computational hypothesis enters the result.

## Comparison with earlier work

The papers in [§1](WeightedIntervals.md#1-results-and-background)
use several conventions. In particular the 2012 paper states
its problem for exact degree and uses both "nonnegative" and
"positive" for sets of the same measure. Its Lemma 3 applies to
crossings of arbitrary odd multiplicity. We reproduce the variation
because our admissible degree can be smaller than the bound.
The 2010 quadratic solution is used at degree two.

We checked the 2006 Ural article and the Russian texts from
2010, 2012 and 2014. The
[2015 translation](https://doi.org/10.1134/S0081543815020200)
of the order estimate is the same work as the 2014 paper.
The comparison also included the area and radius statements of
[Ismoilov, v1](https://arxiv.org/abs/2606.02299v1) and the scope
of the [local theorem](SphericalCaps.md). Searches included
arXiv, Math-Net.Ru citation lists, zbMATH, Crossref,
Semantic Scholar and GitHub repositories, with terms including
Tikhanovtseva, Yudin, zero mean, positivity sets, Jacobi polynomials
and ultraspherical weights. OpenAlex returned a citation count of
two for the translation but rate limited the citing-works query.
We did not identify an all-degree same-weight solution in the
material inspected. This is a limited comparison without a
priority claim.


## Proof checks

* In §2 the pole weight of the odd rule cannot be certified by
  squaring a cardinal polynomial on all the nodes. That square
  would have degree $2n$. The sign instead follows by testing a
  degree $n$ polynomial and comparing its value at the pole with
  its value in the limiting rule.
* In §3 one moves a single copy at a multiple crossing. The
  remaining even power does not affect signs off the original
  zero. For the degree-slack argument both end values must be
  positive before factoring out a strictly positive polynomial.
* On the missing parameter interval of the even rule, the
  bounded interval must contain a moving node even at exceptional
  parameters, by continuity. Simultaneous containment of two
  nodes is excluded by (8). The exclusion is for nodes **at the
  same parameter**. The full ranges of motion need no such
  lower bound on their distance.
* The surface density is unnormalized in the proof. In mass
  coordinates $U_z=U'/w$ and $W U_z=p w U'$. In (11) the
  boundary term tends to zero separately at both ends. The
  second solution in a nodal gap never has to be extended
  through a singular pole.
* Formula (19) on its own does not imply a pointwise ordering
  of speeds. For instance at $n=6,d=3,q=2$ the first node has
  about $0.27115$ times the speed of the last node and about
  $2.09242$ times its cumulative displacement in mass. The
  interval check below certifies both strict inequalities.

## Lean

[WeightedIntervals.lean](WeightedIntervals.lean) uses Lean 4.34.1
and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
With the compiled checkout in `MATHLIB_ROOT`, run from the
repository root

~~~powershell
.\FirstPower\verify.ps1 -File (Resolve-Path .\WeightedIntervals.lean).Path
~~~

The module checks 22 theorems. Each `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`. There were no warnings.

* `sample_pos`, `extend_cover`, `one_branch` and `interval_cover`
  prove the finite sampling and connected-cover arguments.
  The last lemma takes continuous node functions and a strict
  spacing bound in mass coordinates. Functions on the parameter
  interval can be extended constantly past the endpoints.
* `phase_bound` and `phase_distance` derive and integrate the
  phase-speed estimate in §7 given the two differential identities
  and no zero on the segment. `wronskian_comparison` proves the
  comparison used for (21) from the two second-order equations
  and the stated sign hypotheses.
* `log_speed`, `odd_factor`, `two_terms` and `odd_bracket` check
  the speed algebra and the pair estimate in (19).
  `unweighted_difference` and `angle_slope` check the gap
  derivative and slope comparison in §5.
* The remaining lemmas check the crossing determinant, a sign
  obstruction, the transfer in (17), algebra in (13) and (22),
  the bounds for $\gamma$ and (11), the large-degree part of
  (23) and the comparison of the costs in §3.

The module takes the relevant hypotheses at each step. It does
not construct Jacobi polynomials, prove the quadrature formulas,
classify signs of optimizers, check all scalar estimates or
formalize Theorem 1 or its asymptotic corollary.

## Independent finite tests

Run [WeightedIntervalsChecks.py](WeightedIntervalsChecks.py) with
Python 3.12.10 and python-flint 0.9.0 (FLINT 3.6.0).

~~~text
python WeightedIntervalsChecks.py
python -O WeightedIntervalsChecks.py
~~~

The script solves rational moment systems for each orthogonal
polynomial. It obtains candidate roots from FLINT and checks
opposite signs on disjoint intervals exhausting the degree.
It uses 448-bit Arb arithmetic, integrating the moving intervals
via incomplete beta functions. Multiplying all areas by the
same probability normalization cancels in the comparisons.
The test for $A$ restores the density factor. The script
integrates the Lagrange basis directly and checks all moments
through the degree claimed for each sampled rule. A moment
check requires an interval containing zero with absolute upper
bound below $2^{-90}$. Signs and strict orderings use disjoint
enclosures. The scalar tables in (22) and (24) also have
rational checks.

Both runs gave identical output, including the following counts.

| Check | Count |
| --- | ---: |
| Pairs of degree parameter and dimension | 75 |
| Rational orthogonal polynomials | 110 |
| Root brackets | 11,880 |
| Positive quadrature rules | 1,731 |
| Monomial checks | 16,906 |
| Half gaps | 930 |
| Rightward comparisons (6) | 2,283 |
| Odd comparisons (7) | 2,405 |
| Simultaneous gaps (8) | 5,534 |

The parameters include noninteger $d$ on both sides of $2.7$,
the endpoint $2.7$, and values from $2.001$ to $250$.
These are consistency checks on finite data. No extrapolation
from the mesh is used in the proof.
