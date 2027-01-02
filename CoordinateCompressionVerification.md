# Verification of the Gaussian coordinate and moment bounds

The [manuscript](CoordinateCompression.md) gives written proofs.
The Lean and Python files check different parts of the argument.
There are no arithmetic hypotheses. The work has had no human review.

## Scope and relation to previous work

* The closest result in this repository is [Noncentral compression,
  Theorem 1](NoncentralCompression.md). Its $N$ counts distinct
  scales and permits unbounded multiplicity. The two differential
  columns in (7) and the expansion at a central term in (8) have
  that precedent. Here an atom can move, but an occupied nonzero
  coordinate always contributes a full segment of shape $D$.
  The two-sided sign count controls multiplicities. For example,
  $N+1$ equal nonzero central scales count as one in the previous
  theorem and cannot be fitted through order $2N+2$ in $N$
  coordinates here. The [stability estimate](GammaStability.md)
  and the capped remainder calculation in the previous paper
  supply the cited total variation consequences.
* [Pang, Theorem 2.1](https://arxiv.org/abs/2609.05914v1) bounds
  Gaussian quadratic forms by a gamma difference at matched first
  three moments for tests with convex second derivative and growth
  conditions. [Fourth-order comparisons](GammaOrder.md) give
  sharp upper **and** lower laws in this repository for $k=2$,
  also with variable shapes above a floor. Its §§4–5 use the
  interpolation in the log mgf and the support argument for
  strictness. The new issue is existence of both prescriptions
  for all $k$, including a maximizer with a repeated scale as a
  possible competing pattern. For $k=3$ compare [Fifth moments](GammaFifth.md).
  Its gaps occur with a restriction to central terms and continuously
  variable shapes. The admissible classes differ.
* [Denuit, Lefèvre and Shaked, Theorem 3.2](https://files.ele-math.com/articles/mia-01-56.pdf)
  give the truncated moment characterization of higher convex orders.
  [Dette and Schorning, §2](https://arxiv.org/abs/1306.4872v1)
  discuss principal representations for Chebyshev systems. Classical
  moment spaces allow freely weighted point masses. Here the
  available weights include the segment contributions of (4),
  so their locations and their continuous parts must be chosen
  together. Compare also the [geometry of Vandermonde images](https://arxiv.org/abs/2303.09512v2).
  The coordinates here admit signed scales and adjustable linear
  terms. The closed ball conclusion is about this constrained set.
* [Ahmed et al., Appendix F, F12–F13](https://arxiv.org/abs/2612.44912v1)
  review chi-square surrogates and matching by gamma mixtures.
  Their discussion of Lindsay, Pilla and Basak also explains
  matching arbitrarily many moments. The present output is an
  independent sum. [Clark](https://arxiv.org/abs/2610.19233v2)
  uses quadrature for gamma approximations of Bessel exit times.
  The [spectral approximation project](https://github.com/satoof2/gaussian-quadratic-compression/blob/cedf3300821be2b1d54d004644dad2ae651b6283/docs/proof.md)
  permits free positive real weights for a joint problem.
  A [generalized chi-square implementation](https://github.com/Klump3n/Fast-Generalized-Chi-Square-Distribution-approximation/tree/8e1c0d1f5eb8958f6be7e46b7830355743590d15)
  describes a gamma base with Laguerre corrections for a semidefinite
  quadratic form. These are different fitting requirements.

The 2 January 2027 comparison covered the repository, the Ahmed
and Pang PDFs, GitHub repositories and selected arXiv, OpenAlex,
Crossref and Zenodo searches for Gaussian quadratic forms, moment
matching, gamma sums, convex order and moment spaces. A second pass
completed four GitHub code searches in TeX and Markdown and the
Crossref search for principal representations, canonical moments
and constrained moment spaces. The code searches included the pair
“Gaussian quadratic” and “moment matching”. Such a match can refer
to cancellation in a replacement argument, as in this
[Hilbert–Schmidt comparison](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/blob/7445bf2d307457c49155c388455cf236e612b22f/projects/hilbert-schmidt-size-of-chaos/manuscript/source/main.tex).
The fitting problem here constrains the dimension of the output
distribution. The searches are incomplete and imply no priority claim.

## Lean scope

Run with Lean 4.34.1 from the directory containing the file.

~~~
lean CoordinateCompression.lean
~~~

[CoordinateCompression.lean](CoordinateCompression.lean) imports
only Init. Each list is stored with the latest step first. A
nonzero interval sign goes in front of its atom when building the
reversed word. The slack is twice the down count minus the internal
change count and the negative indicator at the inner end. The
invariant also bounds the extra variation caused by an up atom in
a negative excursion. The join lemma controls the inner ends.

* `half`, `bound`, `sharp`, `boundary` and `balanced` prove the
  half-word invariant, the unmarked bound and equality restrictions,
  strictness off regular walks and strictness for balanced lists.
* `marked` proves (5) and the outer indicators of both halves.
  `orientation` gives the two extreme signs of the full word at
  equality, using the inner sign of the opposite half if one
  half is empty. The indicator of an empty word is zero.

The seven printed declarations use only propext, Classical.choice and
Quot.sound. Lean does not identify the words with analytic measures
or formalize the perturbation, separator, extremum, probability,
topology, general-shape or total variation arguments.

## Exact finite checks

Run [CoordinateCompressionChecks.py](CoordinateCompressionChecks.py)
with Python 3.12 and its standard library. It uses explicit exception
checks that also run under optimization.

~~~
python CoordinateCompressionChecks.py
python -O CoordinateCompressionChecks.py
~~~

Both executions gave the following output.

~~~
ordinary words with a split 757304 mark choices 1832868 sharp 67307
fractional single-scale obstruction words 8901
rational endpoint pairs 84 independent Gaussian moment pairs 42
sixth moment endpoints 194175/512 233055/512 width 1215/16
Peano kernel intervals 168 exact Bernstein coefficients 1708
resolvent coefficients 168
corrected order-two variations 224
all exact checks passed
~~~

The first loop checks all one-to-eight-step words with either
atom flag, both signs and every split. The second varies the
fractional part, rank and location of a single jump up to $N=9$.
All down atoms are included there since deletion cannot increase
variation. It checks (16) at two masses.

For $1\le N\le14$ take positive sites $(i/N)^p$ with $p=1,2,3$.
Assign alternating sites to the two lists with the largest on the
upper side. For $k=2N$ reflect each list about zero and include
zero according to the alternating rule. For $k=2N-1$ reflect and
exchange lists, omitting zero. Set the outermost masses to zero.
Solve the remaining rational linear system exactly at $D=1$.
Check positive unknown masses, matching and the first four
strict cumulant comparisons of the appropriate parity.

For $N\le7$ divide shape and masses by two. Compute moments through
order $k+8$ from the raw moments of independent standard normals,
expanding each uncentered quadratic, convolving and centering once
at the end. Recover cumulants recursively. A separate check starts
directly from the two lists in §1, bypassing the linear system,
and verifies the moments through six and the interval length.

For $N\le6$, $p=1,2$, integrate the Peano kernel on each interval
between consecutive sites, also cutting at zero. The Bernstein
degree is raised to $k+1$ to include the contribution of the
moving lower integration bound within the cell. Test all coefficients
for nonnegativity and check integrals against powers zero through
four by the beta integral against (9). For even $k$ and $N\le8$,
all three powers, compare seven coefficients after clearing the
denominator in (13) with direct polynomial integration.

Finally, for $1\le k\le14$ the variation tests choose rational
locations with a fixed seed, expand the parameter paths polynomially,
and solve for the second-order correction in the free variables.
The corrected coefficients are compared with (8) and the positive
split coefficient of §4. These are checks of derivatives at zero,
not a numerical continuation of an implicit branch. Finite checks
cannot prove existence, strictness at every strike or the classification
of all inputs.
