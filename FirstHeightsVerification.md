# Verification of the first zero height bounds

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstHeightsVerification.md)

[The paper](FirstHeights.md) contains the analytic argument. Its degree
bounds in §3 reduce to explicit rational inequalities. The exact
classification also uses finite arithmetic and interval enclosures.
The proof is unconditional in the usual analytic number theory sense.
No result from the Langlands or RH projects is needed.

## Local Lean proofs

The [module](FirstHeights.lean) was checked with Lean 4.34.1 and
[Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
Set `MATHLIB_ROOT` to the compiled checkout. From the repository root run

~~~powershell
& .\FirstPower\verify.ps1 -File (Resolve-Path .\FirstHeights.lean).Path
~~~

All 15 declarations compiled. The printed dependencies contain only
`propext`, `Classical.choice` and `Quot.sound`. This module uses the
external Mathlib checkout and has its own verification command. The
repository's default `lake build` checks separate targets.

| Declarations | Scope |
|---|---|
| `prime_square`, `partial_fractions`, `denominator_pos`, `real_part` | Three-point weights and the rational identity (5) in real coordinates |
| `below_ten`, `above_ten`, `below_six`, `above_six` | Signs outside both open intervals, including the reflected numerator on the unbounded region |
| `mass_ten`, `mass_six`, `poisson_pair` | Finite gamma sums, pole subtraction and pair bound |
| `dirichlet_prime`, `J_high`, `J_low`, `J_cap` | Cubic weight and three polynomial sign tests in §4 |

The analytic inputs, differentiation, infinite sums, grouping of zeros,
maximum principle, character computations, argument estimates and
conclusions of the theorems are outside the Lean module.

## Finite certificate

The [script](FirstHeightsChecks.py) was run with CPython 3.12.10,
python-flint 0.9.0 and FLINT 3.6.0. In a clean Python environment run

~~~text
python -m pip install python-flint==0.9.0
python FirstHeightsChecks.py
~~~

The script uses exact integer polynomials and rational fractions for
algebra, and real and complex balls at 112-bit working precision for
transcendental quantities. It uses [FLINT's Dirichlet character
routines](https://flintlib.org/doc/dirichlet.html) and
[Arb and Acb](https://flintlib.org/doc/acb_dirichlet.html) through
[python-flint](https://python-flint.readthedocs.io/). The numerical
certificate depends on these implementations, including the primitive
character test, Conrey numbering and interval special functions.

* `polynomial_signs` expands the three nontrivial two-variable sign
  tests and verifies the one-variable maximum-principle boundary test.
  The coefficient bounds cover full intervals. The resulting eight
  margins for the reflected height-six test are printed in §3.
  The lower bound for the reflected small-height numerator is
  4830729862552.
* `constants` checks the table in §3 and the gamma, tail, pole and
  conductor inequalities in §4. It also evaluates the separate comparison
  with the Bennett–Martin–O'Bryant–Rechnitzer bound in §7.
* `first_heights` verifies the three strict endpoint sign changes and
  the four upper bounds in (9). Decimal endpoints are parsed directly
  as balls. The phase uses analytic log gamma, with the principal
  logarithm applied to the $L$-value on the line of real part two.
* `small_conductors` enumerates all reduced labels for each modulus,
  filters for primitivity and checks the divisor identity for the counts.
  It evaluates the shared Hurwitz sums in §6. Every phase product tested
  must have imaginary part enclosing zero and real part separated from
  zero. The mathematical reason that the imaginary part vanishes is the
  functional equation.

The run returned exit status zero. Rounded ratios in conductor order
1, 3, 5, 4 were 0.4186445962, 1.7466959393, 1.8635031241, 1.6378801486.
The final lines were

~~~text
Primitive characters 11998
Sign witnesses [(-5, 2), (-4, 1), (-3, 12), (-2, 20), (2, 6705), (3, 4074), (4, 785), (5, 286), (6, 110)] exceptions [(3, 2), (4, 3), (5, 4)]
FirstHeightsChecks passed
~~~

## Additional checks and limitations

Two auxiliary runs served as diagnostics. The FLINT Hardy $Z$ routine
at 80 bits found the same three exceptions among 6077 representatives
modulo conjugation. A separate floating-point implementation extended
characters one cyclic quotient at a time on the unit groups, tested
primitivity by the kernels of reduction to each maximal proper divisor
of the modulus, and used Euler–Maclaurin summation and Stirling's
expansion. It reproduced every count in the witness table, all three
bracket signs and the four phase ratios to ten decimal places. These
exploratory runs are outside the certificate. The included script
recomputes the proof data without any cached zero tables.

The comparison in §7 draws on selected arXiv papers, the Odlyzko survey
and checks of OpenAlex, public GitHub material and Hexagon through
2026-12-31. Coverage is incomplete, including limits on GitHub code
search. Individual low zeros have been computed extensively. The
all-field conclusion follows from the uniform higher-degree argument
combined with the quadratic analysis.
