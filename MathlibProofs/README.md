# Optional proofs with Mathlib

The [default build](../README.md#reproduce-the-lean-proofs) is independent of Mathlib. These modules use Lean 4.34.1 and [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). They do not import the upstream arithmetic statements.

## Marked tower

[MarkedTower.lean](MarkedTower.lean) treats the group theory in [ClassTower, §2](../ClassTower.md#2-the-unramified-tower-with-prescribed-splitting). The point of the marks is to impose splitting without losing generators. In `MarkedTower.section_two`, the marks map trivially into a quotient of exponent two and order $2^{b-1}$. The bound on the 2-torsion in the supplied finite abelian group gives the complementary bound on elementary quotients. The marked quotient still needs exactly $b-1$ topological generators.

The hypotheses include $b\ge64$, at most $8b$ marks, the stated topological and finite quotient assumptions, the maps from the finite class group model, a bound on the size of its 2-torsion and a presentation with at most one more relation than generator. The proof counts the extra relations and applies a supplied Golod–Shafarevich criterion. It proves infinitude under these hypotheses. The separate result `ambient_levels` gives nested open subgroups normal in the ambient group. The arithmetic realization of the inputs, cofinality, field construction and automorphic conclusions require the written arguments.

## Prime windows

[PrimeSpectral.lean](PrimeSpectral.lean) treats the complex finite-dimensional calculation in [PrimeErasure](../PrimeErasure.md), §§3.3 and 6.4. It relates a minimum over unit vectors to spectral data and controls the gap using column bounds. For a supplied projected line the theorem `PrimeSpectral.Window.Projected.quadratic_estimate` gives (24). The hypotheses include quantitative control of the full window and of missing pairs on the same rows. The moment tests (12) alone are insufficient.

[PrimeSpectralBounds.lean](PrimeSpectralBounds.lean) derives the small-score estimates for this candidate, including (25) and the inequality in (4b). It also checks the complete-block case. Neither file supplies the arithmetic rows, proves the prime estimates, chooses a minimizing triple or proves the full inverse theorem.

## Reproduce the checks

Use an installation of the pinned Mathlib revision with its compiled dependencies. In the following Bash example, start in that Mathlib checkout and set `proofs` to the absolute path of this directory. The cache command is only needed if the compiled files are absent.

```bash
proofs=/absolute/path/to/gln-corollaries/MathlibProofs
lake exe cache get
export LEAN_PATH="$proofs:$(lake env printenv LEAN_PATH)"
cd "$proofs"
lean -j2 MarkedTower.lean
lean -j2 -o PrimeSpectral.olean PrimeSpectral.lean
lean -j2 PrimeSpectralBounds.lean
```

On Windows use a semicolon as the path separator. The first two modules can be checked independently. The last imports the compiled second module. Its final commands print the axiom dependencies of the eight corollaries.
