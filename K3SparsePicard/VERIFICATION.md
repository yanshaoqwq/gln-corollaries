# Verification and public sources

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/K3SparsePicard/VERIFICATION.md)

## Reproduce the checks

The repository's default Lake project uses Lean alone. This optional proof uses Lean 4.34.1 and the [same pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) as [MathlibProofs](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/MathlibProofs/README.md). Use a checkout of that revision with compiled dependencies. Run `lake exe cache get` there if needed. The PowerShell commands below start in the root of gln-corollaries.

```powershell
$env:MATHLIB_ROOT = 'C:\path\to\mathlib4'
.\K3SparsePicard\check-all.ps1
```

The script runs the Lean file, checks all nine public theorems against an axiom allowlist, then runs Node.js. It writes a temporary copy for the axiom queries and removes that copy on exit. For the proofs alone use `.\K3SparsePicard\verify.ps1` with the same environment. For the finite examples alone run `node K3SparsePicard/finite-checks.cjs` with Node.js 22.14.0 or later. No npm packages are required.

On a Bash system, start in the built Mathlib checkout with the correct toolchain.

```bash
set -e
dir=/absolute/path/to/gln-corollaries/K3SparsePicard
lake env lean "$dir/SparseWeyl.lean"
node "$dir/finite-checks.cjs"
```

## What was checked

[SparseWeyl.lean](SparseWeyl.lean) checks the finite product, gap, sublevel counting and frequency splitting arguments listed in [§8](SparsePicard.md#8-relation-to-previous-results-and-verification). Its nine public theorems use only `propext`, `Classical.choice` and `Quot.sound` among the axioms reported by Lean. The compact group integrals, separation argument, analytic estimates, K3 geometry and application of hypothesis (H) are written mathematics.

[finite-checks.cjs](finite-checks.cjs) checks the following.

* A degree filter for SO(21) leaves 41 possible orders with largest order 66. Exactly one additional torsion pair restricts the orders to 1, 2, 3, 4 and 6 by rationality. The larger list is needed for the upper bound.
* Integer tests cover 352,705 sorted gap vectors, 76 Weyl polynomials with 3,663 dominant coefficients and 494 marginal characters with 304 nonzero modes.
* Numerical quadrature checks folded Haar mass in SO(3) and SO(5), including five fixed pairs and 120 moving pairs. For $(0,0),(\pi,\pi),(0,\pi),(\pi/2,\pi/2),(\pi/3,2\pi/3)$ the powers are $10,6,4,4,2$ and the constants times $\pi^2$ are $1/525,16/45,16/3,16/3,12$. The folded square is partitioned at the interval ends to count overlaps once.
* The derivative and moment determinants in §4.2 are checked for the five quartic constants and the five SO(5) pairs. Ten SO(7) configurations are compared to integration of the Weyl product, including triple collisions at zero, at an interior point and at $\pi$. For two targets around $\pi/2$ in SO(5), nine offsets and three radii test the overlap polynomial and linear correction, including both sides of $z=2$.

These are finite consistency tests. The quadrature has no rigorous error enclosure and uses no arithmetic prime data.

## Literature screening

The direct comparison is [Pham, Theorem 1.4(b), (1.6)](https://hexagonmath.org/pdf/2612.09323v2). The interval discrepancy dimension power has a precedent for connected abelian varieties in [Amri, Theorem 4.1](https://arxiv.org/abs/2610.36464v2). See [§8 and the references](SparsePicard.md#8-relation-to-previous-results-and-verification) for qualifications and the pinned GitHub texts of Pham and OmoriRay.

The search included three batches of 11 queries across arXiv, Hexagon, Zenodo, OpenAlex, Crossref and GitHub code, an additional 115 Hexagon titles and 46 GitHub repository READMEs. Coverage varied by service. Two OpenAlex requests failed on retry, and some code searches hit the 100-row cap. The search was selective and does not establish priority. The [pinned GL input](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) is identified in §2. Comparing source revisions does not verify the upstream proofs.
