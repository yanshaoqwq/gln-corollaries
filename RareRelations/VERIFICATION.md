# Verification and sources

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/RareRelations/VERIFICATION.md)

## Reproduction

This optional module uses Lean 4.34.1 and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Use a built checkout of that revision with its dependencies and compiled modules. Run `lake exe cache get` there if needed. The repository's base Lean build does not import this module.

From the repository root in PowerShell run

```powershell
$env:MATHLIB_ROOT = 'C:\path\to\mathlib4'
.\RareRelations\check-all.ps1
```

This compiles a temporary copy of the Lean source with appended axiom queries, checks the report for all eight public theorems and runs the Node tests. The temporary file is removed on exit. For the source alone run `.\RareRelations\verify.ps1` with the same environment variable. The tests alone use `node RareRelations/finite-checks.cjs` with Node 22.14.0 or later, with no npm packages.

On Bash from the built Mathlib checkout the two basic checks are

```bash
set -e
dir=/absolute/path/to/gln-corollaries/RareRelations
lake env lean "$dir/RareRelations.lean"
node "$dir/finite-checks.cjs"
```

## Formal coverage

The [Lean file](RareRelations.lean) was checked with the toolchain above. Each public theorem uses only `propext`, `Classical.choice` and `Quot.sound` among the axioms reported. Numbers refer to [the paper](PoissonRelations.md).

| Theorem | Statement covered |
|---|---|
| `shellExpansion` | Inequality (12) with a finite set of distinct hit indices. Indices can have repeated labels. |
| `telescopeTests` | Finite telescoping of the one-step comparisons. |
| `gridBound` | The count of eligible pairs given the injection into signed multiples with a fiber label. |
| `parallelMass` | The passage from the pair count and arc lengths to (9). |
| `lowEnergy` | The finite squared coefficient sum given the line, frequency and amplitude bounds in (14). |
| `divideHit` | The inequality for detecting a divisor at a weakly smaller height power. |
| `cappedVariation` | The factor two when converting tail errors in (23) to capped size errors. |
| `layerSum` | The finite grid summation identity underlying (10) and (22). |

The residue injection, analytic bounds on the Fourier coefficients, integrations, probabilistic comparison, geometry and prime transfer are written arguments. No Lean verification of (H), of the pinned upstream results or of a complete main theorem is claimed.

## Independent calculations

The [Node file](finite-checks.cjs) includes the following checks.

* For 14,134 inputs in ranks 1 to 3, direct scanning produced 306,127 raw hits. Every exponent, nearest integer and first sampled height matched reconstruction from primitive hits. Of the inputs, 11,478 had repeated hits from some primitive pair. These small rational grids include 298,313 exact hits. They deliberately exercise ties and repetitions.
* In 214 threshold cases the direct, increment and layer formulas for the mean agree to the specified floating-point tolerance.
* The parallel-strip test ran 10,496 parameter choices with integer arithmetic. There were 6,195 positive overlaps. It also tested wraparound.
* Direct finite trigonometric sums checked 9,375 Ramanujan coefficients and 48 low-frequency energy bounds.

A separate rank-one simulation uses deterministic pseudorandom rational points and the continued-fraction convergents, justified by Legendre's criterion. For the first 1,200 points at height 256 it checks the shortcut by scanning every exponent. Larger heights illustrate pre-asymptotic error. For example at height $2^{256}$ and $z=1/217$, 6,000 points gave a no-hit frequency 0.35583 compared with 0.36794 in the Poisson model, and a repeated-hit frequency 0.21617 compared with 0.22117. The simulation tests neither real K3 data nor hypothesis (H). No pass threshold is based on visual or statistical closeness.

## Literature search

The comparison in [§8](PoissonRelations.md#8-comparisons-and-references) used selected arXiv texts, Hexagon searches and a Zenodo manuscript. We checked the logarithmic separation assumptions in Björklund–Gorodnik and Das–Ghosh–Narasimhan, the primitive events and abstract marked Poisson theorem in Dolgopyat–Fayad–Liu, and the joint mark theorem in Aggarwal–Ghosh. GitHub code and repository searches included combinations of “Frobenius angles”, “Diophantine”, “multiplicative relations”, “Khintchine-Groshev” and “Poisson”. A partial text screen retrieved 14 of 25 selected public files, including this repository's earlier README. Some queries were rate limited, including OpenAlex requests. Neither the search nor these citations establish priority or certify preprints.
