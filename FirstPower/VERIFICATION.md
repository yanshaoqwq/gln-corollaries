# Verification and source coverage

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstPower/VERIFICATION.md)

## Running the checks

Use Lean 4.34.1 with a built checkout of [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), its dependencies and compiled modules. Run `lake exe cache get` in that checkout if necessary. This optional file is separate from the repository's base Lean build. From the repository root in PowerShell run

```powershell
$env:MATHLIB_ROOT = 'C:\path\to\mathlib4'
.\FirstPower\check-all.ps1
```

The script checks a temporary copy with axiom queries appended, removes that copy and invokes the Node test. For the Lean source alone run `.\FirstPower\verify.ps1` with the same variable. The finite checks alone use `node FirstPower/check.cjs` with Node 22.14.0 and no npm dependencies.

Bash users can run the following from the Mathlib checkout.

```bash
set -e
dir=/absolute/path/to/gln-corollaries/FirstPower
lake env lean "$dir/FirstPower.lean"
node "$dir/check.cjs"
```

## Lean coverage

All eight named lemmas in [FirstPower.lean](FirstPower.lean) passed Lean with no warnings. The axiom queries reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Lemma | Checked implication in [the article](FirstPower.md) |
|---|---|
| liftDivisibility | Divisibility of a matrix output descends to its input when the matrix is the identity modulo two, as in (10) after row permutation. |
| inversion | Orthogonality of the columns gives the inversion identity used in (10). |
| oneShift | One nonzero row gives the absolute sum bound for each shift. |
| weightBound | Summing over shifts gives the lower bound on total weight in (9). |
| heightBound | A uniform coefficient bound controls a chosen entry in (9). |
| evenEarlier | The parity inference for a nonzero diagonal entry in (12). |
| chainBound | The iterated inequality in (13) under the one-step bounds. |
| noSecondZero | A mixed sign sum cannot cancel a coefficient of twice the size of the set or larger. Section 6.1 uses the quantitative version obtained by applying the strict bound on each of two disjoint affine bases with the trivial bound on the remainder. |

The reduction from classes to sign equations, the upper bounds using Sylow subgroups, CM types, field realization, the matrix model, the recursive sign construction and the final theorems are written mathematics. The Lean module does not certify those steps.

## Exact finite checks

[check.cjs](check.cjs) ran successfully. In the examples it checks the finite-field order and signs, computes the primitive kernel by the recurrence, and computes it independently with integer determinants of the matrix rebuilt from the group coefficients. It checks the coefficient height and minimum codimension against the table, including primitivity and the one odd entry. For each example it tests every proposed relation basis vector by direct dot products with every signed translate up to overall sign. It also reduces the full translate matrix modulo 101. The modular ranks are 56, 240 and 992. These give lower bounds over the rationals while the independent relations give the opposite inequalities.

| Dimension | First power | First codimension |
|---:|---:|---:|
| 64 | 4 | 36 |
| 256 | 4096 | 58792 |
| 1024 | 288230376151711744 | 5353251950733595280 |

For the twelve-bit base of §6.1 the computed first power has 10490 decimal digits and the minimum codimension has 10493. The base and successive lifts through eighteen bits pass the Walsh checks. The sum of base-two logarithms in the test uses floating point as a diagnostic. The proof of (14) uses a deterministic inequality. The tests construct no number field or abelian variety, and require no statistical sampling.

## Comparison search

The comparison covered selected arXiv, Hexagon, Zenodo, Crossref and GitHub results for exceptional and exotic Tate classes, self-products, angle rank, CM types, sporadic cycles, powers and Frobenius relations. We inspected [Frengley's repository](https://github.com/SamFrengley/exceptional-tate-classes/tree/ef471bd2b08ddda6086b05f9465624fcc3d932f5) documentation and selected [Pineda Montoya sources](https://github.com/sapinedamo/Hodge-Tate/tree/64fe2c1528e24ad3d63648d8a47d372691970463/papers), together with the works discussed in §7. In particular White, p. 130, gives the bounded-coefficient interpretation on powers. We did not identify the same extremal estimates or construction in the material inspected. Some requests to OpenAlex, arXiv and GitHub were rate limited and some file requests failed. This is a limited comparison with no claim to priority.
