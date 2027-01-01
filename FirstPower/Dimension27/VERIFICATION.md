# Verification of the dimension 27 classification

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstPower/Dimension27/VERIFICATION.md)

The [article](Dimension27.md) includes a computer-assisted proof. Lemmas 4 and 5 and the example table use exact finite calculations. The group reduction and arithmetic inputs are written mathematics. The Lean file covers selected identities and bounds.

## Reproduction

We ran the checks on 31 December 2026 using GCC 10.3.0 with C++17, Node 22.14.0 without external packages, Lean 4.34.1 and compiled [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). From the repository root in PowerShell use

~~~powershell
.\FirstPower\Dimension27\check-all.ps1 -MathlibRoot 'C:\path\to\mathlib4'
~~~

This runs the [parent Lean runner](../verify.ps1) with axiom queries and executes all three checks. It uses temporary files for the executable and the Lean queries. In a Bash shell from this directory the individual calculations can also be run as follows.

~~~bash
set -e
g++ -std=c++17 -O3 -Wall -Wextra -pedantic classify.cpp -o /tmp/classify27
/tmp/classify27
node witnesses.cjs
node height.cjs
file="$PWD/Dimension27.lean"
(cd "$MATHLIB_ROOT" && lake env lean "$file")
~~~

## Exact results

- [classify.cpp](classify.cpp) visited 921,896,366 assignments. For the profiles in Lemma 4 in table order it returned 216, 648, 108, 108 for the exponent-three group and 81, 189, 0, 27 for the exponent-nine group. The check of (7) counted 12,096 zero matrices, 27,216 of rank one and none of rank two. The scan uses a 64-bit total and integer Eisenstein coordinates. Each ternary evaluation has modulus at most two, so matrix entries have modulus at most six and the products for minors and row keys at most 36.
- [height.cjs](height.cjs) used the inverse transform and a separate height argument. It tested 893,457 pairs with 7,977 primitive lines per group and confirmed each entry of Lemma 4. The additional 30,312 and 31,392 options with only six constant-on-triples relations are counts inside the height cutoff only. All coordinate operations are on small integers. Division by three is tested for integrality.
- [witnesses.cjs](witnesses.cjs) used integer elimination with arbitrary precision and checked the 13 group-specific examples, including the two from Xie. It verified 432 automorphisms, 216 distinct images and 182 compatible signs for the seed in Lemma 5. Their translate ranks were 1, 3, 7, 9, 13 with multiplicities 2, 18, 36, 72, 54. This calculation uses no Fourier matrices.

## Formal scope

[Dimension27.lean](Dimension27.lean) compiled without warnings. The nine axiom queries reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Theorems | Content |
|---|---|
| `normMul`, `fibreIdentity`, `fibreBound` | Multiplicativity, a sum-of-squares identity and the ternary fibre bound |
| `parseval`, `twoTerms` | Three-point Parseval and the obstruction to constant modulus with two nonzero frequencies |
| `smallNorm`, `threeTerms` | Unit orbits below norm seven and the resulting three-entry budget given the ordering and nonassociation constraints |
| `coordinateBox`, `heightBound` | Coordinate bounds and the final inequality in (6) given its product and lower bounds |

These results do not formalize the full classification, the enumeration programs, the CM descent or the realization theorem.

## Comparison

[Xie, Theorems 1.1–1.2 and p. 56](https://doi.org/10.5281/zenodo.25686142) gives the maximum, congruences and the two examples cited in the paper, and asks for the remaining polynomials. [White, Lemma 3 and Theorem 3](https://www.numdam.org/item/CM_1993__88_2_123_0.pdf) presents the abelian character argument. [Arango-Piñeros, Frengley and Vemulapalli](https://arxiv.org/abs/2505.09589) study the Galois and slope criterion. [Earlier work here](../AllDimensions/Powers.md) concerns detection on self-powers.

Searches on 31 December 2026 checked the repository and public results from Zenodo, arXiv, Crossref, Hexagon and GitHub for the exact title, record number and combinations of “exceptional Tate classes”, “dimension 27”, “angle rank”, “codimension” and “generating polynomial”. We did not locate another classification in the results reviewed. Some GitHub queries were blocked and OpenAlex was rate limited. This is a bounded comparison, with no claim of priority or independent verification of the cited preprints.
