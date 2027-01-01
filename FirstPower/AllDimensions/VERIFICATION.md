# Verification of the results on first powers

**yanshao**  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.
>
> 声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

[Index](../../README.md) · [Original file](https://github.com/yanshaoqwq/gln-corollaries/blob/ef48c83e5b3dad2571b5dae44bd9b94374529312/FirstPower/AllDimensions/VERIFICATION.md)

## Reproduction

The [article](Powers.md) is a written proof. The optional checks use Node 22.14.0 with no external packages and Lean 4.34.1 with a built checkout of [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies. The module is outside the base repository Lean build. Cache the compiled modules in the checkout if necessary. From the repository root in PowerShell run

```powershell
.\FirstPower\AllDimensions\check-all.ps1 -MathlibRoot 'C:\path\to\mathlib4'
```

The driver appends axiom queries to a temporary file, uses the [parent Lean runner](../verify.ps1), deletes the temporary file and runs both Node checks. For separate runs from a Bash shell in the Mathlib checkout use

```bash
set -e
dir=/absolute/path/to/gln-corollaries/FirstPower/AllDimensions
lake env lean "$dir/Powers.lean"
node "$dir/orbit.cjs"
node "$dir/check.cjs"
```

## Formal scope

All eight theorems in [Powers.lean](Powers.lean) compiled without warnings. The axiom reports contained only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Checked content |
|---|---|
| rankGain | The numerical rank inequality in (5) given the mean-square bound. |
| factorialStep, batchCost | For successive decrements with the rank inequality, $(b!)^2\le(2d)^b\prod r_i^{r_i}$. Combined with $b\le d$ and the multinomial estimate, this gives the factorial control in (6). |
| liftDivisibility | In a domain, if the matrix is the identity modulo a nonzero element, divisibility of the output by a power of that element implies divisibility of the inputs, as applied after (13). |
| ternary | Height one, zero sum and the moment congruence force the zero list for $s=3$. |
| fiveTypes, firstType | All sixteen ordered nonzero pairs of steps modulo five give the three summaries in §6.3. The first occurs for $(1,1)$. |
| separation | Given the tail bounds in §6.3, the first row has smaller total cost than both competitors. |

The character argument, construction of the determinant, upper bound as a whole, Fourier decomposition, arithmetic and Hodge realization and main theorems are written mathematics. The Lean file does not verify those parts. The earlier binary construction and its checks are described [separately](../VERIFICATION.md).

## Independent finite calculations

[orbit.cjs](orbit.cjs) uses $S_6$ acting on ordered triples, twisted by sign. The stabilizer permutes the first three letters and acts by sign on the distinguished line. In the sign twist of the standard module the dimensions $(d,m,k,t,b)$ from §2 are $(5,3,2,1,2)$. Before the sign twist, the row flips the sign on triples ending in the sixth letter. On the stabilizer-fixed space its weighted sum is a nonzero multiple of projection to the line through $(1,1,1,1,1,-5)$, by averaging over the permutations fixing the sixth letter. The test extracts the determinant coefficient by inclusion-exclusion. Two transpositions give ranks $1+1$ and a three-cycle gives rank $2$. In both runs the coefficient at the identity is $-240$ and the relation annihilates all $720$ translates.

[check.cjs](check.cjs) verifies the finite fields by generator order, computes the Fourier sums from the sign assignment and checks the lists in both directions. A forward computation starts at (17). A backward computation starts at the terminal list and solves cyclic difference equations by walking around each cycle and enforcing sum zero. The latter requires no input of $A$. The runs agree entry by entry. All divisions are exact. The program checks the displayed numerical minima, including the two different values of $t_c/t$ at dimension $3125$. It uses all pairs (21) and checks the valuation formula separately at $s=3$.

For dimensions $243$ and $729$, the program builds every translate directly from the group law. Each of the eighteen proposed integral relations pairs to zero with every row, giving $4374$ and $13122$ zero dot products respectively. The relation arrays have rank $18$ modulo three and the sign matrices have ranks $225$ and $711$ modulo $101$. Together these give the exact ranks over the rationals. The general integral saturation argument is in §5.

In a second test, Fourier blocks are formed from the signs in splitting fields of prime order, with entry-by-entry checks on all nonlinear blocks. The modular ranks obtained by summing block ranks with multiplicity are as follows.

| $s,r$ | Modulus | $g$ and rank at $L=1$ | $g$ and rank at $L=s$ |
|---|---:|---:|---:|
| 3, 2 | 1009 | 243, 225 | 729, 711 |
| 3, 3 | 1009 | 2187, 2133 | 6561, 6507 |
| 5, 2 (both polynomials) | 3001 | 3125, 3025 | 15625, 15525 |
| 7, 2 | 1009 | 16807, 16513 | 117649, 117355 |

For $s=5,r=3$ the list checks also run, without the modular block check. One additional test records a drop in modular rank. For $X^2-X-3$ over $\mathbb F_5$ and $L=5$, the degree-$25$ blocks $(h,j)=(4,2),(4,3)$ each lose one rank modulo $101$ at the root $36$. The total modular rank becomes $15475$. A single modular rank is only a lower bound for the rational rank. Here the test modulo $3001$ gives the stronger lower bound and the written proof gives the characteristic-zero rank.

No number field, explicit equations of an abelian variety or algebraic cycles are computed in these checks.

## Comparison scope

We extended the [first comparison](../VERIFICATION.md) with searches on arXiv, Hexagon, Zenodo, Crossref and GitHub for self-powers, first exceptional Tate classes, sporadic cycles in the sense of White, degenerate CM types, finite detection, angle rank and equivariant forms of Siegel's lemma. We examined White §4, Xie's statement and further questions, the statements and introductory comparisons of Saller and Li, and the related sources in [§7](Powers.md#7-comparisons-and-sources). We also checked for overlap with the previous [product test](https://github.com/sapinedamo/Hodge-Tate/blob/64fe2c1528e24ad3d63648d8a47d372691970463/papers/09-finite-tests/main.tex). The searches located related detection and generation questions. We did not locate the same full-group estimate, prime-power asymptotics or separation of the two minima in the material inspected. OpenAlex and some GitHub requests were rate limited. This is a partial search and implies no priority claim.
