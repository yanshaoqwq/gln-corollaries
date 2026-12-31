# Verification record

This record separates the written analytic argument from the finite checks.
The theorem in `StripZeros.md` is a written proof using the standard analytic
properties of the completed Dedekind zeta function and the non-negativity of
its prime-ideal von Mangoldt coefficients. The Lean file checks selected
finite algebraic steps. It does not formalize analytic continuation,
Hadamard factorization, the explicit formula, or the zero-counting theorem.

## Lean

The file was checked with Lean 4.34.1 and the pinned Mathlib checkout
`d13f23b`. The command was run with `MATHLIB_ROOT` set to the local checkout.

```powershell
& "path\to\FirstPower\verify.ps1" -File "path\to\StripZeros.lean"
```

The compilation completed successfully. It emitted one linter warning about
using `<;>` where `;` would suffice. The printed axiom lists for all twelve
declarations contain only `propext`, `Classical.choice`, and `Quot.sound`.
There is no `sorryAx` dependency. The declarations cover non-negative power
coefficients, the vanishing of low powers, composition positivity, block
monotonicity, the taper identity, phase and cosine bounds, damping, the
Cauchy-tail estimate, central transfer, discriminant recovery, and the final
count rearrangement.

## Independent JavaScript checks

Run with Node.js 22 or newer from this directory.

```text
node StripZerosChecks.cjs
StripZerosChecks passed: constants, strip map, taper identity, remainder kernel, and denominator margins
```

The script uses an independent complex-number implementation. It checks the
closed form for `1/(1-r)`, the damping inequality at several values of `T`,
the disk-to-strip map and its real-axis interpolation, the exact finite taper
identity at unrelated complex points, the scalar remainder kernel, and the
`T/4` denominator margin used for the error terms. The checks use deterministic
sample points and are numerical sanity checks, rather than a proof of the
analytic estimates.

## Analytic audit

The sign in (7) was checked directly. Since
`F=L-sum_{|gamma|<T}(s-rho)^(-1)`, applying `-1/2` times the second
derivative makes the removed-zero terms positive. Thus the gamma, prime,
pole, and removed-zero terms in (7) equal `H`, while the Hadamard side retains
the zeros with `|gamma| >= T`. The phase bound is applied only to the zeros
with `|gamma| <= h`, and the middle zeros are counted by `N_K((h,T))`.
The integral identity in (13) follows from `F''=-2H` and `F(c)=0`.

The numerical constants were checked independently in the script and by
re-running the Lean rearrangement. No Riemann hypothesis, extended Riemann
hypothesis, automorphy statement, or upstream theorem with a `sorry` proof is
used in the written argument.

## Literature comparison and limitations

The comparison section records Odlyzko's Open Problem 6.2, the unconditional
fixed-height result of Trudgian and Zuniga Alterman, Zhao's gap bounds, and
Kala's ERH result. The accompanying search checked selected arXiv, OpenAlex,
Crossref, DataCite, Hexagon, and public GitHub material through
2026-12-31. It did not exhaust the literature and makes no claim of priority.
One DataCite record was compared only through its abstract because the direct
Zenodo page returned 403. Any later publication should update this search.
