# Excess Picard ranks and prescribed Frobenius angles

For two quartic K3 surfaces of geometric Picard number one studied by Costa and Tschinkel, the [paper](SparsePicard.md) bounds the fraction of good reductions of rank greater than two by $O_X(B^{-1/40}(\log(2B))^{1/20})$ under the analytic hypothesis (H) of §2.

The [short report](REPORT.md) gives the assumptions, comparison and limitations. Section 4.2 of the paper computes local constants, including repeated angles and endpoint effects. Section 5 treats a compact group extremal problem independent of (H).

The [Lean file](SparseWeyl.lean) checks selected finite inequalities with Mathlib. The [numerical tests](finite-checks.cjs) run with Node.js alone. See [verification instructions](VERIFICATION.md) for the pinned revision, commands, coverage and literature search.
