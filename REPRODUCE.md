# Reproducing the checks

All contributions to these manuscripts and their accompanying original code were made by GPT-6.3 Astra. No human has reviewed the work. yanshao is listed as author in name only.

声明：均由gpt6.3astra贡献，未经人工审核，作者仅挂名。

The notes linked below describe the assumptions, commands, finite ranges and limitations of each check. A successful run only checks the items specified there.

## Environment

- Lean 4.34.1 with the compiled [Mathlib revision d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Point MATHLIB_ROOT at the root of that checkout. Its dependency caches must be built.
- CPython 3.12.10, python-flint 0.9.0 with FLINT 3.6.0 for the Python checks. Use a separate environment for the dependencies.
- Node.js 22.14.0 for the JavaScript checks. The dimension 27 enumeration also uses a C++17 compiler. The recorded build used GCC 10.3.0.
- The PowerShell drivers are supplied with each relevant paper. Use the linked notes for platform details and individual commands.

## Papers 01–05

From the archive root in PowerShell, with MATHLIB_ROOT set, each command below runs one paper’s checks.

~~~powershell
.\K3SparsePicard\check-all.ps1
.\RareRelations\check-all.ps1
.\FirstPower\check-all.ps1
.\FirstPower\AllDimensions\check-all.ps1
.\FirstPower\Dimension27\check-all.ps1
~~~

## Papers 06–14

For each paper use the Python command and Lean file in the table. The Lean driver accepts an absolute file path. For example, from the archive root run

~~~powershell
python NoncentralCompressionChecks.py
.\FirstPower\verify.ps1 -File (Resolve-Path .\NoncentralCompression.lean).Path
~~~

Keep DirichletCutoffs.csv next to its Python verifier. The checks of brackets, signs, tails and finite enumerations rely on the indicated software implementations. The Python mesh tests for the polynomial inequalities do not imply a theorem for every parameter.

| Paper | Verification note | Python entry point | Lean module |
|---|---|---|---|
| 01 | [Frobenius angles and Picard ranks](K3SparsePicard/VERIFICATION.md) | See driver above | [SparseWeyl.lean](K3SparsePicard/SparseWeyl.lean) |
| 02 | [Near relations among angles](RareRelations/VERIFICATION.md) | See driver above | [RareRelations.lean](RareRelations/RareRelations.lean) |
| 03 | [First exceptional powers](FirstPower/VERIFICATION.md) | See driver above | [FirstPower.lean](FirstPower/FirstPower.lean) |
| 04 | [Prime-power dimensions](FirstPower/AllDimensions/VERIFICATION.md) | See driver above | [Powers.lean](FirstPower/AllDimensions/Powers.lean) |
| 05 | [Tate polynomials in dimension 27](FirstPower/Dimension27/VERIFICATION.md) | See driver above | [Dimension27.lean](FirstPower/Dimension27/Dimension27.lean) |
| 06 | [First Dedekind zero heights](FirstHeightsVerification.md) | [FirstHeightsChecks.py](FirstHeightsChecks.py) | [FirstHeights.lean](FirstHeights.lean) |
| 07 | [Sharp conductor cutoffs](DirichletCutoffsVerification.md) | [DirichletCutoffsChecks.py](DirichletCutoffsChecks.py) | [DirichletCutoffs.lean](DirichletCutoffs.lean) |
| 08 | [Local minima on a sphere](SphericalCapsVerification.md) | [SphericalCapsChecks.py](SphericalCapsChecks.py) | [SphericalCaps.lean](SphericalCaps.lean) |
| 09 | [Ultraspherical weights](WeightedIntervalsVerification.md) | [WeightedIntervalsChecks.py](WeightedIntervalsChecks.py) | [WeightedIntervals.lean](WeightedIntervals.lean) |
| 10 | [Power weights and bandlimited functions](BesselLengthsVerification.md) | [BesselLengthsChecks.py](BesselLengthsChecks.py) | [BesselLengths.lean](BesselLengths.lean) |
| 11 | [Gaps in fifth moments](GammaFifthVerification.md) | [GammaFifthChecks.py](GammaFifthChecks.py) | [GammaFifth.lean](GammaFifth.lean) |
| 12 | [Central gamma compression](GammaCompressionVerification.md) | [GammaCompressionChecks.py](GammaCompressionChecks.py) | [GammaCompression.lean](GammaCompression.lean) |
| 13 | [Accuracy from noisy moments](GammaStabilityVerification.md) | [GammaStabilityChecks.py](GammaStabilityChecks.py) | [GammaStability.lean](GammaStability.lean) |
| 14 | [Noncentral gamma compression](NoncentralCompressionVerification.md) | [NoncentralCompressionChecks.py](NoncentralCompressionChecks.py) | [NoncentralCompression.lean](NoncentralCompression.lean) |

## File integrity

From the archive root on a system with GNU coreutils, run sha256sum -c SHA256SUMS. The checksums cover file contents after extracting the archive. A Git checkout with automatic line-ending conversion can change these bytes.
