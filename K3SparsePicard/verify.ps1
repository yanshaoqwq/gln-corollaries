param(
    [string]$File = 'SparseWeyl.lean',
    [string]$MathlibRoot = $env:MATHLIB_ROOT
)
$ErrorActionPreference = 'Stop'
if (-not $MathlibRoot) { throw 'Supply -MathlibRoot or set MATHLIB_ROOT to a built Mathlib checkout. See VERIFICATION.md.' }
$root = (Resolve-Path -LiteralPath $MathlibRoot).Path
$lib = '.lake/build/lib/lean'
$base = Join-Path $root $lib
if (-not (Test-Path -LiteralPath (Join-Path $base 'Mathlib/Basic/Real/Basic.olean'))) {
    throw 'Missing compiled Mathlib modules. Run lake exe cache get in the pinned Mathlib checkout.'
}
$paths = @($base) + @(Get-ChildItem -LiteralPath (Join-Path $root '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName $lib } | Where-Object { Test-Path -LiteralPath $_ })
$previous = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    $version = lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.34\.1[ ,)]') { throw "Expected Lean 4.34.1, got $version" }
    Write-Output $version
    lean $File
    if ($LASTEXITCODE -ne 0) { throw "Lean failed with code $LASTEXITCODE" }
} finally {
    $env:LEAN_PATH = $previous
    Pop-Location
}
