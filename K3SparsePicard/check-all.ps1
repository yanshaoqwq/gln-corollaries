param([string]$MathlibRoot = $env:MATHLIB_ROOT)
$ErrorActionPreference = 'Stop'
if (-not $MathlibRoot) { throw 'Supply -MathlibRoot or set MATHLIB_ROOT. See VERIFICATION.md.' }
$root = (Resolve-Path -LiteralPath $MathlibRoot).Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $run = @(& ./verify.ps1 -MathlibRoot $root)
    $run
    if ($run -match 'warning:|error:') { throw 'Unexpected Lean diagnostics' }
    $src = [IO.File]::ReadAllText((Join-Path $PSScriptRoot 'SparseWeyl.lean'))
    $theorems = [regex]::Matches($src, '(?m)^theorem (\w+)')
    if ($theorems.Count -ne 9) { throw 'Check the list of public theorems' }
    $commands = @($theorems | ForEach-Object { '#print axioms SparseWeyl.' + $_.Groups[1].Value })
    $checkFile = Join-Path ([IO.Path]::GetTempPath()) ('SparseWeylAxioms_' + [guid]::NewGuid().ToString('N') + '.lean')
    [IO.File]::WriteAllText($checkFile, ($src + [Environment]::NewLine + ($commands -join [Environment]::NewLine)), [Text.UTF8Encoding]::new($false))
    try {
        $report = @(& ./verify.ps1 -File $checkFile -MathlibRoot $root)
    } finally { Remove-Item -LiteralPath $checkFile -ErrorAction SilentlyContinue }
    $report
    if ($report -match 'sorryAx|warning:|error:') { throw 'Check the axiom report' }
    foreach ($theorem in $theorems) {
        $name = [regex]::Escape('SparseWeyl.' + $theorem.Groups[1].Value)
        $line = @($report -match "^'$name' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$")
        if ($line.Count -ne 1) { throw "Unexpected or missing axiom report for $name" }
    }
    node ./finite-checks.cjs
    if ($LASTEXITCODE -ne 0) { throw 'Finite checks failed' }
} finally { Pop-Location }
