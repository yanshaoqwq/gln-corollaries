param([string]$MathlibRoot = $env:MATHLIB_ROOT)
$ErrorActionPreference = 'Stop'
if (-not $MathlibRoot) { throw 'Supply -MathlibRoot or set MATHLIB_ROOT. See VERIFICATION.md.' }
$root = (Resolve-Path -LiteralPath $MathlibRoot).Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $src = [IO.File]::ReadAllText((Join-Path $PSScriptRoot 'Powers.lean'))
    $theorems = [regex]::Matches($src, '(?m)^theorem (\w+)')
    if ($theorems.Count -ne 8) { throw 'Check the list of public theorems' }
    $commands = @($theorems | ForEach-Object { '#print axioms Powers.' + $_.Groups[1].Value })
    $tmp = Join-Path ([IO.Path]::GetTempPath()) ('PowersAxioms_' + [guid]::NewGuid().ToString('N') + '.lean')
    [IO.File]::WriteAllText($tmp, ($src + [Environment]::NewLine + ($commands -join [Environment]::NewLine)), [Text.UTF8Encoding]::new($false))
    try {
        $report = @(& ../verify.ps1 -File $tmp -MathlibRoot $root)
    } finally { Remove-Item -LiteralPath $tmp -ErrorAction SilentlyContinue }
    $report
    if ($report -match 'sorryAx|warning:|error:') { throw 'Unexpected Lean diagnostics or axiom report' }
    foreach ($theorem in $theorems) {
        $name = [regex]::Escape('Powers.' + $theorem.Groups[1].Value)
        $line = @($report -match "^'$name' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$")
        if ($line.Count -ne 1) { throw "Unexpected or missing axiom report for $name" }
    }
    node ./orbit.cjs
    if ($LASTEXITCODE -ne 0) { throw 'Orbit check failed' }
    node ./check.cjs
    if ($LASTEXITCODE -ne 0) { throw 'Finite checks failed' }
} finally { Pop-Location }
