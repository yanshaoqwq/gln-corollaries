param([string]$MathlibRoot = $env:MATHLIB_ROOT)
$ErrorActionPreference = 'Stop'
if (-not $MathlibRoot) { throw 'Supply -MathlibRoot or set MATHLIB_ROOT. See VERIFICATION.md.' }
$root = (Resolve-Path -LiteralPath $MathlibRoot).Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $src = [IO.File]::ReadAllText((Join-Path $PSScriptRoot 'Dimension27.lean'))
    $theorems = [regex]::Matches($src, '(?m)^theorem (\w+)')
    if ($theorems.Count -ne 9) { throw 'Check the list of public theorems' }
    $commands = @($theorems | ForEach-Object { '#print axioms Dimension27.' + $_.Groups[1].Value })
    $tmp = Join-Path ([IO.Path]::GetTempPath()) ('Dimension27Axioms_' + [guid]::NewGuid().ToString('N') + '.lean')
    [IO.File]::WriteAllText($tmp, ($src + [Environment]::NewLine + ($commands -join [Environment]::NewLine)), [Text.UTF8Encoding]::new($false))
    try {
        $report = @(& ../verify.ps1 -File $tmp -MathlibRoot $root)
    } finally { Remove-Item -LiteralPath $tmp -ErrorAction SilentlyContinue }
    $report
    if ($report -match 'sorryAx|warning:|error:') { throw 'Unexpected Lean diagnostics or axiom report' }
    foreach ($theorem in $theorems) {
        $name = [regex]::Escape('Dimension27.' + $theorem.Groups[1].Value)
        $line = @($report -match "^'$name' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$")
        if ($line.Count -ne 1) { throw "Unexpected or missing axiom report for $name" }
    }
    $exe = Join-Path ([IO.Path]::GetTempPath()) ('Dimension27_' + [guid]::NewGuid().ToString('N') + '.exe')
    try {
        g++ -std=c++17 -O3 -Wall -Wextra -pedantic ./classify.cpp -o $exe
        if ($LASTEXITCODE -ne 0) { throw 'C++ compilation failed' }
        & $exe
        if ($LASTEXITCODE -ne 0) { throw 'Direct enumeration failed' }
    } finally { Remove-Item -LiteralPath $exe -ErrorAction SilentlyContinue }
    node ./witnesses.cjs
    if ($LASTEXITCODE -ne 0) { throw 'Orbit check failed' }
    node ./height.cjs
    if ($LASTEXITCODE -ne 0) { throw 'Finite checks failed' }
} finally { Pop-Location }
