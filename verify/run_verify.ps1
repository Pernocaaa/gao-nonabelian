param(
    [switch]$SkipFresh,
    [string]$SafeVerifyDir = ""
)

$ErrorActionPreference = "Stop"

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$verifyDir = $PSScriptRoot

$toolchainBin = Join-Path $env:USERPROFILE ".elan\toolchains\leanprover--lean4---v4.36.0\bin"
if (Test-Path (Join-Path $toolchainBin "lean.exe")) {
    $lean = Join-Path $toolchainBin "lean.exe"
    $leanchecker = Join-Path $toolchainBin "leanchecker.exe"
} else {
    $lean = (Get-Command lean).Source
    $leanchecker = (Get-Command leanchecker).Source
}

$paths = @(
    $verifyDir,
    (Join-Path $repoRoot ".lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\mathlib\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\batteries\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\Qq\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\aesop\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\proofwidgets\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\importGraph\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\LeanSearchClient\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\plausible\.lake\build\lib\lean"),
    (Join-Path $repoRoot ".lake\packages\Cli\.lake\build\lib\lean")
)
if ($SafeVerifyDir -ne "") {
    $paths = @($SafeVerifyDir) + $paths
}
$env:LEAN_PATH = ($paths | Where-Object { Test-Path $_ }) -join ";"

Write-Output "=== 1. Compiling target and submission .olean files ==="
foreach ($name in @("target_standalone", "submission_standalone", "target_full", "submission_full")) {
    Write-Output "Compiling $name.lean..."
    cmd /c "`"$lean`" --root=`"$verifyDir`" -o `"$verifyDir\$name.olean`" `"$verifyDir\$name.lean`" 2>&1"
    if ($LASTEXITCODE -ne 0) { throw "Failed to compile $name.lean (exit $LASTEXITCODE)" }
}

Write-Output "`n=== 2. Running full-database axiom and safety audit ==="
cmd /c "`"$lean`" --run `"$verifyDir\audit_all_axioms.lean`" 2>&1"
if ($LASTEXITCODE -ne 0) { throw "audit_all_axioms.lean failed (exit $LASTEXITCODE)" }

Write-Output "`n=== 3. Running leanchecker kernel replay ==="
foreach ($mod in @("submission_standalone", "submission_full")) {
    Write-Output "leanchecker $mod..."
    cmd /c "`"$leanchecker`" `"$mod`" 2>&1"
    if ($LASTEXITCODE -ne 0) { throw "leanchecker $mod failed (exit $LASTEXITCODE)" }
}
if (-not $SkipFresh) {
    Write-Output "leanchecker --fresh submission_full (full transitive kernel replay)..."
    cmd /c "`"$leanchecker`" --fresh submission_full 2>&1"
    if ($LASTEXITCODE -ne 0) { throw "leanchecker --fresh submission_full failed (exit $LASTEXITCODE)" }
}

if ($SafeVerifyDir -ne "") {
    Write-Output "`n=== 4. Running SafeVerify ==="
    $svMain = Join-Path $SafeVerifyDir "Main.lean"
    if (-not (Test-Path $svMain)) { throw "SafeVerify Main.lean not found at $svMain" }
    Write-Output "SafeVerify Tier A (standalone Mathlib-only target)..."
    cmd /c "`"$lean`" --run `"$svMain`" --disallow-partial -v -s `"$verifyDir\standalone_report.json`" `"$verifyDir\target_standalone.olean`" `"$verifyDir\submission_standalone.olean`" 2>&1"
    if ($LASTEXITCODE -ne 0) { throw "SafeVerify Tier A failed (exit $LASTEXITCODE)" }
    Write-Output "SafeVerify Tier B (full 19-module target)..."
    cmd /c "`"$lean`" --run `"$svMain`" --disallow-partial -v -s `"$verifyDir\full_report.json`" `"$verifyDir\target_full.olean`" `"$verifyDir\submission_full.olean`" 2>&1"
    if ($LASTEXITCODE -ne 0) { throw "SafeVerify Tier B failed (exit $LASTEXITCODE)" }
}

Write-Output "`nAll selected verification checks passed."
