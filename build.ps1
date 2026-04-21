$ErrorActionPreference = "Stop"

$projectRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$defaultElanHome = Join-Path $env:USERPROFILE ".elan"

if (-not $env:ELAN_HOME) {
    if (Test-Path (Join-Path $defaultElanHome "bin\lake.exe")) {
        $env:ELAN_HOME = $defaultElanHome
    } else {
        throw "Could not locate an ELAN_HOME. Set ELAN_HOME before running build.ps1."
    }
}

$lake = Join-Path $env:ELAN_HOME "bin\lake.exe"
if (-not (Test-Path $lake)) {
    throw "Could not find lake.exe under ELAN_HOME: $env:ELAN_HOME"
}

Push-Location $projectRoot
try {
    & $lake build
} finally {
    Pop-Location
}
