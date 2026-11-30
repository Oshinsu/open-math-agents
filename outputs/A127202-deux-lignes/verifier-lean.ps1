param(
    [string[]]$Modules = @(
        'SuiteQuet', 'ControleBlocs', 'ControleRetard', 'DeuxLignes',
        'PremiersQuet', 'RangQuet', 'ExcursionsQuet', 'DistributionQuet',
        'CribleQuet', 'CroissanceQuet', 'IntervalleQuet', 'PontBlocs',
        'RetardGlobal', 'PontRangs', 'LimitesPremiers', 'FenetresQuet',
        'CertificatDeuxLignes'
    ),
    [switch]$Fresh,
    [string]$PntRoot
)
$ErrorActionPreference = 'Stop'
$workspace = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$work = Join-Path $workspace 'work'
if (!$PntRoot) { $PntRoot = Join-Path $work 'quet-analytic' }
$PntRoot = (Resolve-Path $PntRoot).Path
$cacheName = if ($Fresh) {
    'verification-deux-lignes-fresh-' + [guid]::NewGuid().ToString('N')
} else {
    'verification-deux-lignes'
}
$cache = New-Item -ItemType Directory -Force (Join-Path $work $cacheName)
$leanBin = Join-Path $work 'lean-4.33.1-windows/bin'
$mathlib = Join-Path $work 'mathlib-lts'
$libraries = @($cache.FullName)
if (!$Fresh) { $libraries += Join-Path $work 'ltsmodules' }
$libraries += @( (Join-Path $PntRoot 'lib'), (Join-Path $mathlib '.lake/build/lib/lean') )
foreach ($package in Get-ChildItem (Join-Path $mathlib '.lake/packages') -Directory) {
    $libraries += Join-Path $package.FullName '.lake/build/lib/lean'
}
$lean = Join-Path $leanBin 'lean.exe'
$savedLeanPath = $env:LEAN_PATH
$savedPath = $env:PATH
$savedThreads = $env:LEAN_NUM_THREADS
$env:LEAN_PATH = $libraries -join ';'
$env:PATH = "$leanBin;$savedPath"
$env:LEAN_NUM_THREADS = '4'

function Invoke-LeanModule {
    param([string]$Name, [string]$Source, [switch]$Statement)
    $relative = $Name.Replace('.', '/')
    Copy-Item -LiteralPath $Source -Destination "$relative.lean"
    Write-Output "Lean $Name"
    $options = @()
    if (!$Statement) { $options += '-DwarningAsError=true' }
    $messages = & $lean @options -o "$relative.olean" "$relative.lean" 2>&1
    $code = $LASTEXITCODE
    $messages | ForEach-Object { Write-Output "$_" }
    if ($code -ne 0) { throw "Lean a rejeté $Name" }
    if ($Name -eq 'CertificatDeuxLignes') {
        $standard = @('propext', 'Classical.choice', 'Quot.sound')
        foreach ($theorem in @('deux_lignes_A127202', 'asymptotique_explicite', 'critere_branche_haute')) {
            $pattern = "^'Quet\.$theorem' depends on axioms: \[(.*)\]$"
            $line = @($messages | Where-Object { "$_" -match $pattern })
            if ($line.Count -ne 1) { throw "Rapport #print axioms absent pour $theorem." }
            $null = "$($line[0])" -match $pattern
            $unexpected = @($Matches[1] -split ', ' | Where-Object { $_ -notin $standard })
            if ($unexpected.Count) { throw "Axiomes inattendus pour ${theorem} : $unexpected" }
        }
    }
}

Write-Output "Cache Lean $($cache.FullName)"
$timer = [Diagnostics.Stopwatch]::StartNew()
Push-Location $cache.FullName
try {
    if ($Fresh) {
        # The official statement contains an admitted supporting theorem. The final
        # axiom report verifies that the certificate does not depend on it.
        $null = New-Item -ItemType Directory 'OMAStatements'
        $statement = Join-Path $work 'ltsmodules/OMAStatements/S_oeis_a127202.lean'
        Invoke-LeanModule 'OMAStatements.S_oeis_a127202' $statement -Statement
        Invoke-LeanModule 'PublishedPNT' (Join-Path $PntRoot 'PublishedPNT.lean')
    }
    $positiveSource = Join-Path $workspace 'outputs/oeis-a127202.lean'
    if (!(Test-Path 'PositiviteQuet.olean') -or !(Test-Path 'PositiviteQuet.lean') -or
        (Get-FileHash $positiveSource).Hash -ne (Get-FileHash 'PositiviteQuet.lean').Hash) {
        Invoke-LeanModule 'PositiviteQuet' $positiveSource
    }
    foreach ($module in $Modules) {
        Invoke-LeanModule $module (Join-Path $PSScriptRoot "$module.lean")
    }
} finally {
    $timer.Stop()
    Write-Output ("Durée {0:hh\:mm\:ss}" -f $timer.Elapsed)
    Pop-Location
    $env:PATH = $savedPath
    $env:LEAN_PATH = $savedLeanPath
    $env:LEAN_NUM_THREADS = $savedThreads
}
