$ErrorActionPreference = 'Stop'

Push-Location (Join-Path $PSScriptRoot '..')
try {
    $files = @(Get-Item DistanceLaplacianBrouwer.lean) +
        @(Get-ChildItem DistanceLaplacianBrouwer -Recurse -Filter '*.lean' -File)
    foreach ($file in $files) {
        # Lean has nested block comments. Skip them, line comments, and string literals.
        $commentsAndStrings = '/-(?:(?<nested>/-)|(?<-nested>-/)|(?!/-|-/)[\s\S])*(?(nested)(?!))-/|--[^\r\n]*|"(?:\\.|[^"\\])*"'
        $source = Get-Content -Raw -LiteralPath $file.FullName
        $code = [regex]::Replace($source, $commentsAndStrings, ' ')
        if ($code -cmatch '\b(?:sorryAx|sorry|admit|axiom)\b') {
            throw "$($file.Name): forbidden Lean token '$($Matches[0])'"
        }
    }

    $auditFile = 'DistanceLaplacianBrouwer/Audit.lean'
    $expected = @(Select-String -Path $auditFile -Pattern '^#print axioms (\S+)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value })
    $report = @(lake env lean $auditFile)
    $auditExit = $LASTEXITCODE
    $report | Write-Output
    if ($auditExit -ne 0) { throw "Lean axiom audit exited with status $auditExit." }

    $results = [regex]::Matches(($report -join "`n"),
        "'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    if ($results.Count -ne $expected.Count -or $expected.Count -eq 0) {
        throw 'The axiom report does not cover every declaration in Audit.lean.'
    }
    $allowed = 'propext', 'Classical.choice', 'Quot.sound'
    for ($i = 0; $i -lt $results.Count; $i++) {
        if ($results[$i].Groups[1].Value -cne $expected[$i]) {
            throw "Unexpected audit declaration at index $i."
        }
        foreach ($axiom in ($results[$i].Groups[2].Value -split '\s*,\s*')) {
            if ($axiom -and $axiom -cnotin $allowed) {
                throw "Unexpected axiom '$axiom' in $($expected[$i])."
            }
        }
    }
}
finally {
    Pop-Location
}
