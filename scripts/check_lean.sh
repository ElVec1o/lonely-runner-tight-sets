#!/bin/bash
# Compile the three Lean modules and the restricted axiom audit with raw `lean`, one process at a time.
# Requires: Lean v4.30.0 (see lean/lean-toolchain) and a Mathlib v4.30.0 checkout with built oleans.
# usage: scripts/check_lean.sh /path/to/mathlib-project   (a Lake project whose .lake/packages holds Mathlib etc.)
# Do NOT run a bare `lake build` if memory is tight: one Lean process of the archive project was measured at 4 to 10 GB.
# The order below is derived from the import lines: LonelyNP, then LonelyNPWindow (imports LonelyNP), then
# LonelyNPSearch (imports LonelyNPWindow); AxiomAudit imports all three.
set -eu
PROJ="${1:?path to a Lake project with Mathlib built in .lake/packages}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/out/oleans"; mkdir -p "$OUT/LRSpectrumFull"
LP="$OUT"; for p in "$PROJ"/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
export LEAN_PATH="$LP"
cd "$ROOT/lean"
ORDER="LonelyNP LonelyNPWindow LonelyNPSearch"
for F in $ORDER; do
  echo "== LRSpectrumFull/$F"; lean --root=. -o "$OUT/LRSpectrumFull/$F.olean" "LRSpectrumFull/$F.lean"
done
echo "== AxiomAudit (fails to compile if any theorem uses a non-standard axiom)"
lean --root=. -o "$OUT/LRSpectrumFull/AxiomAudit.olean" LRSpectrumFull/AxiomAudit.lean
