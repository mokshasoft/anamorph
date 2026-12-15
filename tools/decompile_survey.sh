#!/bin/bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# Decompile every call target found in a listing and report the remaining
# holes: which instructions are still /* TODO */ (most frequent first),
# plus totals for TODOs, output lines, gotos and loops. Use it to decide
# which semantics to add next in the ISA's Sem module.
#
#   tools/decompile_survey.sh <isa> <image.bin> <base> <listing.asm> [outdir] [top-N]
#
#   C28x:   listing from `anamorph disasm`; call targets from "LCR C=0x...".
#   Thumb2: listing from `anamorph disasm` (correct --base!); targets from "bl #0x...".
#
# Run from the disasm/ directory (needs `cabal build` done).
set -uo pipefail
isa=$1; bin=$2; base=$3; asm=$4; out=${5:-$(mktemp -d)}; top=${6:-30}
exe=$(cabal list-bin anamorph --offline)
mkdir -p "$out"
case $isa in
  C28x)   targets() { grep -o 'LCR C=0x[0-9a-f]*' "$asm" | sed 's/LCR C=//'; } ;;
  Thumb2) targets() { grep -o ' bl #0x[0-9a-f]*' "$asm" | sed 's/ bl #//'; } ;;
  *) echo "unknown isa $isa" >&2; exit 1 ;;
esac
# one process for all targets: the whole-image analysis is shared
"$exe" decompile "$isa" "$bin" --base "$base" --out "$out" $(targets | sort -u | sed 's/^/--func /') || echo "FAILED" >&2
n=$(ls "$out" | wc -l)
cat "$out"/*.c | grep -o 'TODO: .*\*/' | sed 's/ \*\/$//; s/ \[.*//' |
  sort | uniq -c | sort -rn | head -"$top"
echo "functions: $n  TODO: $(cat "$out"/*.c | grep -c TODO || true)" \
     " lines: $(cat "$out"/*.c | wc -l)  gotos: $(cat "$out"/*.c | grep -c goto || true)" \
     " loops: $(cat "$out"/*.c | grep -c -E '^ *(do \{|while \(|for \()' || true)"
echo "output in $out"
