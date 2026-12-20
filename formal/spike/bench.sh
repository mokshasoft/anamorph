#!/usr/bin/env bash
# Plan 0.16, section 0: time the extracted value-width Expr beside the GADT.
# Runs check.sh (which writes hs/), then builds the benchmark twice: the
# extracted module as agda2hs writes it (lazy fields), and with StrictData
# (strict fields, as today's GADT has). Usage: bench.sh [trees depth rounds]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
"$here/check.sh"
cd "$here"
flags="-O2 -fno-full-laziness -fno-cse -rtsopts -ibench -ihs"
ghc $flags -outputdir _build/bench-lazy -o _build/bench-lazy bench/Main.hs >/dev/null
ghc $flags -XStrictData -outputdir _build/bench-strict -o _build/bench-strict bench/Main.hs >/dev/null
for v in lazy strict; do
  echo "== extracted module with $v fields"
  "_build/bench-$v" "$@" +RTS -s 2>&1 | grep -E "ms|trees|total memory|GC time"
done
