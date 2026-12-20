#!/usr/bin/env bash
# Plan 0.16, section 0: type-check the spike (the proofs) and compile what is
# marked COMPILE to Haskell with agda2hs, then check that Haskell with GHC.
# Usage: formal/spike/check.sh   (from anywhere; writes formal/spike/hs/)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$here/../.." && pwd)
get() { nix build --no-link --print-out-paths --inputs-from "$top" "nixpkgs#$1"; }
agda2hs=$(get haskellPackages.agda2hs)/bin/agda2hs
base=$(get agdaPackages.agda2hs-base)
cd "$here"
echo "$base/base.agda-lib" > _build.libraries
"$agda2hs" --library-file="$here/_build.libraries" -o hs Spike/Expr.agda
ghc -fno-code -Wall -Werror -ihs hs/Spike/Expr.hs
echo "spike: proofs checked, Haskell compiled"
