#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# formal/check.sh: the proofs (plan 0.16). Each root module below is checked
# by agda2hs, which type-checks it (the proofs) and writes what is marked
# COMPILE as Haskell into hs/ beside its library; GHC then checks that
# Haskell with -Wall -Werror. Run in the flake's shell (nix develop), which
# sets ANAMORPH_AGDA_LIBS (the standard library, agda2hs's base); the flake's
# check "formal" runs it too. ./build.sh fast and the full gate run it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
libs=${ANAMORPH_AGDA_LIBS:?"run in the flake's shell (nix develop): ANAMORPH_AGDA_LIBS is not set"}

# LIBRARY-DIR ROOT-MODULE-FILE: one per root; each library's modules hang off them.
roots=(
  ". Everything.agda"
  "spike Spike/Expr.agda"
)

# No escape from the proofs: --safe refuses COMPILE pragmas, so the modules
# that are extracted (and what imports them) cannot use it; this refuses
# what --safe would. (The spike is a measurement, not a proof: not checked.)
escapes='postulate|TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|INJECTIVE|type-in-type|allow-unsolved|cubical|rewriting|BUILTIN REWRITE|primTrustMe|sized-types|guardedness|with-K|omega-in-omega|\\bunsafe'
if found=$(cd "$here" && grep -rnE "$escapes" --include='*.agda' --include='*.agda-lib' Anamorph Everything.agda anamorph.agda-lib); then
  echo "$found"; echo "formal: an escape from the proofs (above) FAILED"; exit 1
fi

for r in "${roots[@]}"; do
  read -r lib file <<< "$r"
  ( cd "$here/$lib" && agda2hs --library-file="$libs" -o hs "$file" > _build.log 2>&1 ) \
    || { cat "$here/$lib/_build.log"; echo "formal: $lib/$file FAILED"; exit 1; }
  hs="$here/$lib/hs"
  n=$(find "$hs" -name '*.hs' 2> /dev/null | wc -l)
  if [ "$n" -gt 0 ]; then
    ( cd "$hs" && find . -name '*.hs' -print0 | xargs -0 ghc -fno-code -Wall -Werror -i. > /dev/null ) \
      || { echo "formal: the Haskell of $lib/$file FAILED"; exit 1; }
  fi
  echo "formal: $lib/$file: proofs checked, $n Haskell module(s) compiled"
done
