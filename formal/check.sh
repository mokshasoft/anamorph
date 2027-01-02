#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# formal/check.sh: the proofs. Each root module below is checked
# by agda2hs, which type-checks it (the proofs) and writes what is marked
# COMPILE as Haskell into hs/ beside its library, the primitives of
# Anamorph.Prim rewritten to GHC's by agda2hs.yaml; GHC then checks that
# Haskell with -Wall -Werror (with ghc/, the guarded primitives). Run in the flake's shell (nix develop), which
# sets ANAMORPH_AGDA_LIBS (the standard library, agda2hs's base); the flake's
# check "formal" runs it too. ./build.sh fast and the full gate run it.
#
# Memory (as Once's formal/scripts/agda-safe.sh): the whole check runs in a
# systemd user scope capped at ANAMORPH_CHECK_MEM (default 3300M, so two
# sessions share this 7.5 GB machine), so the out-of-memory killer can take
# only the check, never the shell or the agent that started it (2026-12-20:
# an uncapped check beside another session's Agda took the machine down).
# Agda's heap stops 600M below the cap, its old generation compacted in place
# (-c: the copying collector needs twice the live data). Each module gets
# ANAMORPH_UNIT_SECS (default 60) seconds with no new "Checking" line
# (scripts/watchdog.sh). Without systemd (the flake's sandbox) only the heap
# limit applies. A check killed for memory with no other Agda running is a
# patch too expensive to check (see Once's docs/performance-patterns.md).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
# (the sources and the Haskell written have names outside ASCII, and the
# flake's sandbox sets no locale)
export LC_ALL=C.UTF-8
mem=${ANAMORPH_CHECK_MEM:-3300M}
if [ -z "${ANAMORPH_CHECK_CAPPED:-}" ] && command -v systemd-run > /dev/null \
   && systemctl --user show-environment > /dev/null 2>&1; then
  exec systemd-run --user --scope --quiet -p MemoryMax="$mem" -p MemorySwapMax=2G \
    -- env ANAMORPH_CHECK_CAPPED=1 bash "$here/check.sh" "$@"
fi
heap=$(( ${mem%M} - 600 ))
unit_secs=${ANAMORPH_UNIT_SECS:-60}
watch=()
command -v setsid > /dev/null && watch=("$here/scripts/watchdog.sh" "$unit_secs")
libs=${ANAMORPH_AGDA_LIBS:?"run in the flake's shell (nix develop): ANAMORPH_AGDA_LIBS is not set"}

# The primitives' agreement with GHC at their edges (ghc/Agrees.hs), written
# here and checked as a root.
mkdir -p "$here/Anamorph/Prim"
( cd "$here/ghc" && runghc -Wall -Werror -i. Agrees.hs ) > "$here/Anamorph/Prim/Agrees.agda" \
  || { echo "formal: ghc/Agrees.hs FAILED"; exit 1; }

# The views of the simplifier's functions, for the proofs about them: the
# cases a catch-all clause stands for, written out (scripts/views.py).
for m in IR/Simplify IR/Equal; do
  mkdir -p "$here/Anamorph/$m"
  python3 -I "$here/scripts/views.py" "$here/Anamorph/$m.agda" \
    "$here/Anamorph/$m/Views.agda" "Anamorph.${m//\//.}.Views" > /dev/null \
    || { echo "formal: scripts/views.py FAILED on $m"; exit 1; }
done

# The extracted Haskell of the main library (hs/) is committed: the cabal
# library `formal` builds it, without Agda. agda2hs writes it here, and the
# scope gate's formatter (tools/fmt-imports.py) puts its imports in the
# gate's form. With ANAMORPH_FORMAL_VERIFY=1 (the flake's check) nothing may
# change: the committed copy must be what the Agda gives.
verify=${ANAMORPH_FORMAL_VERIFY:-}
if [ -n "$verify" ]; then
  rm -rf "$here/_build/hs.committed" && mkdir -p "$here/_build" && cp -r "$here/hs" "$here/_build/hs.committed"
  # agda2hs writes only the modules it checks: from nothing, it checks all
  find "$here" -path "$here/_build/hs.committed" -prune -o -name '*.agdai' -print0 | xargs -0 rm -f
  rm -rf "$here/hs"
fi

# LIBRARY-DIR ROOT-MODULE-FILE: one per root; each library's modules hang off them.
# Extracted.agda, written here, imports just the modules with Haskell to
# write: agda2hs writes it only when a run ends, and only of the modules that
# run checked, so these are checked in one process, before the proofs.
{ echo "module Extracted where"
  ( cd "$here" && grep -rl --include='*.agda' 'COMPILE AGDA2HS' Anamorph ) | sort | sed 's#/#.#g; s#\.agda$##; s#^#import #'
} > "$here/Extracted.agda"
trap 'rm -f "$here/Extracted.agda" "$here/hs/Extracted.hs"' EXIT
roots=(
  ". Extracted.agda"
  ". Everything.agda"
  ". Anamorph/Prim/Agrees.agda"
  "spike Spike/Expr.agda"
)

# No escape from the proofs: --safe refuses COMPILE pragmas, so the modules
# that are extracted (and what imports them) cannot use it; this refuses
# what --safe would. (The spike is a measurement, not a proof: not checked.)
escapes='postulate|TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|INJECTIVE|type-in-type|allow-unsolved|cubical|rewriting|BUILTIN REWRITE|primTrustMe|sized-types|guardedness|with-K|omega-in-omega|\\bunsafe'
if found=$(cd "$here" && grep -rnE "$escapes" --include='*.agda' --include='*.agda-lib' Anamorph Everything.agda anamorph.agda-lib); then
  echo "$found"; echo "formal: an escape from the proofs (above) FAILED"; exit 1
fi

# What is claimed is read without the proofs: Anamorph.Spec reaches the
# modules of the meaning alone.
python3 -I "$here/scripts/spec_reach.py" || { echo "formal: what Anamorph.Spec reaches FAILED"; exit 1; }

# Every module is one the roots reach: the list (Everything.agda) is kept
# by hand, and one left out would never be checked.
python3 -I "$here/scripts/all_reached.py" || { echo "formal: a module that is not checked FAILED"; exit 1; }

for r in "${roots[@]}"; do
  read -r lib file <<< "$r"
  # Agda keeps each module it finished, so a run of the proofs out of heap
  # (251, GHC's exit code for it: from nothing, one process holds every
  # module) goes on in a new process, as long as each got further than the
  # last. Not the extracted modules: their Haskell would be left out.
  had=-1
  while :; do
    rc=0
    ( cd "$here/$lib" && WATCHDOG_QUIET=1 "${watch[@]}" agda2hs --library-file="$libs" --config="$here/agda2hs.yaml" -o hs "$file" +RTS -M"${heap}"m -c -A"${ANAMORPH_AGDA_NURSERY:-128m}" -RTS > _build.log 2>&1 ) || rc=$?
    [ "$rc" = 0 ] && break
    has=$(find "$here/$lib" -name '*.agdai' | wc -l)
    if [ "$rc" != 251 ] || [ "$file" = Extracted.agda ] || [ "$has" -le "$had" ]; then
      cat "$here/$lib/_build.log"; echo "formal: $lib/$file FAILED ($rc)"; exit 1
    fi
    echo "formal: $lib/$file: out of heap with $has modules done, going on in a new process"
    had=$has
  done
  hs="$here/$lib/hs"
  n=$(find "$hs" -name '*.hs' 2> /dev/null | wc -l)
  if [ "$n" -gt 0 ]; then
    ( cd "$hs" && find . -name '*.hs' -print0 | xargs -0 ghc -fno-code -Wall -Werror -i. -i"$here/ghc" > /dev/null ) \
      || { echo "formal: the Haskell of $lib/$file FAILED"; exit 1; }
  fi
  echo "formal: $lib/$file: proofs checked, $n Haskell module(s) compiled"
  rm -f "$here/hs/Extracted.hs"  # (empty; not of the library)
done

find "$here/hs" -name '*.hs' -print0 | xargs -0 python3 -I "$here/../tools/fmt-imports.py"
if [ -n "$verify" ]; then
  diff -r "$here/_build/hs.committed" "$here/hs" \
    || { echo "formal: formal/hs is not what the Agda gives: run formal/check.sh and commit formal/hs FAILED"; exit 1; }
fi
