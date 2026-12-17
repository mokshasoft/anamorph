#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# build.sh: build (and optionally test) anamorph under a memory cap.
# Everything runs through tools/safe.sh (a cgroup scope), so a blow-up kills
# only the build, not the session.
#
#   ./build.sh                 build everything (library, executables, tests)
#   ./build.sh props [PAT] [N] build, then run the property tests
#                              (tasty pattern PAT, N QuickCheck cases)
#   ./build.sh roundtrip ARGS  build, then run roundtrip/run.py ARGS
#   ./build.sh roundtrip-c28x ARGS  the same on the C28x (roundtrip/run_c28x.py;
#                              needs TI's compiler, $C2000_CGT: nix build .#c2000-cgt)
#   ./build.sh fast            the check before each commit (tools/fast.sh)
#   ./build.sh scope           the scope gate (tools/scope-gate.py): imports
#                              and exports readable from the module header
#
# Caps: SAFE_MEM_MAX (default 2500M) and SAFE_SWAP_MAX (default 1G) for the
# whole scope. Test programs also get a GHC heap limit (PROPS_HEAP, default
# 1500m) and a wall-clock limit (PROPS_TIMEOUT seconds, default 600), so a
# diverging property fails fast instead of eating the cap.
set -eu
cd "$(dirname "$0")"
SAFE=tools/safe.sh

build() {
  # -j1: one GHC at a time; parallel GHCs are what blow past the cap.
  # Targets named explicitly: `all` leaves the test suite out.
  local log rc=0
  log=$(mktemp)
  $SAFE cabal build --offline -j1 \
    lib:anamorph exe:anamorph test:props \
    >"$log" 2>&1 || rc=$?
  grep -v 'package list\|cabal update\|index cache\|hashes\|expected:\|^cache\.\.\.$' "$log" \
    | grep -E 'rror|arning|^src/|^test/|^app|Killed|^ +\||^ *[0-9]+ \|' || true
  rm -f "$log"
  if [ "$rc" -ne 0 ]; then
    [ "$rc" -eq 137 ] && echo "build: killed by the memory cap ($rc)" >&2
    echo "build: FAILED ($rc)" >&2; exit "$rc"
  fi
  echo "build: ok"
}

case "${1:-build}" in
  build)
    build ;;
  props)
    build
    P=$(cabal list-bin --offline props 2>/dev/null | tail -1)
    args=()
    [ -n "${2:-}" ] && args+=(-p "$2")
    [ -n "${3:-}" ] && args+=(--quickcheck-tests "$3")
    exec $SAFE timeout "${PROPS_TIMEOUT:-600}" "$P" "${args[@]}" \
      +RTS -M"${PROPS_HEAP:-1500m}" -RTS ;;
  fast)
    exec tools/fast.sh ;;
  scope)
    exec python3 -I tools/scope-gate.py ;;
  roundtrip)
    shift; build
    exec $SAFE python3 roundtrip/run.py "$@" ;;
  roundtrip-c28x)
    shift; build
    exec $SAFE python3 roundtrip/run_c28x.py "$@" ;;
  *)
    echo "usage: $0 [build | props [PAT] [N] | roundtrip ARGS | roundtrip-c28x ARGS | scope | fast]" >&2; exit 2 ;;
esac
