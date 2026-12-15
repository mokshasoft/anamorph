#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# safe.sh: run a command inside a systemd-user transient scope with a hard
# cgroup v2 memory cap, so a runaway build or test can only OOM-kill its own
# subtree, never the shell or editor session that started it.
#
# Why a cgroup and not `ulimit -v`: ulimit caps one process's address space
# but does nothing about system-wide pressure. When a GHC build, a QuickCheck
# run or a decompile blows up on this 7.5 GiB box, the global OOM killer picks
# by oom_score and may kill anything. A cgroup's memory.max is enforced
# locally: only processes inside the scope are eligible. MemorySwapMax keeps
# the scope out of the global swap thrash that triggers the kernel OOM.
#
# Usage:
#   tools/safe.sh cabal build --offline all
#   tools/safe.sh python3 roundtrip/run.py --out DIR
#   tools/safe.sh --check            # print whether the cgroup path works
#
# Environment:
#   SAFE_MEM_MAX=2500M   hard RAM cap for the scope (default 2500M)
#   SAFE_SWAP_MAX=1G     swap cap for the scope (default 1G)
#   SAFE_NO_CGROUP=1     force the ulimit fallback
#
# Exit code mirrors the command's; 137 (SIGKILL) means the cap was hit.

set -u

MEM_MAX="${SAFE_MEM_MAX:-2500M}"
SWAP_MAX="${SAFE_SWAP_MAX:-1G}"

cgroup_available() {
  [ -z "${SAFE_NO_CGROUP:-}" ] \
    && command -v systemd-run >/dev/null 2>&1 \
    && [ -e /sys/fs/cgroup/cgroup.controllers ] \
    && systemctl --user show-environment >/dev/null 2>&1
}

if [ "${1:-}" = "--check" ]; then
  if cgroup_available; then echo "cgroup scope: yes (MemoryMax=$MEM_MAX MemorySwapMax=$SWAP_MAX)"
  else echo "cgroup scope: no (ulimit fallback)"; fi
  exit 0
fi

[ $# -gt 0 ] || { echo "usage: $0 CMD [ARGS...]" >&2; exit 2; }

# Already inside a scope (nested call from a script): just run.
if [ -n "${SAFE_ACTIVE:-}" ]; then exec "$@"; fi
export SAFE_ACTIVE=1

if cgroup_available; then
  exec systemd-run --user --scope --quiet \
    -p MemoryMax="$MEM_MAX" \
    -p MemorySwapMax="$SWAP_MAX" \
    -- bash -c '
      if [ -w /proc/self/oom_score_adj ]; then
        echo 1000 > /proc/self/oom_score_adj 2>/dev/null || true
      fi
      exec "$@"
    ' bash "$@"
fi

echo "WARNING: cgroup isolation unavailable; using ulimit fallback." >&2
if [ -w /proc/self/oom_score_adj ]; then
  echo 1000 > /proc/self/oom_score_adj 2>/dev/null || true
fi
ulimit -v "${SAFE_LIMIT_KB:-4000000}" 2>/dev/null || true
exec "$@"
