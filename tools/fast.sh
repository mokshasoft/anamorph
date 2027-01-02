#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# fast.sh: the check before each commit on a branch, a few minutes (MERGE.md,
# "Gates"); ./build.sh fast runs it. What needs a compiler or emulator that is
# not here is not run, and said so.
#
# FAST_ARCH="a32 x86" runs, of what is about one architecture, only that of
# these (the names of roundtrip/run.py, and c28x): while one is worked on.
# The build, the scope, the properties and the proofs are always run.
set -u
cd "$(dirname "$0")/.." || exit 1
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
bad=0; t0=$SECONDS
say() { echo "[$((SECONDS - t0)) s] $*"; }
have() { local t; for t in "$@"; do command -v "$t" > /dev/null || return 1; done; }   # all of them
want() { case " ${FAST_ARCH:-$1} " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
fail() { say "$1 FAILED"; tail -n "${3:-30}" "$2" | cut -c1-200; bad=1; }

./build.sh > "$out/log" 2>&1 || { fail build "$out/log"; exit 1; }
./build.sh scope > "$out/log" 2>&1 || fail scope "$out/log"
for p in 'functions 20' 'signatures 20' 'device 20' 'notes 20' 'passes 2000' 'Hexagon 300'; do
  # shellcheck disable=SC2086
  PROPS_TIMEOUT=200 ./build.sh props $p > "$out/log" 2>&1 || { grep -A25 FAIL "$out/log" > "$out/why"; fail "properties ($p)" "$out/why"; }
done
say "build, scope, properties"

# The proofs (formal/): seconds, Agda keeps what it checked.
if have agda2hs && [ -n "${ANAMORPH_AGDA_LIBS:-}" ]; then
  if formal/check.sh > "$out/log" 2>&1; then say "$(tail -1 "$out/log")"
  else fail 'formal/check.sh' "$out/log"; fi
else say "formal: NOT RUN (no agda2hs: not in the flake's shell)"; fi

# The A32 decoder against llvm-objdump: the corpus optimised, random words.
if ! want a32; then :
elif have llvm-objdump arm-none-eabi-gcc; then
  if python3 -I isa/armv7a/tools/a32_check.py --opt O2 --random 10000 --jobs 2 > "$out/log" 2>&1; then
    say "A32 decoder: $(grep -E '^(compiled|random)' "$out/log" | sed 's/ not (.*/ not/' | tr '\n' ';')"
  else fail 'A32 decoder against llvm-objdump' "$out/log"; fi
else say "A32 decoder: NOT RUN (no llvm-objdump or arm-none-eabi-gcc)"; fi

# A fifth of the corpus, what a change to one CPU or to calls through pointers
# breaks first, and the newest programs; optimised, as that is harder.
sample=(roundtrip/corpus/*[05]_*.c roundtrip/corpus/*fnptr*.c roundtrip/corpus/5[1-9]_*.c)
mapfile -t sample < <(printf '%s\n' "${sample[@]}" | sort -u)
trip() {  # NAME ARGS...
  local name=$1; shift
  if ./build.sh "$@" --jobs 3 --out "$out/rt" > "$out/log" 2>&1 && grep -qE '^summary: ok ([0-9]+)  \(of \1\)' "$out/log"; then
    say "$name: $(grep '^summary' "$out/log" | head -1)"
  else grep -E '^summary|mismatch|dec-|ref-|harness-error|rror' "$out/log" > "$out/why"; fail "$name" "$out/why"; fi
  rm -rf "$out/rt"
}
if ! want arm && ! want a32; then :
elif have arm-none-eabi-gcc qemu-arm; then
  if want arm; then
    trip 'ARM' roundtrip --arch arm --opt O1,Os "${sample[@]}" roundtrip/corpus/arm/*.c
    trip 'ARM as assembly' roundtrip --arch arm --assembly --opt O2 --cc gcc "${sample[@]}"
  fi
  if want a32; then trip 'A32' roundtrip --arch a32 --opt Os "${sample[@]}"; fi
else say "ARM: NOT RUN (no arm-none-eabi-gcc or qemu-arm)"; fi
# The Hexagon decoder against llvm-objdump: random packets, and the sample
# compiled by clang.
if ! want hexagon; then :
elif have llvm-objdump llvm-mc && [ -n "${ARM_CLANG:-}" ]; then
  if python3 -I isa/hexagon/tools/hexagon_check.py random --out "$out/hx" --count 2000 > "$out/log" 2>&1 \
     && python3 -I isa/hexagon/tools/hexagon_check.py corpus --out "$out/hx" --opt O2 "${sample[@]}" >> "$out/log" 2>&1; then
    say "Hexagon decoder: $(grep -E '^(random|corpus):' "$out/log" | tr '\n' ' ')"
  else fail 'Hexagon decoder' "$out/log"; fi
  rm -rf "$out/hx"
else say "Hexagon decoder: NOT RUN (no llvm-objdump, llvm-mc or \$ARM_CLANG)"; fi
if ! want hexagon; then :
elif have hexagon-clang qemu-hexagon; then
  trip 'Hexagon' roundtrip --arch hexagon --opt O2 "${sample[@]}"
else say "Hexagon: NOT RUN (no hexagon-clang or qemu-hexagon)"; fi
if want x86; then trip 'x86' roundtrip --opt O1,Os "${sample[@]}" roundtrip/corpus/x86/*.c; fi
if ! want c28x; then :
elif [ -n "${C2000_CGT:-}" ]; then
  # (clang for msp430 takes no hardening flags, as in gate.sh)
  NIX_HARDENING_ENABLE='' trip 'C28x' roundtrip-c28x roundtrip/corpus/*fnptr*.c roundtrip/corpus/5[1-9]_*.c roundtrip/corpus/60_*.c roundtrip/corpus/c28x/*.c
else say "C28x: NOT RUN (no \$C2000_CGT)"; fi

[ $bad = 0 ] && say "fast check passed" || { say "fast check FAILED"; exit 1; }
