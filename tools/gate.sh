#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# gate.sh: the full gate of MERGE.md, every row but the flake's, in the
# flake's shell. Run once, before a squash merge; then `nix flake check`.
#
#   tools/gate.sh OUTDIR [NOTES.anamorph.toml ...]
#
# Each step leaves its log in OUTDIR and a line in OUTDIR/progress.txt; the
# exit status is 1 if any step failed. The image rows (modules, functions)
# run on the images the notes files name, Thumb2 or C28x as each says; with
# none given they are not run, and said so. The images are not in the
# repository: what is known of them comes from their notes.
set -u
cd "$(dirname "$0")/.." || exit 1
[ $# -ge 1 ] || { echo "usage: $0 OUTDIR [NOTES.anamorph.toml ...]" >&2; exit 2; }
OUT=$(realpath -m "$1"); shift
mkdir -p "$OUT"; P=$OUT/progress.txt; bad=0
echo "gate on $(git log --oneline -1) from $(date +%T)" > "$P"
export PROPS_TIMEOUT=${PROPS_TIMEOUT:-3600}
step() {  # NAME COMMAND...: ok when it exits 0 (the round trips exit 1 on any failure)
  local n=$1 s=$SECONDS rc; shift
  "$@" > "$OUT/$n.txt" 2>&1; rc=$?
  [ $rc = 0 ] || bad=1
  echo "$n $([ $rc = 0 ] && echo ok || echo "FAILED ($rc)") $(( (SECONDS - s) / 60 )) min: $(grep -hE '^summary|OK \(|FAIL' "$OUT/$n.txt" | tail -1 | cut -c1-150)" >> "$P"
}
# (the C28x reference build and the properties that compile for a 16-bit
# int: TI's compiler and clang for msp430 take no hardening flags; only
# those steps go without them)
c28x() { NIX_HARDENING_ENABLE= "$@"; }

step scope ./build.sh scope
step build ./build.sh
for p in "simplifyE:100000" "passes:30000" "stays small:3000" "C printer:100" "CPU:300" "typed IR:100000" \
         "register file:30000" "graphs are closed:100000" "Thumb-2 lifter:100" "A32 lifter:100" "Hexagon lifter:100" "notes:3000" "switches from comparisons:600"; do
  step "props-${p%%:*}" c28x ./build.sh props "${p%%:*}" "${p##*:}"
done
step rt-x86 ./build.sh roundtrip --jobs 4 --out "$OUT/rt-x86"
step rt-arm ./build.sh roundtrip --jobs 4 --arch arm --out "$OUT/rt-arm"
step rt-a32 ./build.sh roundtrip --jobs 4 --arch a32 --out "$OUT/rt-a32"
step rt-hexagon ./build.sh roundtrip --jobs 4 --arch hexagon --out "$OUT/rt-hexagon"
step rt-c28x c28x ./build.sh roundtrip-c28x --jobs 4 --out "$OUT/rt-c28x"
step rt-c28x-ffc c28x python3 -I roundtrip/run_c28x.py --ffc --jobs 4 --out "$OUT/rt-c28x-ffc"
step asm-x86 ./build.sh roundtrip --jobs 4 --assembly --out "$OUT/asm-x86"
step asm-arm ./build.sh roundtrip --jobs 4 --arch arm --assembly --out "$OUT/asm-arm"
# how close the C is to the C written: no failure, but MERGE.md asks about it
step structure python3 -I roundtrip/structure.py --before roundtrip/structure.txt "$OUT/rt-x86" "$OUT/rt-arm" "$OUT/rt-a32" "$OUT/rt-hexagon" "$OUT/rt-c28x"
step formal formal/check.sh
step a32-decoder python3 -I isa/armv7a/tools/a32_check.py --lib --random 200000 --jobs 4
step hexagon-decoder-corpus python3 -I isa/hexagon/tools/hexagon_check.py corpus --out "$OUT/hx-corpus"
step hexagon-decoder-random python3 -I isa/hexagon/tools/hexagon_check.py random --out "$OUT/hx-random" --seed 2 --count 25000

A=$(cabal list-bin --offline anamorph | tail -1)
for notes in "$@"; do
  n=$(basename "$notes" .anamorph.toml); dir=$(cd "$(dirname "$notes")" && pwd); notes=$dir/$(basename "$notes")
  # (the image, its ISA, base and copies, from the notes)
  read -r isa image base copies < <(python3 -I -c '
import sys, tomllib, os
i = tomllib.load(open(sys.argv[1], "rb"))["image"]
cs = ",".join("0x%x:0x%x:0x%x" % (c["from"], c["to"], c["size"]) for c in i.get("copies", []))
print(i["isa"], os.path.join(os.path.dirname(sys.argv[1]), i["file"]), hex(i["base"]), cs or "-")' "$notes")
  # (modules: an ARM image's, built again by arm-none-eabi-gcc)
  if [ "$isa" = Thumb2 ]; then step "modules-$n" bash -c "cd '$dir' && python3 -I '$PWD/roundtrip/modules.py' '$notes'"; fi
  # (the functions rows compare the decompiler's own output, sub_ADDR names:
  # decompiled from the notes' [image] alone)
  python3 -I -c '
import sys, tomllib, os
i = tomllib.load(open(sys.argv[1], "rb"))["image"]
f = os.path.join(os.path.dirname(sys.argv[1]), i["file"])
out = ["[image]", "file = %s" % repr(f).replace(chr(39), chr(34)), "isa = \"%s\"" % i["isa"], "base = 0x%x" % i["base"]]
for c in i.get("copies", []):
    out += ["", "[[image.copies]]", "from = 0x%x" % c["from"], "to = 0x%x" % c["to"], "size = 0x%x" % c["size"]]
print("\n".join(out))' "$notes" > "$OUT/plain-$n.anamorph.toml"
  (cd "$dir" && "$A" show --notes "$OUT/plain-$n.anamorph.toml" --out "$OUT/dec-$n" > /dev/null 2>&1)
  case $isa in
    Thumb2) step "functions-$n" python3 -I roundtrip/functions.py "$image" --base "$base" --dec "$OUT/dec-$n" --jobs 4 ;;
    C28x) cp=(); [ "$copies" = - ] || for c in ${copies//,/ }; do cp+=(--copy "$c"); done
          step "functions-$n" c28x python3 -I roundtrip/functions_c28x.py "$image" --base "$base" "${cp[@]}" --dec "$OUT/dec-$n" --jobs 4 ;;
    *) echo "functions-$n: NOT RUN (no check of the functions of $isa images)" >> "$P" ;;
  esac
done
[ $# -gt 0 ] || echo "modules, functions: NOT RUN (no notes of images given)" >> "$P"

step replace-x86 python3 -I roundtrip/replace.py --arch x86 --jobs 4 --out "$OUT/rep-x86"
step replace-arm python3 -I roundtrip/replace.py --arch arm --jobs 4 --out "$OUT/rep-arm"
step replace-a32 python3 -I roundtrip/replace.py --arch a32 --jobs 4 --out "$OUT/rep-a32"
# (Hexagon at one level: each replacement reads the whole image again)
step replace-hexagon python3 -I roundtrip/replace.py --arch hexagon --opt O1 --jobs 4 --out "$OUT/rep-hexagon"
step replace-c28x c28x python3 -I roundtrip/replace.py --arch c28x --jobs 4 --out "$OUT/rep-c28x" "$OUT"/rt-c28x/*
# the division helpers called by FFC, as TI's older ABI does
step replace-c28x-ffc c28x python3 -I roundtrip/replace.py --arch c28x --jobs 4 --out "$OUT/rep-c28x-ffc" "$OUT"/rt-c28x-ffc/*
step functions-x86 python3 -I roundtrip/functions.py --arch x86 --jobs 4 --programs "$OUT"/rt-x86/*.O2
# random programs (GATE_SEED picks others)
python3 -I roundtrip/random_c.py --out "$OUT/random" --seed "${GATE_SEED:-918}" --count 12 > /dev/null 2>&1
step random-rt-a32 python3 -I roundtrip/run.py --arch a32 --cc clang --jobs 4 --out "$OUT/rnd-rt-a32" "$OUT"/random/*.c
step random-rt-hexagon python3 -I roundtrip/run.py --arch hexagon --opt O1,O2 --jobs 4 --out "$OUT/rnd-rt-hexagon" "$OUT"/random/*.c
step random-replace-x86 python3 -I roundtrip/replace.py --arch x86 --jobs 4 --out "$OUT/rnd-x86" "$OUT"/random/*.c
step random-replace-arm python3 -I roundtrip/replace.py --arch arm --jobs 4 --out "$OUT/rnd-arm" "$OUT"/random/*.c
# (by clang, as the round trip above: gcc's tables are plan 0.23's)
step random-replace-a32 python3 -I roundtrip/replace.py --arch a32 --cc clang --jobs 4 --out "$OUT/rnd-a32" "$OUT"/random/*.c
step random-rt-c28x c28x python3 -I roundtrip/run_c28x.py --jobs 4 --out "$OUT/rnd-rt-c28x" "$OUT"/random/*.c
step random-replace-c28x c28x python3 -I roundtrip/replace.py --arch c28x --jobs 4 --out "$OUT/rnd-c28x" "$OUT"/rnd-rt-c28x/*
# random programs that call through pointers, and divide by what may be 0
# (1 to 3 and 18 to 22: of the others up to 24 some have a jump table that is
# not recognised, and say so, plan 0.23; and clang makes a packet of r4 that
# no Hexagon runs)
ptr() { python3 -I roundtrip/random_c.py --pointers --out "$OUT/random-ptr" --seed "$1" --count "$2" > /dev/null 2>&1; }
if [ -n "${GATE_SEED:-}" ]; then ptr "$GATE_SEED" 8; else ptr 1 3; ptr 18 5; fi
for a in x86 arm a32 hexagon; do
  step "random-ptr-$a" python3 -I roundtrip/run.py --arch "$a" --cc clang --opt O1,O2 --jobs 4 --out "$OUT/ptr-$a" "$OUT"/random-ptr/*.c
done
step random-ptr-c28x c28x python3 -I roundtrip/run_c28x.py --jobs 4 --out "$OUT/ptr-c28x" "$OUT"/random-ptr/*.c
echo "gate $([ $bad = 0 ] && echo passed || echo FAILED) $(date +%T)" >> "$P"
exit $bad
