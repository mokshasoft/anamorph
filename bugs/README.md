# Bugs: anamorph's own, and those of the tools it tests against

```
bugs/
  README.md        this: what is in here, the columns, how to add a bug
  anamorph.md      anamorph's own bugs, one line a root cause, and their counts
  <tool>/<name>/   one bug in another tool, a folder each
```

What to do when a bug is found is in `BUGS.md`; this is where it is
written down. Every plan's last section, **Bugs found**, lists what it
found, and those are here before its final state (`MERGE.md`).

## anamorph.md

One line is one root cause. A bug written up twice is one line; a line that
is two causes is two. Each line says where the bug was, what found it, what
sort of mistake it was, and the plan that found it.

**Place**, where the root cause was:

- `lift`: an architecture's decoder, lifter or register model;
- `conv`: what crosses a call (parameters, results, clobbers, stack
  arguments, registers that overlap), and which code is a function;
- `pass`: propagation, frames, the control-flow graph, dead code;
- `struct`: ifs, loops, gotos;
- `print`: the C printer;
- `simp`: rewrite rules and lowering;
- `build`: putting C back into an image;
- `test`: the test programs or a harness.

**Arch**: the architecture it showed on, or `all` where the code is generic.
`x86` is x86-64; `Thumb-2` is ARMv7-M; `ARMv7-A` is A32.

**Found by**: `trip` a round trip; `random` a round trip of random C
programs (`roundtrip/random_c.py`); `replace` a function of an image put back
as its own C, compiled (`roundtrip/replace.py`); `prop` a property test;
`cpu` random instructions against a CPU (the machine's, or qemu's); `read`
reading the code; `survey` output read or counted (the firmware, or a
corpus no round trip runs yet); `use` naming things in a real image; `image`
the functions of a real image run beside their C (`roundtrip/functions.py`,
`functions_c28x.py`); `type` a stronger type or a generated table;
`objdump` a decoder's listing against llvm-objdump's; `proof` a formal proof
that would not go through (`formal/`). Two finders: the first
found it first.

**Kind**, what sort of mistake it was. Settled from the lines, not before
them:

| Kind | The mistake |
|---|---|
| `missing` | a case not handled: an instruction, a form, a construct nobody had written |
| `assume` | a wrong assumption about the machine, a calling convention, a compiler or a linker: what an instruction does, what a call reads, keeps or returns, where an argument goes |
| `width` | a width or a sign: a value cut, not cut, extended the wrong way, read as signed where it is unsigned or the other way |
| `order` | the order of effects: a value read after it was overwritten, read twice, moved past another read or write |
| `extent` | where something begins and ends: code or data, a function, a table, a frame, a loop, an image |
| `name` | a name or a scope, or how C reads the text: two names for one storage (ACC and AL), one name for two things, a name C or the notes cannot have, a declaration missing, parentheses |
| `unknown` | what is not known taken as known, or a guess taken as a fact and spread (code not lifted, callers not known) |
| `twice` | one thing decided in two places, which came to disagree |
| `undefined` | relied on what C leaves undefined or unspecified, or a compiler may do (in the printed C or in the test programs) |
| `cost` | time or size without a bound: a loop that does not end, growth at each step |

**Plan**: the plan it was found in, `?` where the records do not say.

### Making the counts again

The summary at the top of `anamorph.md` is counted from its table only:

```sh
python3 -I - <<'EOF'
import collections, re
rows = [[c.strip() for c in re.split(r'(?<!\\)\|', l)[1:6]] for l in open('bugs/anamorph.md')
        if l.count('|') - l.count('\\|') == 7 and not l.startswith(('| Place', '|---'))]
print(len(rows))
for i, name in enumerate(['place', 'arch', 'found by', 'kind', 'plan']):
    print(name, collections.Counter(r[i].split(',')[0] for r in rows).most_common())
EOF
```

It counts a row for its first architecture; the summary counts it for each
it names. A `|` inside a line is written `\|`.

### How to add a bug of anamorph

When it is fixed (`BUGS.md`, step 4): one line in the table, beside the
lines of its place; the plan's number; and the counts of the summary made
again. A missing feature is a line only when it gave wrong output, a crash
or no end; a refusal that says why is no bug. A bug in code written on the
same branch and not yet committed is not a line.

## Other tools

`<tool>` is `llvm`, `gcc`, `clang`, `ti-cl2000`, `qemu`, `unicorn`,
`nixpkgs`, ... as they come. A folder has:

- `repro.c`, or `repro.s` where the bug is in a disassembler or an
  assembler: as small as it goes, with a `main` (or a script) that checks
  the result and prints `BUG` or `OK`;
- a `README.md` with what is wrong, in one sentence; the tool, and the
  versions it was seen in; the exact commands that build and run the
  reproduction, and the output seen, with its date; how anamorph goes
  around it, with the files; the plan that found it; and a status: not
  filed, filed (link), fixed in (version).

The reproduction has been run, and shows the bug. Where the tool's output
cannot be run here (TI's compiler: no C28x and no simulator), the
reproduction is compiled, and the README shows the wrong instructions in
the listing, beside the same C run on the host, which says what it must
do. A bug without a reproduction that shows it is not one yet: it goes
under "Looked at, and not here" until it has one.

Filing is done by hand, by the author, never from here. Nothing derived from
proprietary firmware goes in any of it (`MERGE.md`).

Not a bug of the tool: behaviour that is documented, or that the standard
allows (an unspecified order, an UNPREDICTABLE encoding decoded either way).
Those are said as such in anamorph's comments, where it meets them.

| Folder | Plan | Status | Reproduction (run 2026-12-19) |
|---|---|---|---|
| `llvm/hexagon-cmp-n1-immext` | 0.10 | not filed | `repro.s` and a flake: `BUG` |
| `llvm/hexagon-hwloops-several-exits` | 0.10 | not filed | `repro.c` under qemu-hexagon: `BUG` at -O1 and -Os |
| `llvm/hexagon-loop-idiom-crc16` | 0.16 | not filed | `repro.c` under qemu-hexagon (2026-12-31): `BUG` at -O1, -O2 and -Os |
| `llvm/hexagon-packet-same-register` | 0.16 | not filed | `repro.c` under qemu-hexagon (2027-01-01): `BUG` at -Og, -O1, -O2 and -Os |
| `qemu/hexagon-cancelled-store` | 0.11 | not filed | `repro.c` under qemu-hexagon (2027-01-01): `BUG` |
| `ti-cl2000/cut-sum-added-uncut` | 0.13 | not filed | `repro.c`: the listing at -O0 to -O2 |
| `ti-cl2000/signed-product-narrowed` | 0.13 | not filed | `repro.c`: the listing at -O0 to -O2 |
| `ti-cl2000/widened-unsigned-compared-signed` | 0.8 | not filed | `repro.c`: the listing at -Ooff |

The three of TI's compiler were `test` lines of `anamorph.md` before
(found by its round trip): they are the compiler's, and only here now.

### Looked at, and not here

From the same history; none has a folder:

- unicorn 2.1.4 (Cortex-M3) ran astray in `roundtrip/functions.py`, once in
  595 functions (plan 0.16, 2026-12-31): in an IT block, after a load from
  memory that a hook maps when it is touched. The same machine code gives
  the right result when a hook watches the reads, or without IT blocks,
  which is how the check now compiles. Three small programs of that shape
  do not show it, so there is no reproduction yet.
- llvm-objdump decodes A32 words that are UNPREDICTABLE, and prints some of
  them oddly (RFE with a number for its base, BFI with a field past the
  register). UNPREDICTABLE may be decoded either way, so this is not
  counted; `isa/armv7a/tools/a32_check.py` says so and counts them apart.
  No example of the odd printing was kept.
- llvm-objdump refuses Hexagon packets that break its rules for whole
  packets; llvm-mc refuses this decoder's text of them too, so LLVM agrees
  with itself (`hexagon_check.py`, Hexagon branch).
- TI's dis2000 knows only 0 in the high byte of some second words that
  SPRU430 draws as any value (`roundtrip/decode_c28x.py`, `ANY_HIGH_BYTE`).
  Which of the two is right is not known without the CPU.
- nixpkgs' cc-wrapper adds hardening flags that clang refuses for
  `--target=msp430`; `test/PrintC.hs` and `tools/gate.sh` run those steps
  without them. The wrapper is made for its own platform, and a `--target`
  it does not know is not what it promises. Not filed.
- What compilers may do, and anamorph had to allow for: clang 21 optimising
  on a variable read before it is set, GCC keeping a caller-save register
  across a call to a function it can see, a multiplication and an addition
  of floats made one operation. These are anamorph's lines (`undefined`,
  `assume`), not the compilers' bugs.
- Unicorn sometimes reading a device twice for one instruction (plan 0.11:
  `roundtrip/functions.py` counts a difference only if two new machines
  show it again). No reproduction: against Unicorn 2.1.4's C API, a
  Cortex-M3 loading from a device mapped with `uc_mmio_map`, beside loads
  and stores to pages a hook maps on first use, with block and code hooks,
  with an instruction count, run four times with and without a flush of
  the translated code, and an LDM and an LDRD whose second word falls on an
  unmapped page: the device was read once each time. What made it read
  twice in `functions.py` is not known; it may be the harness's. A
  reproduction would bring it back as a folder.
- No crash of gcc, clang, qemu or nix is written down in the commits, the
  plans or the code.
