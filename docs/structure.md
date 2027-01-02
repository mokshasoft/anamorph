# The structure of Anamorph: layers, squares, sections, directed paths and lenses

Written 2026-12-15. This is the mathematical picture behind the design: what
"correct" means for a decompiler, why the tests look the way they do, and
where the annotation layer fits in. The squares from the IR to the C are
proved in Agda, each on its own (`formal/README.md`; what the proofs trust, and what
they leave out, is `formal/TRUSTED.md`); the others, and the lifters', are
checked by property tests and round trips, not proved.

## 1. A tower of languages

A compiler lowers a program through a series of languages, and each step
does one thing. Anamorph climbs the same kind of ladder in the other
direction. Every rung is a small language **with its own interpreter**:

| Layer | Language | Interpreter | Module |
|---|---|---|---|
| L0 | bytes of the image | the CPU (or qemu) | — |
| L1 | decoded instructions | (the ISA manual) | `Disasm.ISA.*.Decode` |
| L2 | typed IR, `Expr w` | `Disasm.IR.Typed.Eval` | `Disasm.IR.Typed` |
| L3 | 64-bit-pattern IR | `Disasm.IR.Eval` (`evalE`) | `Disasm.IR` |
| L4 | basic blocks (a graph) | `runBlocks` | `Disasm.Decompile.CFG` |
| L5 | propagated, simplified blocks | `runBlocks` | `Disasm.Decompile.Flow` |
| L6 | structured C tree | `Disasm.Decompile.RunC` (`runC`) | `Disasm.Decompile.Structure` |
| L7 | C text | a C compiler and the CPU | `Disasm.Decompile` (printer) |
| L8 | annotated C text | as L7 | `Disasm.Decompile.Rename` |

Each arrow between rungs is a **translation** `T : Lᵢ → Lᵢ₊₁`. Some
translations stay on one rung and only rewrite: the simplifier, and each
pass in Flow.

## 2. Correctness is a commuting square

Write `⟦x⟧ᵢ` for what the interpreter of layer i makes of x: the final
registers and memory, the calls made and their arguments, the returned
values. Write `≈` for "the same observations". A translation is correct when
this square commutes:

```
        x  ──────T──────▶  T x
        │                   │
      ⟦·⟧ᵢ                ⟦·⟧ᵢ₊₁
        │                   │
        ▼                   ▼
   observations   ≈   observations
```

that is, `⟦T x⟧ᵢ₊₁ ≈ ⟦x⟧ᵢ` for every x (and every starting state).

Two facts make this useful in practice:

- **Squares paste.** If every small square commutes, the big rectangle from
  L0 to L7 commutes. That is why each layer is tested on its own: when the
  round trip fails, the failing small square names the layer at fault.
- **Undefined is allowed to become anything.** Where the source layer gives
  no value (division by zero, an `Unk`, a C-undefined operation), the target
  may do anything. Formally the relation is a refinement, not an equality.
  The lowering property and P3 are stated that way.

## 3. Decompiling is a section, not an inverse

Compiling throws information away: names, types, the shape of loops, which
of many equivalent instruction sequences was chosen. So no decompiler can be
the inverse of the compiler. What it can be is a **section up to
behaviour**:

```
compile (decompile b)  ≈  b          (same behaviour, not the same bytes)
decompile (compile s)  ≠  s          (in general: names, shapes are lost)
```

The round trip (`roundtrip/`, 504/504 on x86-64, 480/480 on ARM Cortex-M3, 248/248 on the C28x) tests exactly the first
line.

Sections are not unique: many C programs compile to something that behaves
like b. Correctness fixes *which set* the output must come from: the
**fibre** over b's behaviour. Readability is a free choice *within* that
fibre. This gives the decompiler two jobs with different rules:

- **Correctness** is fixed by the squares and is never traded away.
- **Readability** is an optimization inside the fibre. Every heuristic in
  structuring, naming and type recovery lives here, and a heuristic that
  leaves the fibre is a bug, whatever it does for readability.

## 4. The homotopy view: directed paths between programs

Take programs as points and a correct rewrite as a path from the program
before to the program after. These paths have a direction. Where the program
before has no meaning (§2), the one after may do anything, so a pass can be
walked forwards and, in general, not back: it is a refinement, not an
equivalence. This is the picture of *directed* homotopy.

- **Each pass is a directed path**: a Flow pass, a simplifier rule, a
  structuring step. The property tests (P1, P2) sample it; the proofs in
  `formal/` say it of every run.
- **Some paths can be walked back**: a rename, a rule that keeps every value
  and every undefined case. Programs joined by such paths are the same
  point; these are the ordinary homotopies inside the directed picture.
- **Running passes in sequence is composing paths.** The pipeline is one
  long path from the lifted blocks to the structured C, built from small
  checked steps.
- **Different decompiler versions give different paths from the same
  start.** They end in C programs that each refine the lifted code; on the
  inputs where the code has a meaning, the two agree.
- **A rename is a trivial path.** It changes no observation
  (α-equivalence). The annotation file (`Disasm.Notes`) is a list of such paths,
  applied at the last layer. That is why a checked rename is "correct by
  construction": it never moves the program out of its point.
- **Transport goes one way.** What is shown of every run of the lifted code
  holds of the C too, not the other way round. An annotation attached to a
  stable key (an entry address, a stack slot) is carried along every path
  the decompiler takes, because the key does not change along them. Carrying
  names to another firmware build (SK114.01 → SK114.03) is transport along a
  coarser path: a matching between two binaries whose functions correspond.

**Squares between orders of events.** Two accesses in one order or the other
are two paths. Where the accesses commute (two reads of plain memory) the
square between them is filled and the paths are the same; where they do not
(a read of a device register that changes what the next read gives) there is
a hole, and the order is behaviour. This is what directed homotopy is used
for in the theory of concurrent programs, and the question is the same for
interrupts. Nothing here answers it yet (plan 0.23, 9).

**What of this is in the proofs.** Only whether one program refines another
is ever asked, not in how many ways. So any two paths with the same ends
count as one, nothing is left above the paths, and the picture is a category
whose arrows are ordered by refinement. That needs plain Agda, no paths as a
primitive: neither cubical Agda, whose paths can all be walked back, nor a
directed type theory.

## 5. The annotation layer as a lens

The last layer pairs the program with human knowledge: names, types,
structs, comments. Its interface (`anamorph name sub_3e1234
set_modbus_protocol`) is a **lens** from (program, annotations)
to the printed C:

- `get (p, a)`: print program p with annotations a.
- `put (p, a) c'`: given an edited printout c', return new annotations a'.
  The program part is read-only: no edit to the view can change behaviour.

The lens laws say what "editing the view does what you meant" means:

| Law | Statement | Meaning here |
|---|---|---|
| GetPut | `put (p, a) (get (p, a)) = a` | saving without an edit changes nothing |
| PutGet | `get (p, put (p, a) c') = c'` | after a rename, the output shows exactly that rename |
| PutPut | `put (p, put (p, a) c') c'' = put (p, a) c''` | the last edit wins; edits do not pile up hidden state |

`put` is partial: an edit that would change behaviour (not a rename) or
break scoping (a clash, shadowing, a keyword) is refused with a message.
That refusal is what keeps every accepted edit a trivial path (§4).

The command-line interface is `put` restricted to one edit at a time. A
later editor integration is the full lens.

## 6. Recursion schemes, and the name

Within the tower, two steps have a classic shape:

- **Structuring is an anamorphism** (an unfold): from a seed, the flat
  control-flow graph, it grows a tree of nested `if`s and loops.
- **Printing is a catamorphism** (a fold) of that tree into text.
- Together they form a **hylomorphism**.

Compiling is the fold that flattens structure into bytes. Decompiling
unfolds it back, hence the name: **Anamorph**.

## 7. What this asks of the code

- **One layer, one library boundary.** `core` holds the shared layers;
  `isa-*` hold L1→L2 for each CPU, and depend on nothing else.
- **Every layer has an interpreter**, and every translation has a property
  test that checks its square:

| Square | Test |
|---|---|
| L0 → L2 (x86, Thumb-2, Hexagon) | P4, the lifter against the CPU (Thumb-2, Hexagon: qemu's) |
| L2 → L3 | "lowering keeps the value" |
| L3 → L3 (simplifier) | P1 |
| L4 → L6 (passes, structuring) | P2 (includes random graphs, P5); "structured code" (the goto rewrites); "function graphs are closed" |
| L6 → L7 (printer) | P3, with UBSan |
| L0 → L7 → L0 | the round trip |
| P6 | not a square: propagation stays small (cost, not meaning) |

- **Types make each interpreter total on what can be built.** The typed IR
  rules out ill-formed terms, so the squares only have to
  speak about meaningful programs.
- **Annotations attach to stable keys**, the things that do not move along
  the decompiler's paths (§4), and edits go through `put` (§5).
