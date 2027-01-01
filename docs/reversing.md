# Reversing a firmware, and replacing it

Two jobs, one after the other:

- **Reversing**: from an image nobody has the source of to C that a person
  can read and a description of what the device does. This needs the image,
  the manuals and `anamorph`.
- **Reimplementing**: a new program that is shown to do the same. This needs
  a *rig* as well: something that runs the original on the computer, so that
  the new one can be compared with it on the same inputs.

If you only want to understand a firmware, or repair one function in it, the
first part is all you need.

It is written from doing this on a device with two boards, one with a
Cortex-M3 and one with a TI C28x, which no emulator runs. The rig itself is
not in this repository, since most of it is about that one device. What is
here is how to make one, and what making it taught. Commands of `anamorph` are
described in full in `usage.md`.

> **Warning:** a rig shows that two programs do the same on a model. It does
> not show that either is safe on a device. Do not run a new firmware on
> hardware that can do harm because a rig accepted it (see "Before
> hardware").

## The whole way

Reversing:

1. **Load** the image right: CPU, base address, code that is copied to RAM.
2. **Read** it: names, types, structs and comments, until nothing is left.

Reimplementing:

3. **Run** the original on the computer, in an emulator or as lifted code.
4. **Record** what it puts out, from scenarios of inputs.
5. **Test the rig**: does it find faults, and accept what is right?
6. **Write** the new firmware against the rig, one scenario at a time.
7. **Compare** it with the original on every scenario.
8. **Build** it for the chip, and compare again there.

Reading does not need the rig, but gains from one that is there anyway: a run
shows values, which settles names that were guesses. And what the rig must
model is known only from reading.

Keep the maker's image, and all that is made from it (listings, the C,
lifted code, recordings), out of public repositories. Whether you may
reverse a device, and use what you find, depends on where you are and on its
licence: find out first.

# Reversing

## 1. Load the image

You need the CPU, the address the image is loaded at, and where it starts.

- **The CPU** is printed on the chip. Its manuals are needed anyway: one for
  the instructions, one for the peripherals.
- **The base address** comes from the chip's memory map. It is right when
  calls go to the starts of functions and pointers to strings hit strings.
  On a Cortex-M the first two words are the stack pointer and the reset
  handler. A bootloader often sits before the program, so the base is then
  not the start of the flash.
- **The entry points** are the reset vector and the interrupt vectors.
  Nothing calls a handler, so find where the vectors are written.

```sh
anamorph disasm C28x fw.bin --base 0x3d8000 > fw.asm      # runs of `???`: data, or a wrong guess
anamorph init fw.anamorph.toml C28x fw.bin --base 0x3d8000
anamorph copy 0x3f2000 0x8000 0x400                       # code that is copied to RAM and runs there
anamorph show --out c                                     # all of it as C
```

Look for copied code at once. Time-critical code (control loops, interrupt
handlers) is often copied from flash to RAM by the start code. Without the
`copy` line the most important part of the firmware is missing and nothing
says so, except calls to addresses where there is no code.

Put the notes file under git from the first day.

## 2. Read it

Everything you find out goes into the notes, never into printed C, so the C
can be printed again at any time.

**Begin where the meaning is known from outside**, and follow the data
inwards:

- Peripheral registers have names in the manual. Who writes the PWM? Who
  reads the serial port?
- A documented protocol (Modbus, a register list, a display's commands)
  names variables by the hundred: the table of registers in the firmware is
  the one in the document.
- Strings, error numbers and menu texts.
- Constants: CRC polynomials, filter coefficients, 32768, a sine table.
- Where two boards talk, a name on one side of the link gives the name on
  the other.

**Then the most used first.** A function called from a hundred places makes a
hundred places readable:

```sh
anamorph todo                         # how much is left of each kind
anamorph todo name function           # which, the most used first
anamorph show sub_3e1234
anamorph name sub_3e1234 crc16 crc16:AL length
anamorph type rx_buffer 'u8[256]'
anamorph struct channel 0x20 2:u16:gain 3:i16:offset
anamorph file link/modbus crc16       # its module
```

What made it go well:

- **Find the kernel early.** If there is an RTOS, its few functions (send an
  event, wait, enter a critical section) are called everywhere. Its table of
  tasks gives the structure of the whole program.
- **Types before variables.** One struct on a pointer names a field in every
  function the pointer reaches. An array typed too long hides the variables
  behind it, so check its length against the code's bounds.
- **Modules as soon as they show.** Functions side by side explain each other.
- **Write down what you do not know.** A comment "not known: seems to be a
  filter's state" is worth more than a name that is a guess. Later, a wrong
  name costs more than a missing one. Mark such a thing (`anamorph unclear`),
  and come back to it (`anamorph todo unclear`): an empty `todo` says that all
  has a name, not that all is understood.
- **Use one vocabulary**: the same word for the same thing on every board,
  and the unit in the comment (`0.1 V`, `1/25 V`).
- **Run `anamorph orphans`** after a change of base, copies or types.

# Reimplementing

From here on a rig is needed. It is made for one device, and is a program of
its own beside the notes.

## 3. Run the original

### With an emulator

Where one exists for the CPU (Unicorn or QEMU for ARM, for instance) it runs
the instructions, and you write the rest of the chip. Expect that the ready
machine for your chip lacks what your board needs. A board's EEPROM, clock and
display are often driven by hand on pins, which no general model has. With
Unicorn, a Cortex-M3 image booted with about 700 lines of chip model.

### Without one: lifted code

For many DSPs and older controllers there is no emulator. `anamorph lifted`
fills the gap: it prints each function as C that does what the instructions
do, one after another, on variables that are the CPU's registers. Compiled,
that is the firmware running on your computer.

It is not the C of `anamorph show`. That one is for reading, and has been
through the whole decompiler. Lifted code comes straight from the lifter, so
it has the machine's registers, stack and calls as they are.

You write what it runs on. `roundtrip/lifted.h` gives the operators their
meaning; you define the functions it declares:

| | called for | what yours does |
|---|---|---|
| `rt_load`, `rt_store` | each access to memory | RAM and flash are an array; a peripheral's address goes to its model |
| `rt_lifted_call` | each call, also through a pointer | finds the address in `lifted_functions` |
| `rt_block` | the start of each basic block | counts time, runs the devices, takes interrupts |
| `rt_cpu` | instructions about the CPU itself | interrupts on and off, idle, the task switch |
| `rt_hole` | an instruction that is not lifted | stops, and says which |
| `rt_unknown` | a value the manual leaves open | gives one, and records it |
| `rt_line` | each access and call | nothing, or timing |

A whole example. The function stores, multiplies, and adds 3:

```sh
printf '\x08\x60\x48\x43\x03\x30\x70\x47' > mul.bin
anamorph lifted Thumb2 mul.bin --base 0x1000 --func 0x1000 > lifted.c
gcc -O1 -w -ffp-contract=off -I roundtrip run.c lifted.c -lm -o run && ./run
```

```c
/* run.c */
#include "lifted.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t mem[1 << 16];                    /* the chip's memory */
static u64 *reg(const char *name)
{
    for (const struct lifted_register *r = lifted_registers; r->name; r++)
        if (!strcmp(r->name, name)) return r->value;
    printf("no register %s\n", name); exit(1);
}
u64 rt_load(int bits, u64 at) { u64 v = 0; memcpy(&v, mem + (at & 0xffff), bits / 8); return v; }
void rt_store(int bits, u64 at, u64 v)
{
    printf("store %d bits at 0x%llx: 0x%llx\n", bits, (unsigned long long)at, (unsigned long long)v);
    memcpy(mem + (at & 0xffff), &v, bits / 8);  /* (a device's register: its model is called here) */
}
void rt_lifted_call(u64 at)
{
    for (const struct lifted_function *f = lifted_functions; f->run; f++)
        if (f->at == at) { f->run(); return; }
    printf("call of unknown code at 0x%llx\n", (unsigned long long)at); exit(1);
}
void rt_block(int line) { (void)line; }         /* time passes, interrupts are taken */
void rt_line(int line) { (void)line; }
void rt_cpu(const char *what) { printf("cpu: %s\n", what); }
u64 rt_unknown(const char *what) { printf("unknown: %s\n", what); return 0; }
void rt_hole(const char *what) { printf("not lifted: %s\n", what); exit(1); }

int main(void)
{
    *reg("r0") = 6; *reg("r1") = 0x20;
    rt_lifted_call(0x1000);
    printf("r0 = %llu\n", (unsigned long long)*reg("r0"));
}
```

```
store 32 bits at 0x20: 0x6
r0 = 195
```

For a whole firmware, give every function with `--func` and each copied part
with `--copy`. All functions must be there: a call to one that is missing stops
the run, which is also how you find those you did not know of.

What has to be added to that, for a real one:

- **The stack.** A call's return address is not on the firmware's stack, as
  the C's own calls return. Code that reads it there needs a special case.
- **Time.** Count cycles for each block, from the manual's table. The
  flash's wait states are missing then, so let the run take a factor that
  makes all slower.
- **Interrupts** are taken between blocks: save what the CPU saves, in the
  manual's layout, run the handler, restore. Save the lifter's own variables
  too (the flags' copies).
- **Tasks.** An RTOS switches stacks, which C cannot do. Give each task a
  host stack (a coroutine), and switch between them where the firmware's
  own task switch does.
- **The start code** may use instructions that are not lifted, or wait for
  hardware that is not there. The rig can do its work itself: clear the RAM,
  copy the variables with values, call `main`. Write down that it does.
- **Floats.** Compile with `-ffp-contract=off`, or the host joins operations
  that the chip rounds one by one.

Give `lifted` a directory (`--out`) when it is a whole image: as one file, 6
MB of lifted C took gcc 2.5 GB and 80 s; as 14 files at most 0.4 GB each, and
only what changed is compiled again.

**Is the lifting right?** The rig is only as good as the lifter. The other
CPUs' lifters are tested against the CPU itself or an emulator. For the C28x there is nothing
to test against but the manual and programs compiled by TI's compiler
(`development.md`, "Tests"). A mistake in the lifter would show as a firmware
that misbehaves on its own scenarios, so look at the recordings with the eyes
of someone who knows the device.

### The world around the chip

The firmware needs an outside that answers. Model as little as will do, and
record every access to something that is not modelled, so nothing is missing
in silence.

- Devices on buses: EEPROM, clock, display, with their delays and refusals.
- The other end of each link: a second board's firmware, or a simple stand-in
  that answers as it does.
- **What the firmware controls.** A control loop that gets a fixed
  measurement runs away and stops with a fault. It needs a model of what it
  drives: what it puts out must change what it measures. Simple physics is
  enough to compare two programs, and is not enough to say how the real
  device behaves.

With several boards, run each in turn for less time than one byte takes on
the link. Then bytes arrive when they should, and the run is the same each
time.

## 4. Record and compare

A **scenario** is a text file: what comes in, and when.

```
board com
at 3.0 modbus 01 03 0000 0002
at 4.0 press enter 0.2
at 5.0 adc 4 1200
end 8
```

A **recording** is what the firmware puts out: time, channel, content, one
line each. Record at the border of the chip (bytes sent, pins, PWM, bus
transfers), never the firmware's variables: a new program has none of them.
Record the true state of the modelled world too. A program that measures
wrongly will say that all is well, and only the model knows better.

**The same run twice must give the same bytes.** Without that, no difference
means anything. So no clock of the host, no threads, and a fixed seed for all
that is random.

**Rules** say how each channel is compared. Two right programs never do
everything in the same microsecond:

- States, commands and frames: exactly, in order, each with a tolerance in time.
- Answers: timed from their request, not from the start.
- Measured values: each with a tolerance of its own.
- What is only the original's own way (its tasks, how it sets up the chip): not
  compared.
- A channel that no rule mentions is compared exactly, so that something new
  is never missed.

Each tolerance hides faults smaller than it. Write down how large they are,
and why.

Scenarios to have: power on with empty and with valid settings, every command
of each protocol, unknown commands and bad checksums, each setting changed and
refused, every button, each input out of range, the other board silent, power
lost and back, and each fault the firmware knows. The list of functions in
the notes shows what no scenario has reached yet.

## 5. Test the rig

Before a new firmware is judged by it, show that the rig can judge:

- **Faults are found.** Change one constant in a copy of the image (a dead
  time, a reply, a voltage 2 % off) and compare. The difference must show, in
  the channels where it should and in no others.
- **What is right is accepted.** The original made 2 % and 5 % slower must
  give no difference. Otherwise the rules ask for the original's exact speed,
  which no rewrite has.
- **The comparer compares.** Make a recording end early, or lack a channel.
  One of our comparers once found no differences because it did not find the
  end of a recording, and so looked at nothing.

Make this a script, and run it after each change to the rig.

## 6. Write the new firmware

### How it meets the rig

| border | the new firmware is | good for | not tested |
|---|---|---|---|
| devices | a library for the host: bytes, pins, transfers | logic and protocols; any language | its drivers |
| registers | a library for the host that reads and writes the chip's registers by address | control code, and its own drivers | the chip's compiler, its real timing |
| image | built for the chip, run as the original is | the last check | real hardware |

Choose devices for a board that talks and shows, and registers where the
timing of PWM and ADC is the point. The library gives the rig a few
functions, and gets a table of hooks. For registers that is all there is:

```c
struct host {                            /* from the rig */
    void *ctx;
    uint64_t (*cycles)(void *ctx);
    uint16_t (*read)(void *ctx, uint32_t address);
    void (*write)(void *ctx, uint32_t address, uint16_t value);
    void (*spend)(void *ctx, uint32_t cycles);     /* this much work was done */
};
void fw_start(const struct host *);      /* power on: all state begins anew */
void fw_idle(void);                      /* the main loop's work, called again and again */
void fw_interrupt(int number);
```

Put the two accesses to registers behind two functions in the new firmware.
In the rig they call the hooks, on the chip they are a load and a store, and
all the rest of the source is the same in both builds. Never let a wait loop
depend on anything but a register or the time.

### Or one function at a time

`anamorph replace` puts one changed function back into the image, and the rest
stays as it is. The changed image runs in the rig as the original does. This
is the way for a repair or a small change, or to try one rewritten algorithm
among all the old code. A whole new firmware is easier from nothing, since the
old one's memory layout and tasks are then no concern.

### The order

1. **Write down what it must do**, from the notes and the recordings: states
   and what moves between them, protocols, limits and what happens at each,
   the settings and their ranges. Write from that, not from the decompiled C.
   Then the new one is not a copy, with the old one's habits and bugs.
2. **An empty one** that starts, does nothing, and runs in the rig. Every
   scenario now differs: that is the list of work.
3. **Safe at rest.** Every output in its safe state from the first
   microsecond, and every fault leads there. Before anything is turned on.
4. **One link**: answer the other side with fixed values, then true ones.
5. **Measuring**: the values it reports against the model's true ones.
6. **States**, one transition at a time, a scenario for each.
7. **Control loops**, slow ones before fast ones.
8. **The rest**: settings kept over a power cut, menus, the rare commands.

After each step run the scenarios that should pass by now, and keep those
that do passing.

## 7. Compare the new with the old

One command runs both on every scenario and compares. In the rig this was
written from:

```sh
python3 rig.py run --native libnew.so scenarios/boot.scn      # just look at it
python3 rig.py check --native libnew.so scenarios/boot.scn    # against the original
python3 rig.py check --native libnew.so                       # on every scenario
```

Take the **first** difference in time, and leave the rest: most of them follow
from it. For each, decide which of these it is:

- **The new one is wrong.** Correct it. If no scenario was about this, write
  one.
- **The original is wrong**, and the new one is meant to differ. Write the
  difference down in a list with the reason, and a rule for that channel in
  that scenario only.
- **Both are right.** The rule is too strict. Widen it for that one value, and
  run the rig's own tests again: the planted faults must still be found.
- **The rig is wrong.** Correct the model, and record the original again.

Never widen a rule only to make a difference go away.

Then go beyond the scenarios: the new one 5 % slower, the new one joined to
the **original** of the other board (they will meet in the field), two of the
same device where they can be joined, and long runs for counters that wrap.

No differences means: the same on these scenarios, on this model, within
these tolerances. Say it that way.

## 8. Build it for the chip

The library was compiled for the host, so what can still go wrong is what
differs there:

- `int` has 16 bits on some chips, and on the C28x `char` has 16 too. Use
  `stdint.h`, have no `uint8_t` on the C28x, and mind shifts and products.
- Floats: a chip with only 32-bit floats has slow doubles, and other rounding.
- Interrupts can now come inside the main loop. In the rig's library they came
  between its calls. Everything both use needs `volatile` and a critical
  section.
- Time is real: measure the worst case of the fastest interrupt.
- RAM and stack have an end.

So run the image as well. With an emulator, it takes the original's place in
the rig. Without one, lift the new image just as the original was lifted. The
rig needs this image's function list, start address, vectors and task switch
then, in place of the original's. (This last step, a whole new C28x image
lifted and compared, we have not done yet. Changed copies of the original we
have.) `roundtrip/functions.py` and `roundtrip/functions_c28x.py` compare
single functions of an image with their C.

## Before hardware

What a rig cannot show: real timing, noise, temperature, parts that age, a
power stage that is not the model, faults in the chip's manual, interrupts at
moments no scenario had. So, on a bench:

1. **Listen to the original first.** Record a real device's links, without
   sending, and compare with the rig's recording. This says how much the rig
   can be believed, and it costs no risk.
2. Keep a way back: the original image and its settings read out, and a
   programmer that works on that board.
3. The new firmware on a board whose power stage has no supply: look at every
   output with a scope, at start, at reset and with the debugger halted.
4. Then a supply limited in current, at a low voltage, with a dummy load.
5. Each protection made to trip, before anything depends on it. What the
   hardware protects by itself should be known by now: do not count on
   software alone.

Devices with mains voltage, large batteries or heat can kill or start a fire,
and may need approval before they are connected to a grid. That is work for
people qualified for it, and no result of a rig takes its place.

## Checklist

Reversing:

- [ ] Base address and copied code are right; the vectors are found
- [ ] `anamorph todo` is empty, and what is not understood is marked

Reimplementing:

- [ ] The original runs in the rig to the end of every scenario
- [ ] Two runs give the same bytes
- [ ] Planted faults are found; the original, a little slower, is accepted
- [ ] What the rig guesses or lacks is written down
- [ ] The new firmware gives no difference, or only those on the list
- [ ] Also joined to the original of each other board
- [ ] Also as the image built for the chip
- [ ] A real device's recording agrees with the rig
