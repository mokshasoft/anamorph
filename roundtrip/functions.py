#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Is the C of an image's functions what the image does? (ARM Cortex-M)

The round trips test programs we compile. This takes any image and the
directory its functions were decompiled to, and runs each function twice in
an emulator: the machine code, and its C compiled again. Both start from the
same random registers and memory. Then compared are

  - the result;
  - all memory written, but for the stack;
  - every access to a device, in order: address, width and value. Reads are
    answered from one random stream;
  - calls that lead out of the image (a random function pointer): where to.
    They return the same random values to both.

Functions are called as the image has them, also from the C: so a function
is tested alone, and a wrong one is the one named. Memory is made when it is
touched, with contents that depend on the address and the test only, so any
number works as a pointer.

What this cannot show: code no random input reaches (the last column says how
much of the compiled C ran), interrupts, time.

    functions.py IMAGE.bin --base 0xHEX --dec DIR [--func 0xHEX ...]
                 [--tests N] [--jobs N] [--all] [--show TEST]

DIR is what `anamorph decompile Thumb2 IMAGE.bin --base 0xHEX --out DIR ...`
wrote. Needs Python's unicorn, arm-none-eabi-gcc. What it prints is about
the image: it belongs where the image belongs.
"""
import argparse
import collections
import concurrent.futures as cf
import os
import random
import re
import subprocess
import sys
import tempfile

import unicorn as U
from unicorn import arm_const as A

HERE = os.path.dirname(os.path.abspath(__file__))
INCLUDE = os.environ.get('FWDEC_DIR') or os.path.join(HERE, '..', 'include')
# (no IT blocks: after a load in one from memory made when it is touched,
# unicorn 2.1.4 sometimes runs astray; the same machine code is right once a
# hook watches the reads. bugs/README.md, "Looked at, and not here")
CC = ['arm-none-eabi-gcc', '-mcpu=cortex-m3', '-mthumb', '-mlong-calls', '-std=gnu11', '-O1', '-w', '-ffreestanding',
      '-fno-if-conversion', '-fno-if-conversion2', '-fwrapv', '-fno-strict-aliasing', '-fno-delete-null-pointer-checks', '-ffp-contract=off', f'-I{INCLUDE}']
NEW = 0x10000000                # the compiled C
BACK = 0x18000000               # where a function returns to
STACK, STACK_SIZE = 0x30000000, 0x40000
# The C's shared stack (stack_, stack_sp: frames whose address escapes) in the
# same memory, below the compiled C's own; what it finds there is the same (a
# multiple of 256 below, 'run'). Its stack pointer is a variable at the bottom.
SHARED, SHARED_SP = STACK + STACK_SIZE - 0x400 - 0x20000, STACK
DEVICES = [(0x40000000, 0x20000000), (0xE0000000, 0x100000)]
PAGE = 0x1000
LIMIT = 60000                   # instructions; a function that waits for an interrupt never ends
ARGS = [A.UC_ARM_REG_R0, A.UC_ARM_REG_R1, A.UC_ARM_REG_R2, A.UC_ARM_REG_R3]
SAVED = [A.UC_ARM_REG_R4, A.UC_ARM_REG_R5, A.UC_ARM_REG_R6, A.UC_ARM_REG_R7,
         A.UC_ARM_REG_R8, A.UC_ARM_REG_R9, A.UC_ARM_REG_R10, A.UC_ARM_REG_R11, A.UC_ARM_REG_R12]


def number(rnd, plain):
    """A word of the kind programs have."""
    k = rnd.random()
    if k < plain:
        return rnd.choice((0, 0, 1, 2, 3, rnd.randrange(16), rnd.randrange(256)))
    if k < plain + 0.2:
        return 0x20000000 + rnd.randrange(0, 0x10000, 4)
    if k < plain + 0.3:
        return rnd.choice((0xffffffff, 0x80000000, 0x7fffffff, 0xffff, 0x8000, 0x01010101))
    v = rnd.getrandbits(32)
    # (a device takes no access that is not aligned)
    return v & ~3 if any(at <= v < at + size for at, size in DEVICES) else v


class Machine:
    """One function's code, original or compiled, in the image's memory."""

    def __init__(self, image, base, new, takes):
        self.uc = uc = U.Uc(U.UC_ARCH_ARM, U.UC_MODE_THUMB | U.UC_MODE_MCLASS)
        uc.ctl_set_cpu_model(A.UC_CPU_ARM_CORTEX_M3)
        self.low, self.image = base & -PAGE, b'\xff' * (base % PAGE) + image
        self.image += b'\xff' * (-len(self.image) % PAGE)
        uc.mem_map(self.low, len(self.image), U.UC_PROT_ALL)
        uc.mem_write(self.low, self.image)
        self.code_end = NEW + (len(new) + PAGE - 1) // PAGE * PAGE
        if new:
            uc.mem_map(NEW, self.code_end - NEW, U.UC_PROT_ALL)
            uc.mem_write(NEW, new)
        uc.mem_map(BACK, PAGE, U.UC_PROT_ALL)
        uc.mem_map(STACK, STACK_SIZE, U.UC_PROT_READ | U.UC_PROT_WRITE)
        for at, size in DEVICES:
            uc.mmio_map(at, size, self.read, at, self.write, at)
        uc.hook_add(U.UC_HOOK_MEM_READ_UNMAPPED | U.UC_HOOK_MEM_WRITE_UNMAPPED, self.touch)
        uc.hook_add(U.UC_HOOK_MEM_FETCH_UNMAPPED | U.UC_HOOK_MEM_FETCH_PROT, self.leave)
        uc.hook_add(U.UC_HOOK_INTR, self.interrupt)
        uc.hook_add(U.UC_HOOK_MEM_WRITE, self.patched, begin=self.low, end=self.low + len(self.image) - 1)
        uc.hook_add(U.UC_HOOK_BLOCK, self.block, begin=NEW, end=max(NEW, self.code_end - 1))
        for at, names in takes.items():
            uc.hook_add(U.UC_HOOK_CODE, self.enter, names, begin=at, end=at)
        self.pages, self.ran, self.dirty = {}, set(), False

    def contents(self, page):
        rnd = random.Random(f'{self.seed} {page:x}')
        return b''.join(number(rnd, self.plain).to_bytes(4, 'little') for _ in range(PAGE // 4))

    def touch(self, uc, _kind, at, size, _value, _data):
        for page in {at & -PAGE, (at + size - 1) & 0xffffffff & -PAGE}:
            if page not in self.pages:
                try:
                    uc.mem_map(page, PAGE, U.UC_PROT_READ | U.UC_PROT_WRITE)
                except U.UcError:       # the other half of an access across an edge
                    continue
                self.pages[page] = self.contents(page)
                uc.mem_write(page, self.pages[page])
        return True

    def read(self, _uc, offset, size, at):
        # (the k-th read of an address: not the k-th read of all, so that two
        # reads in another order are only that)
        self.reads[at + offset] += 1
        rnd = random.Random(f'{self.seed} {at + offset:x} {self.reads[at + offset]}')
        v = rnd.choice((0, 0xffffffff, rnd.getrandbits(32), rnd.getrandbits(32))) & (1 << 8 * size) - 1
        self.log.append(('read', at + offset, size, v))
        return v

    def write(self, _uc, offset, size, value, at):
        self.log.append(('write', at + offset, size, value & (1 << 8 * size) - 1))

    def enter(self, uc, _at, _size, names):
        """A function starts. What a register that is not among its
        parameters holds then, the compiled C cannot know, and some
        functions depend on it (a variable never set): it gets what the
        original had at this call."""
        others = [r for k, r in enumerate(ARGS) if f'r{k}' not in names]
        if self.follow is None:
            self.left.append([uc.reg_read(r) for r in others])
        elif self.follow:
            for r, v in zip(others, self.follow.popleft()):
                uc.reg_write(r, v)

    def patched(self, *_a):
        self.dirty = True

    def block(self, _uc, at, size, _data):
        self.ran.update(range(at, at + size, 2))

    def leave(self, uc, _kind, at, _size, _value, _data):
        self.event = ('call', at & ~1)
        uc.emu_stop()
        return False

    def interrupt(self, uc, number, _data):
        self.event = ('exception', number)
        uc.emu_stop()

    def run(self, entry, seed, names, follow=None):
        """With follow: what 'left' was in the original's run."""
        self.left, self.follow = [], None if follow is None else collections.deque(follow)
        uc = self.uc
        self.seed, rnd = seed, random.Random(f'{seed} in')
        self.plain = rnd.choice((0.2, 0.5, 0.65))
        self.reads, self.outside = collections.Counter(), random.Random(f'{seed} out')
        self.log, self.event = [], None
        for page in self.pages:
            uc.mem_unmap(page, PAGE)
        self.pages = {}
        if self.dirty:
            uc.mem_write(self.low, self.image)
            uc.ctl_flush_tb()
            self.dirty = False
        uc.mem_write(STACK, b''.join(number(rnd, self.plain).to_bytes(4, 'little') for _ in range(64)) * (STACK_SIZE // 256))
        uc.mem_write(SHARED_SP, SHARED.to_bytes(4, 'little'))
        uc.reg_write(A.UC_ARM_REG_CPSR, 0x01000000)
        uc.reg_write(A.UC_ARM_REG_PRIMASK, 0)
        # (the C starts a variable that is read before it is set at 0)
        for k, r in enumerate(ARGS):
            v = number(rnd, self.plain)
            uc.reg_write(r, v if f'r{k}' in names else 0)
        self.args = [uc.reg_read(r) for r in ARGS]
        for r in SAVED:
            uc.reg_write(r, 0)
        uc.reg_write(A.UC_ARM_REG_SP, STACK + STACK_SIZE - 0x400)
        uc.reg_write(A.UC_ARM_REG_LR, BACK | 1)
        pc, end = entry, None
        while end is None:
            self.event = None
            try:
                uc.emu_start(pc | 1, BACK, count=LIMIT)
            except U.UcError as e:
                if self.event is None:
                    end = f'stops: {e}'
                    break
            if self.event and self.event[0] == 'call':
                # out of the image: the same answer for both
                self.log.append(self.event)
                for r in ARGS + [A.UC_ARM_REG_R12]:
                    uc.reg_write(r, number(self.outside, self.plain))
                pc = uc.reg_read(A.UC_ARM_REG_LR) & ~1
                if pc == BACK:
                    end = 'returns'
            elif self.event:
                self.log.append(self.event)
                end = f'exception {self.event[1]}'
            else:
                end = 'returns' if uc.reg_read(A.UC_ARM_REG_PC) & ~1 == BACK else 'goes on'
            if len(self.log) > 20000:
                end = 'goes on'
        return end, uc.reg_read(ARGS[0]), uc.reg_read(ARGS[1])

    def memory(self):
        """What is written: address -> word, but for the stack."""
        out = {}
        for page, before in self.pages.items():
            now = bytes(self.uc.mem_read(page, PAGE))
            if now != before:
                out.update({page + i: now[i:i + 4] for i in range(0, PAGE, 4) if now[i:i + 4] != before[i:i + 4]})
        if self.dirty:
            now = bytes(self.uc.mem_read(self.low, len(self.image)))
            out.update({self.low + i: now[i:i + 4] for i in range(0, len(now), 4) if now[i:i + 4] != self.image[i:i + 4]})
        return out


def parameters(header):
    """Of each function: the names of its parameters."""
    return {int(m[1], 16): re.findall(r'(\w+)(?=[,)])', m[2]) for m in re.finditer(r'^[^#\n]*\bsub_([0-9a-f]+)(\(.*\));$', header, re.M)}


def in_order(log):
    """The events with each run of reads sorted: C does not say which side
    of an operator is read first."""
    out, run = [], []
    for e in log + [None]:
        if e and e[0] == 'read':
            run.append(e)
        else:
            out += sorted(run) + ([e] if e else [])
            run = []
    return out


def stack_address(v):
    return STACK <= v < STACK + STACK_SIZE


def compiled(a, v, d):
    """The C of one function as code at NEW; every other function and all
    variables where the image has them. Or an error."""
    text = open(os.path.join(a.dec, f'0x{v:x}.c')).read()
    if '/* Assembly' in text:
        return None, 0, 'printed as assembly: its own bits', set()
    # an array in RAM is no volatile; here its index is any number, so it is
    text = re.sub(r'^(#define (?:rec|arr)_\w+ \(\()', r'\1volatile ', text, flags=re.M)
    c = os.path.join(d, f'{v:x}.c')
    open(c, 'w').write(text)
    header = open(os.path.join(a.dec, 'image.h')).read()
    if re.search(rf'^fw_ret sub_{v:x}\(', text, re.M):
        return None, 0, 'several results', set()
    several = set(re.findall(r'^fw_ret (sub_[0-9a-f]+)\(', header, re.M))
    if several & set(re.findall(r'\bsub_[0-9a-f]+\b', text)):
        return None, 0, 'calls a function with several results', set()
    o, exe, bin_ = (os.path.join(d, f'{v:x}.{e}') for e in ('o', 'elf', 'bin'))
    names = set(re.findall(r'\b(?:sub|g|rom)_[0-9a-f]+\b', text)) - {f'sub_{v:x}'}
    defs = [f'-Wl,--defsym,{n}=0x{int(n.split("_")[1], 16) | n.startswith("sub_"):x}' for n in names]
    p = subprocess.run([*CC, f'-I{a.dec}', '-nostdlib', f'-Wl,-Ttext={NEW:#x}', f'-Wl,-e,sub_{v:x}', '-Wl,--defsym,abort=0x1c000001',
                        f'-Wl,--defsym,stack_={STACK:#x}', f'-Wl,--defsym,stack_sp={SHARED_SP:#x}',
                        *defs, c, '-lgcc', '-o', exe], capture_output=True, text=True)
    if p.returncode:
        return None, 0, 'does not compile: ' + next((l for l in p.stderr.splitlines() if 'error' in l or 'undefined' in l), p.stderr)[:150], set()
    subprocess.run(['arm-none-eabi-objcopy', '-O', 'binary', exe, bin_], check=True)
    syms = subprocess.run(['arm-none-eabi-nm', '-S', exe], capture_output=True, text=True).stdout
    m = re.search(rf'^([0-9a-f]+) ([0-9a-f]+) . sub_{v:x}$', syms, re.M)
    code = open(bin_, 'rb').read()
    for f in (o, exe, bin_):
        if os.path.exists(f):
            os.remove(f)
    return code, (int(m[1], 16) & ~1, int(m[2], 16)), re.search(rf'^(.*) \**sub_{v:x}\(', text, re.M)[1], {int(n[4:], 16) for n in names if n.startswith('sub_')}


def difference(old, new, ret):
    """What one test shows: None if the same, else what is not."""
    (end0, a0, b0, mem0, log0), (end1, a1, b1, mem1, log1) = old, new
    if 'goes on' in (end0, end1):       # (the compiled C takes other time)
        n = min(len(log0), len(log1))
        # (and no run of reads cut in two)
        while n and n < max(len(log0), len(log1)) and 'read' in (log0[n - 1][0], log1[n - 1][0]):
            n -= 1
        log0, log1 = log0[:n], log1[:n]
    log0, log1 = in_order(log0), in_order(log1)
    for k, (x, y) in enumerate(zip(log0 + [None], log1 + [None])):
        if x != y and not (x and y and x[:3] == y[:3] and x[0] == 'write' and stack_address(x[3]) and stack_address(y[3])):
            return f'event {k}: {shown(x)}, C: {shown(y)}'
    if 'goes on' in (end0, end1):
        return None
    if end0 != end1:
        return f'{end0}, C: {end1}'
    for at in sorted(mem0.keys() | mem1.keys()):
        x, y = mem0.get(at), mem1.get(at)
        if x != y and not (x and y and stack_address(int.from_bytes(x, 'little')) and stack_address(int.from_bytes(y, 'little'))):
            return f'memory {at:#x}: {word(x)}, C: {word(y)}'
    if ret != 'void':
        bits = {'uint8_t': 8, 'int8_t': 8, 'uint16_t': 16, 'int16_t': 16}.get(ret, 32)
        if (a0 ^ a1) & (1 << bits) - 1 and not (stack_address(a0) and stack_address(a1)):
            return f'result {a0:#x}, C: {a1:#x}'
        if ret in ('uint64_t', 'int64_t') and b0 != b1:
            return f'upper result {b0:#x}, C: {b1:#x}'
    return None


def word(b):
    return 'unchanged' if b is None else f'{int.from_bytes(b, "little"):#x}'


def shown(e):
    if e is None:
        return 'nothing more'
    return f'{e[0]} {e[1]:#x}' + (f' ({8 * e[2]} bits) {e[3]:#x}' if len(e) > 2 else '')


def one(a, image, v):
    with tempfile.TemporaryDirectory() as d:
        code, at, ret, calls = compiled(a, v, d)
    if code is None:
        return v, 'not tested', ret, 0, 0
    takes = parameters(open(os.path.join(a.dec, 'image.h')).read())
    used = {f: takes[f] for f in calls - {v} if f in takes}
    fresh = lambda: [(Machine(image, a.base, b'', used), v), (Machine(image, a.base, code, used), at[0])]
    machines, ran = fresh(), set()
    ends, bad, other = collections.Counter(), None, False

    def both(t):
        seen = []
        for m, entry in machines:
            end, r0, r1 = m.run(entry, f'{v:x} {t}', takes[v], machines[0][0].left if seen else None)
            seen.append((end, r0, r1, m.memory(), m.log))
            if a.show is not None:
                print('\nC:' if len(seen) == 2 else 'original:', ', '.join(f'{k} {x:#x}' for k, x in zip(('r0', 'r1', 'r2', 'r3'), m.args)))
                print(''.join(f'  {shown(e)}\n' for e in m.log) + f'  {end}: r0 {r0:#x}, r1 {r1:#x}')
                print(''.join(f'  memory {at:#x}: {word(x)}\n' for at, x in sorted(seen[-1][3].items())))
        return seen

    for t in range(a.tests) if a.show is None else [a.show]:
        seen = both(t)
        ends[seen[0][0].split(':')[0]] += 1
        if seen[0][0].startswith(('stops', 'exception')):
            continue                    # (an input the function was not made for)
        bad = difference(*seen, ret)
        if bad:
            # Unicorn sometimes executes a device's read twice, depending on
            # what it ran before. A difference in the code is there again on
            # new machines.
            ran |= machines[1][0].ran
            machines = fresh()
            seen = both(t)
            bad = difference(*seen, ret)
        other |= not bad and seen[0][4] != seen[1][4] and in_order(seen[0][4]) == in_order(seen[1][4])
        if bad:
            bad = f'test {t}: {bad}'
            break
    lo, size = at
    ran = len([x for x in ran | machines[1][0].ran if lo <= x < lo + size]) * 2
    if bad:
        return v, 'DIFFERS', bad, ran, size
    if not ends['returns'] + ends['goes on']:
        return v, 'not tested', 'no input it takes: ' + ', '.join(ends), ran, size
    return v, 'same but for the order of reads' if other else 'same', ', '.join(f'{k} {n}' for k, n in sorted(ends.items())), ran, size


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('image')
    ap.add_argument('--base', type=lambda s: int(s, 16), required=True)
    ap.add_argument('--dec', required=True)
    ap.add_argument('--func', type=lambda s: int(s, 16), action='append')
    ap.add_argument('--tests', type=int, default=30)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--all', action='store_true', help='a line for every function, not only for those that differ')
    ap.add_argument('--show', type=int, metavar='TEST', help='print all that one test of one function does')
    a = ap.parse_args()
    image = open(a.image, 'rb').read()
    funcs = a.func or sorted(int(f[2:-2], 16) for f in os.listdir(a.dec) if re.fullmatch(r'0x[0-9a-f]+\.c', f))
    count, ran, size = collections.Counter(), 0, 0
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        for fu in cf.as_completed([ex.submit(one, a, image, v) for v in funcs]):
            v, what, why, r, s = fu.result()
            count[what] += 1
            ran, size = ran + r, size + s
            if not what.startswith('same') or a.all:
                print(f'{v:#x} {what}: {why}' + (f' [{100 * r // s}% ran]' if s else ''), flush=True)
    print('summary: ' + ', '.join(f'{k} {n}' for k, n in count.most_common()) + f' (of {len(funcs)}); {100 * ran // max(size, 1)}% of the compiled C ran')
    sys.exit(1 if count['DIFFERS'] else 0)


if __name__ == '__main__':
    main()
