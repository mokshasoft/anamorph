#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Is the C of an image's functions what the image does? (ARM Cortex-M, x86-64)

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

    functions.py IMAGE.bin --base 0xHEX --dec DIR [--arch arm|x86]
                 [--func 0xHEX ...] [--tests N] [--jobs N] [--all] [--show TEST]
    functions.py --arch x86 --programs DIR...     what run.py left in its --out

DIR is what `anamorph decompile Thumb2 IMAGE.bin --base 0xHEX --out DIR ...`
wrote. Needs Python's unicorn and the CPU's gcc. What it prints is about
the image: it belongs where the image belongs.
"""
import argparse
import collections
import concurrent.futures as cf
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

import unicorn as U
from unicorn import arm_const as A
from unicorn import x86_const as X

HERE = os.path.dirname(os.path.abspath(__file__))
INCLUDE = os.environ.get('FWDEC_DIR') or os.path.join(HERE, '..', 'include')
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
C_FLAGS = ['-std=gnu11', '-O1', '-w', '-ffreestanding', '-fwrapv', '-fno-strict-aliasing', '-fno-delete-null-pointer-checks', '-ffp-contract=off', f'-I{INCLUDE}']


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


class Thumb:
    """A Cortex-M3: devices are where the architecture has them."""
    prefix = 'arm-none-eabi-'
    # (no IT blocks: after a load in one from memory made when it is touched,
    # unicorn 2.1.4 sometimes runs astray; the same machine code is right once a
    # hook watches the reads. bugs/README.md, "Looked at, and not here")
    cc = ['arm-none-eabi-gcc', '-mcpu=cortex-m3', '-mthumb', '-mlong-calls', '-fno-if-conversion', '-fno-if-conversion2', *C_FLAGS]
    step, bit, devices, word = 2, 1, DEVICES, 4         # bit: of a code address
    shared = SHARED
    args = [(f'r{k}', getattr(A, f'UC_ARM_REG_R{k}')) for k in range(4)]
    floats = []
    saved = [getattr(A, f'UC_ARM_REG_R{k}') for k in range(4, 13)]
    given = [r for _n, r in args] + [A.UC_ARM_REG_R12]  # what a call outside leaves anything in
    unpassed = [A.UC_ARM_REG_R12]   # what a call changes, and passes nothing in
    pc = A.UC_ARM_REG_PC
    script = f'-Wl,-Ttext={NEW:#x}'

    @staticmethod
    def new():
        uc = U.Uc(U.UC_ARCH_ARM, U.UC_MODE_THUMB | U.UC_MODE_MCLASS)
        uc.ctl_set_cpu_model(A.UC_CPU_ARM_CORTEX_M3)
        return uc

    @staticmethod
    def enter(uc):
        uc.reg_write(A.UC_ARM_REG_CPSR, 0x01000000)
        uc.reg_write(A.UC_ARM_REG_PRIMASK, 0)
        uc.reg_write(A.UC_ARM_REG_SP, STACK + STACK_SIZE - 0x400)
        uc.reg_write(A.UC_ARM_REG_LR, BACK | 1)

    @staticmethod
    def come_back(uc):
        """From a call that led out of the image: where to."""
        return uc.reg_read(A.UC_ARM_REG_LR) & ~1

    @staticmethod
    def results(uc):
        """The result, its upper half, and a float's bits."""
        return uc.reg_read(A.UC_ARM_REG_R0), uc.reg_read(A.UC_ARM_REG_R1), 0


class X86:
    """x86-64, System V. It has no devices: what is volatile is memory."""
    prefix = ''
    cc = ['gcc', '-fcf-protection=none', '-fno-stack-protector', '-fno-pie', '-no-pie', '-static', '-fno-asynchronous-unwind-tables', *C_FLAGS]
    step, bit, devices, word = 1, 0, [], 8
    # (the stack pointer on entry is 8 past a multiple of 16)
    shared = SHARED - 8
    args = [(n, getattr(X, f'UC_X86_REG_{n.upper()}')) for n in ('rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9')]
    floats = [(f'xmm{k}', getattr(X, f'UC_X86_REG_XMM{k}')) for k in range(8)]
    saved = [getattr(X, f'UC_X86_REG_{n}') for n in ('RAX', 'RBX', 'RBP', 'R10', 'R11', 'R12', 'R13', 'R14', 'R15')]
    # (a function that sets al only gives the rest of rax as it was)
    unpassed = [X.UC_X86_REG_RAX, X.UC_X86_REG_R10, X.UC_X86_REG_R11]
    given = [r for _n, r in args] + unpassed
    pc = X.UC_X86_REG_RIP
    script = '-Wl,-T,at.ld'

    @staticmethod
    def new():
        return U.Uc(U.UC_ARCH_X86, U.UC_MODE_64)

    @staticmethod
    def enter(uc):
        uc.reg_write(X.UC_X86_REG_EFLAGS, 0x202)
        sp = STACK + STACK_SIZE - 0x400 - 8
        uc.mem_write(sp, BACK.to_bytes(8, 'little'))
        uc.reg_write(X.UC_X86_REG_RSP, sp)

    @staticmethod
    def come_back(uc):
        sp = uc.reg_read(X.UC_X86_REG_RSP)
        uc.reg_write(X.UC_X86_REG_RSP, sp + 8)
        return int.from_bytes(uc.mem_read(sp, 8), 'little')

    @staticmethod
    def results(uc):
        return uc.reg_read(X.UC_X86_REG_RAX), 0, uc.reg_read(X.UC_X86_REG_XMM0) & (1 << 64) - 1


CPUS = {'arm': Thumb, 'x86': X86}


def float_bits(rnd, double):
    v = rnd.choice((0.0, 1.0, -1.0, 0.5, rnd.uniform(-10, 10), rnd.uniform(-1e6, 1e6), 1e30, float('inf'), float('nan')))
    return int.from_bytes(struct.pack('<d' if double else '<f', v), 'little')


class Machine:
    """One function's code, original or compiled, in the image's memory."""

    def __init__(self, cpu, image, base, new, takes):
        self.cpu, self.uc = cpu, cpu.new()
        uc = self.uc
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
        for at, size in cpu.devices:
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
        for page in {at & -PAGE, (at + size - 1) & (1 << 8 * self.cpu.word) - 1 & -PAGE}:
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
        others = [r for n, r in self.cpu.args + self.cpu.floats if n not in names and n + 'd' not in names] + self.cpu.unpassed
        if self.follow is None:
            self.left.append([uc.reg_read(r) for r in others])
        elif self.follow:
            for r, v in zip(others, self.follow.popleft()):
                uc.reg_write(r, v)

    def patched(self, *_a):
        self.dirty = True

    def block(self, _uc, at, size, _data):
        self.ran.update(range(at, at + size, self.cpu.step))

    def leave(self, uc, _kind, at, _size, _value, _data):
        self.event = ('call', at & ~self.cpu.bit)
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
        uc.mem_write(SHARED_SP, self.cpu.shared.to_bytes(self.cpu.word, 'little'))
        # (the C starts a variable that is read before it is set at 0)
        for n, r in self.cpu.args:
            v = number(rnd, self.plain)
            # (some wider than an address anything is at; most not, as they
            # may be pointers)
            if self.cpu.word == 8 and rnd.random() < 0.2:
                v = rnd.choice((v - (1 << 32) & (1 << 64) - 1, rnd.getrandbits(64)))
            uc.reg_write(r, v if n in names else 0)
        for n, r in self.cpu.floats:
            uc.reg_write(r, float_bits(rnd, n + 'd' in names) if n in names or n + 'd' in names else 0)
        self.args = [(n, uc.reg_read(r)) for n, r in self.cpu.args]
        for r in self.cpu.saved:
            uc.reg_write(r, 0)
        self.cpu.enter(uc)
        pc, end = entry, None
        while end is None:
            self.event = None
            try:
                uc.emu_start(pc | self.cpu.bit, BACK, count=LIMIT)
            except U.UcError as e:
                if self.event is None:
                    end = f'stops: {e}'
                    break
            if self.event and self.event[0] == 'call':
                # out of the image: the same answer for both
                self.log.append(self.event)
                for r in self.cpu.given:
                    uc.reg_write(r, number(self.outside, self.plain))
                try:
                    pc = self.cpu.come_back(uc)
                except U.UcError as e:  # (the stack pointer is anywhere)
                    end = f'stops: {e}'
                else:
                    if pc == BACK:
                        end = 'returns'
            elif self.event:
                self.log.append(self.event)
                end = f'exception {self.event[1]}'
            else:
                end = 'returns' if uc.reg_read(self.cpu.pc) & ~self.cpu.bit == BACK else 'goes on'
            if len(self.log) > 20000:
                end = 'goes on'
        return end, self.cpu.results(uc)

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
    # (what is passed there the original has on the machine's stack, where C
    # may put none of it: both sides have to be decompiled)
    if a.arch == 'x86' and re.search(r'on the shared stack: (?:it calls a function on|one on the shared stack calls it with|an address of its incoming)', text):
        return None, 0, 'arguments on the shared stack', set()
    several = set(re.findall(r'^fw_ret (sub_[0-9a-f]+)\(', header, re.M))
    if several & set(re.findall(r'\bsub_[0-9a-f]+\b', text)):
        return None, 0, 'calls a function with several results', set()
    o, exe, bin_ = (os.path.join(d, f'{v:x}.{e}') for e in ('o', 'elf', 'bin'))
    names = set(re.findall(r'\b(?:sub|g|rom)_[0-9a-f]+\b', text)) - {f'sub_{v:x}'}
    cpu = CPUS[a.arch]
    defs = [f'-Wl,--defsym,{n}=0x{int(n.split("_")[1], 16) | cpu.bit * n.startswith("sub_"):x}' for n in names]
    open(os.path.join(d, 'at.ld'), 'w').write(f'SECTIONS {{ . = {NEW:#x}; .text : {{ *(.text*) }} .rodata : {{ *(.rodata*) }} .data : {{ *(.data*) *(.bss*) }}\n/DISCARD/ : {{ *(.note*) *(.comment) *(.eh_frame*) }} }}\n')
    p = subprocess.run([*cpu.cc, f'-I{a.dec}', '-nostdlib', cpu.script, f'-Wl,-e,sub_{v:x}', f'-Wl,--defsym,abort={0x1c000000 | cpu.bit:#x}',
                        f'-Wl,--defsym,stack_={STACK:#x}', f'-Wl,--defsym,stack_sp={SHARED_SP:#x}',
                        *defs, c, '-lgcc', '-o', exe], capture_output=True, text=True, cwd=d)
    if p.returncode:
        return None, 0, 'does not compile: ' + next((l for l in p.stderr.splitlines() if 'error' in l or 'undefined' in l), p.stderr)[:150], set()
    subprocess.run([cpu.prefix + 'objcopy', '-O', 'binary', exe, bin_], check=True)
    syms = subprocess.run([cpu.prefix + 'nm', '-S', exe], capture_output=True, text=True).stdout
    m = re.search(rf'^([0-9a-f]+) ([0-9a-f]+) . sub_{v:x}$', syms, re.M)
    code = open(bin_, 'rb').read()
    for f in (o, exe, bin_):
        if os.path.exists(f):
            os.remove(f)
    return code, (int(m[1], 16) & ~cpu.bit, int(m[2], 16)), re.search(rf'^(.*) \**sub_{v:x}\(', text, re.M)[1], {int(n[4:], 16) for n in names if n.startswith('sub_')}


def difference(cpu, old, new, ret):
    """What one test shows: None if the same, else what is not."""
    (end0, (a0, b0, f0), mem0, log0), (end1, (a1, b1, f1), mem1, log1) = old, new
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
        if cpu.floats and ret in ('float', 'double'):
            x, y = (struct.unpack('<f', f.to_bytes(8, 'little')[:4])[0] if ret == 'float' else struct.unpack('<d', f.to_bytes(8, 'little'))[0] for f in (f0, f1))
            return None if x == y or (x != x and y != y) else f'result {x}, C: {y}'
        bits = {'uint8_t': 8, 'int8_t': 8, 'uint16_t': 16, 'int16_t': 16, 'uint32_t': 32, 'int32_t': 32}.get(ret, 8 * cpu.word)
        if (a0 ^ a1) & (1 << bits) - 1 and not (stack_address(a0) and stack_address(a1)):
            return f'result {a0:#x}, C: {a1:#x}'
        if cpu.word == 4 and ret in ('uint64_t', 'int64_t') and b0 != b1:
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
    cpu = CPUS[a.arch]
    fresh = lambda: [(Machine(cpu, image, a.base, b'', used), v), (Machine(cpu, image, a.base, code, used), at[0])]
    machines, ran = fresh(), set()
    ends, bad, other = collections.Counter(), None, False

    def both(t):
        seen = []
        for m, entry in machines:
            end, got = m.run(entry, f'{v:x} {t}', takes[v], machines[0][0].left if seen else None)
            seen.append((end, got, m.memory(), m.log))
            if a.show is not None:
                print('\nC:' if len(seen) == 2 else 'original:', ', '.join(f'{k} {x:#x}' for k, x in m.args))
                print(''.join(f'  {shown(e)}\n' for e in m.log) + f'  {end}: ' + ', '.join(f'{x:#x}' for x in got))
                print(''.join(f'  memory {at:#x}: {word(x)}\n' for at, x in sorted(seen[-1][2].items())))
        return seen

    for t in range(a.tests) if a.show is None else [a.show]:
        seen = both(t)
        ends[seen[0][0].split(':')[0]] += 1
        if seen[0][0].startswith(('stops', 'exception')):
            continue                    # (an input the function was not made for)
        bad = difference(cpu, *seen, ret)
        if bad:
            # Unicorn sometimes executes a device's read twice, depending on
            # what it ran before. A difference in the code is there again on
            # new machines.
            ran |= machines[1][0].ran
            machines = fresh()
            seen = both(t)
            bad = difference(cpu, *seen, ret)
        other |= not bad and seen[0][3] != seen[1][3] and in_order(seen[0][3]) == in_order(seen[1][3])
        if bad:
            bad = f'test {t}: {bad}'
            break
    lo, size = at
    ran = len([x for x in ran | machines[1][0].ran if lo <= x < lo + size]) * cpu.step
    if bad:
        return v, 'DIFFERS', bad, ran, size
    if not ends['returns'] + ends['goes on']:
        return v, 'not tested', 'no input it takes: ' + ', '.join(ends), ran, size
    return v, 'same but for the order of reads' if other else 'same', ', '.join(f'{k} {n}' for k, n in sorted(ends.items())), ran, size


def programs(a):
    """What run.py left: each program's image, where it starts, its functions."""
    for d in a.programs:
        name = os.path.basename(d.rstrip('/'))
        base = subprocess.run([sys.executable, '-I', os.path.join(HERE, '..', 'tools', 'elfimg.py'), 'image', os.path.join(d, 'ref'), os.devnull], capture_output=True, text=True).stdout.strip()
        yield name + ' ', argparse.Namespace(**{**vars(a), 'image': os.path.join(d, 'ref.bin'), 'base': int(base, 16), 'dec': os.path.join(d, 'dec')})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('image', nargs='?')
    ap.add_argument('--arch', default='arm', choices=sorted(CPUS))
    ap.add_argument('--base', type=lambda s: int(s, 16))
    ap.add_argument('--dec')
    ap.add_argument('--programs', nargs='+', default=[])
    ap.add_argument('--func', type=lambda s: int(s, 16), action='append')
    ap.add_argument('--tests', type=int, default=30)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--all', action='store_true', help='a line for every function, not only for those that differ')
    ap.add_argument('--show', type=int, metavar='TEST', help='print all that one test of one function does')
    a = ap.parse_args()
    if not a.programs and (a.image is None or a.base is None or a.dec is None):
        ap.error('IMAGE, --base and --dec, or --programs')
    todo = []
    for name, b in programs(a) if a.programs else [('', a)]:
        image = open(b.image, 'rb').read()
        todo += [(name, b, image, v) for v in a.func or sorted(int(f[2:-2], 16) for f in os.listdir(b.dec) if re.fullmatch(r'0x[0-9a-f]+\.c', f))]
    count, ran, size = collections.Counter(), 0, 0
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(one, b, image, v): name for name, b, image, v in todo}
        for fu in cf.as_completed(futs):
            v, what, why, r, s = fu.result()
            count[what] += 1
            ran, size = ran + r, size + s
            if not what.startswith('same') or a.all:
                print(f'{futs[fu]}{v:#x} {what}: {why}' + (f' [{100 * r // s}% ran]' if s else ''), flush=True)
    print('summary: ' + ', '.join(f'{k} {n}' for k, n in count.most_common()) + f' (of {len(todo)}); {100 * ran // max(size, 1)}% of the compiled C ran')
    sys.exit(1 if count['DIFFERS'] else 0)


if __name__ == '__main__':
    main()
