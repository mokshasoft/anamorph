/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single RISC-V instructions for the test of the lifter
 * (test/CpuRiscv.hs), as a Linux program under qemu-riscv32 or
 * qemu-riscv64: one source for both.
 *
 * Each input line:   <code hex> <x1> ... <x31> <fcsr> <seed>
 * (code: the bytes in order, one instruction or a few; numbers in hex).
 * Each output line:
 *   <how> <pc> <fcsr> <registers> <bytes>
 * how: AT    it left: pc is where to
 *      ILL   the CPU refuses the instruction at pc
 *      FAULT an access at pc outside the data area (or a misaligned one
 *            that the CPU does not do)
 *      LOOP  it did not end
 * registers: those with another value than before, as number=value joined
 * by commas, or -. bytes: those of the data area that differ from before, as
 * offset=value, the same way.
 *
 * The code runs at CODE, in a page that is otherwise c.ebreak: whatever it
 * jumps to, in the page or outside, stops there, and the signal's context
 * has the pc and every register. The registers are set through such a
 * context too, so that all 31 may have any value, sp, gp and tp among them,
 * and nothing of this program stands between. The handler therefore runs on
 * a stack of its own and uses neither gp nor tp: built with --no-relax-gp
 * (or its like) and without a stack protector.
 *
 * The data area: DATALEN bytes at DATA, each a function of the seed and its
 * offset (fill); nothing is mapped around it. The seed is below SEEDS.
 */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#if __riscv_xlen == 64
/* (above 4 GB: an address cut to 32 bits is seen) */
#define DATA ((uint8_t *)0x240000000)
#define CODE ((uint8_t *)0x380000000)
#else
/* (above 2 GB: one that is sign-extended is seen) */
#define DATA ((uint8_t *)0x90000000)
#define CODE ((uint8_t *)0xa0000000)
#endif
#define DATALEN 8192
#define SEEDS 64
#define CODELEN 4096

typedef unsigned long reg;

static volatile int running;
static volatile int how;                /* the signal that ended it */
static reg regs[32], before[32];        /* [0]: the pc */
static uint32_t fcsr, reservation;
static mcontext_t home;

static void copy(volatile char *to, const volatile char *from, unsigned n)
{
    for (unsigned i = 0; i < n; i++) to[i] = from[i];
}

static void on_signal(int sig, siginfo_t *info, void *context)
{
    mcontext_t *m = &((ucontext_t *)context)->uc_mcontext;
    (void)info;
    if (!running) {
        if (sig != SIGTRAP) _exit(3);   /* of this program itself */
        copy((char *)&home, (char *)m, sizeof home);
        for (int i = 1; i < 32; i++) m->__gregs[i] = regs[i];
        m->__gregs[0] = (reg)CODE;
        m->__fpregs.__d.__fcsr = fcsr;
        running = 1;
    } else {
        for (int i = 0; i < 32; i++) regs[i] = m->__gregs[i];
        fcsr = m->__fpregs.__d.__fcsr;
        how = sig;
        copy((char *)m, (char *)&home, sizeof home);
        m->__gregs[0] += 4;
        running = 0;
    }
}

static uint8_t fill(uint32_t seed, uint32_t i)
{
    if (seed == 0) return 0;
    if (seed == 1) return 0xff;
    if (seed == 2) return (i & 3) == 3 ? 0x80 : 0;
    if (seed == 3) return (i & 7) == 7 ? 0x7f : 0xff;
    return (uint8_t)((i * 2654435761u + seed * 40503u) >> 11);
}

/* (made once for each seed: most of the time was spent here) */
static const reg *filled(uint32_t seed)
{
    static reg areas[SEEDS][DATALEN / sizeof(reg)];
    static char made[SEEDS];
    if (!made[seed]) {
        for (uint32_t i = 0; i < DATALEN; i++) ((uint8_t *)areas[seed])[i] = fill(seed, i);
        made[seed] = 1;
    }
    return areas[seed];
}

static int map_at(uint8_t *at, size_t len)
{
    return mmap(at, len, PROT_READ | PROT_WRITE | PROT_EXEC,
                MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) == at;
}

int main(void)
{
    static char line[4096];
    uint32_t seed = 0;
    static uint8_t stack[65536];
    static const int signals[] = { SIGTRAP, SIGILL, SIGSEGV, SIGBUS, SIGALRM };
    stack_t alt = { .ss_sp = stack, .ss_size = sizeof stack };
    struct sigaction act;
    if (!map_at(DATA, DATALEN) || !map_at(CODE, CODELEN)) {
        printf("mmap failed\n");
        return 1;
    }
    memset(&act, 0, sizeof act);
    act.sa_sigaction = on_signal;
    act.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigfillset(&act.sa_mask);
    sigaltstack(&alt, NULL);
    for (unsigned i = 0; i < sizeof signals / sizeof *signals; i++) sigaction(signals[i], &act, NULL);

    for (int i = 0; i < CODELEN; i += 2) { CODE[i] = 0x02; CODE[i + 1] = 0x90; }
    while (fgets(line, sizeof line, stdin)) {
        int n = 0, missing = 0;
        char *p = strtok(line, " \n");
        if (!p) continue;
        for (; p[0] && p[1] && n < 64; p += 2) {
            char two[3] = { p[0], p[1], 0 };
            CODE[n++] = (uint8_t)strtoul(two, NULL, 16);
        }
        for (int i = 1; i < 34; i++) {
            p = strtok(NULL, " \n");
            if (!p) { missing = 1; break; }
            reg v = (reg)strtoull(p, NULL, 16);
            if (i < 32) regs[i] = before[i] = v; else if (i == 32) fcsr = (uint32_t)v; else seed = (uint32_t)v;
        }
        if (missing || seed >= SEEDS) { printf("bad line\n"); return 1; }
        const reg *area = filled(seed);
        reg *data = (reg *)DATA;
        for (unsigned k = 0; k < DATALEN / sizeof(reg); k++) data[k] = area[k];
        alarm(5);
        __asm__ volatile(
            ".option push\n.option norvc\n"
            "fence.i\n"
            /* (an sc finds no reservation left by what ran before) */
            "sc.w t0, zero, (%0)\n"
            "ebreak\n"
            ".option pop\n" : : "r"(&reservation) : "t0", "memory");
        alarm(0);
        printf("%s %lx", how == SIGTRAP ? "AT" : how == SIGILL ? "ILL" : how == SIGALRM ? "LOOP"
                         /* a jump out of the page faults where it leads to */
                         : regs[0] - (reg)CODE < (reg)n ? "FAULT" : "AT", regs[0]);
        printf(" %x ", fcsr);
        int changes = 0;
        for (int i = 1; i < 32; i++)
            if (regs[i] != before[i]) printf("%s%x=%lx", changes++ ? "," : "", i, regs[i]);
        printf("%s ", changes ? "" : "-");
        changes = 0;
        for (unsigned k = 0; k < DATALEN / sizeof(reg); k++)
            for (unsigned b = 0; data[k] != area[k] && b < sizeof(reg); b++) {
                uint8_t was = (uint8_t)(area[k] >> 8 * b), is = (uint8_t)(data[k] >> 8 * b);
                if (was != is) printf("%s%x=%x", changes++ ? "," : "", (unsigned)(k * sizeof(reg) + b), is);
            }
        printf("%s\n", changes ? "" : "-");
        for (int i = 0; i < n; i += 2) { CODE[i] = 0x02; CODE[i + 1] = 0x90; }
    }
    return 0;
}
