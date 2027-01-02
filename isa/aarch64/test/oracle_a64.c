/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single A64 instructions: a state in, a state out. Knows nothing of
 * the lifter (test/CpuA64.hs compares the two). Built with the dev shell's
 * aarch64-gcc and run under qemu-aarch64 -cpu cortex-a57 (ARMv8.0-A: what
 * that does not have is a SIGILL here).
 *
 * Each input line:   <word> <seed> <index>=<value> ...
 * (word, seed, values in hex; index in decimal: 0-30 x0-x30, 31 sp, 32 the
 * flags N Z C V in bits 31-28, 33+2n and 34+2n the low and the high half of
 * v<n>; m<i>: doubleword i of the data area). What is not given is made from
 * the seed, by mix() below.
 * Each output line:
 *   OK <pc> <index>=<value> ... m<i>=<value> ...
 * with the address the program goes on at, every register that changed, and
 * every doubleword i of the data area that changed; or
 *   FAULT <signal>
 * when the instruction itself faulted.
 *
 * All registers are the instruction's, sp and x30 among them: no code of
 * ours runs beside it. A signal handler writes the state into the context
 * the signal returns to, whose pc is the instruction; around the
 * instruction there is nothing but BRK, and a jump to anywhere else is to
 * what cannot run. Either way the next signal has the state after, and its
 * pc is where the instruction went. (So no instruction may jump to itself.)
 */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#define DATA ((uint64_t *)0x20000000)
#define CODE ((uint32_t *)0x30000000)   /* BRK, and the instruction in the middle */
#define POOL ((uint64_t *)0x30001000)   /* constants near the code: not to be run */
#define PAGE 4096
#define INSN (PAGE / 2)                 /* the instruction's offset */
#define NREGS 97
#define POOL_SEED 0x706f6f6c            /* as in test/CpuA64.hs */

static uint64_t in[NREGS], out[NREGS], pc_out;
static volatile int running, fault;

/* What was interrupted: where the program goes on afterwards. */
static struct { uint64_t regs[31], sp, pc, pstate; __uint128_t v[32]; uint32_t fpsr, fpcr; } saved;

static uint64_t mix(uint64_t seed, uint64_t i)
{
    uint64_t z = seed * 0x9E3779B97F4A7C15u + i * 0xD1342543DE82EF95u + 0x632BE59BD9B4E019u;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9u;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBu;
    return z ^ (z >> 31);
}

static struct fpsimd_context *fp_of(ucontext_t *uc)
{
    uint8_t *p = (uint8_t *)uc->uc_mcontext.__reserved;
    for (;;) {
        struct _aarch64_ctx *c = (struct _aarch64_ctx *)p;
        if (c->magic == FPSIMD_MAGIC) return (struct fpsimd_context *)p;
        if (c->magic == 0) _exit(4);
        p += c->size;
    }
}

static void start(int sig, siginfo_t *si, void *ctx)
{
    (void)sig; (void)si;
    ucontext_t *uc = ctx;
    struct fpsimd_context *f = fp_of(uc);
    memcpy(saved.regs, uc->uc_mcontext.regs, sizeof saved.regs);
    saved.sp = uc->uc_mcontext.sp;
    saved.pc = uc->uc_mcontext.pc;
    saved.pstate = uc->uc_mcontext.pstate;
    memcpy(saved.v, f->vregs, sizeof saved.v);
    saved.fpsr = f->fpsr;
    saved.fpcr = f->fpcr;
    for (int i = 0; i < 31; i++) uc->uc_mcontext.regs[i] = in[i];
    uc->uc_mcontext.sp = in[31];
    uc->uc_mcontext.pstate = (uc->uc_mcontext.pstate & ~0xF0000000ul) | in[32];
    uc->uc_mcontext.pc = (uint64_t)CODE + INSN;
    memcpy(f->vregs, &in[33], sizeof saved.v);
    f->fpsr = f->fpcr = 0;
    running = 1;
}

static void stop(int sig, siginfo_t *si, void *ctx)
{
    (void)si;
    ucontext_t *uc = ctx;
    struct fpsimd_context *f = fp_of(uc);
    if (!running) _exit(3);     /* a fault of the harness: the output ends */
    running = 0;
    pc_out = uc->uc_mcontext.pc;
    fault = pc_out == (uint64_t)CODE + INSN ? sig : 0;
    for (int i = 0; i < 31; i++) out[i] = uc->uc_mcontext.regs[i];
    out[31] = uc->uc_mcontext.sp;
    out[32] = uc->uc_mcontext.pstate & 0xF0000000u;
    memcpy(&out[33], f->vregs, sizeof saved.v);
    memcpy(uc->uc_mcontext.regs, saved.regs, sizeof saved.regs);
    uc->uc_mcontext.sp = saved.sp;
    uc->uc_mcontext.pc = saved.pc;
    uc->uc_mcontext.pstate = saved.pstate;
    memcpy(f->vregs, saved.v, sizeof saved.v);
    f->fpsr = saved.fpsr;
    f->fpcr = saved.fpcr;
}

static void *map(void *at, int prot)
{
    void *p = mmap(at, PAGE, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    if (p != at) { printf("mmap failed\n"); exit(1); }
    return p;
}

int main(void)
{
    static char line[8192], stack[65536], outbuf[1 << 16];
    static uint64_t before[PAGE / 8];
    setvbuf(stdout, outbuf, _IOFBF, sizeof outbuf);
    map(DATA, PROT_READ | PROT_WRITE);
    map(CODE, PROT_READ | PROT_WRITE | PROT_EXEC);
    map(POOL, PROT_READ | PROT_WRITE);
    for (int i = 0; i < PAGE / 8; i++) POOL[i] = mix(POOL_SEED, i);
    mprotect(POOL, PAGE, PROT_READ);
    for (int i = 0; i < PAGE / 4; i++) CODE[i] = 0xD4200000;     /* brk #0 */

    stack_t ss = { .ss_sp = stack, .ss_size = sizeof stack };
    sigaltstack(&ss, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sa.sa_sigaction = start;
    sigaction(SIGUSR1, &sa, NULL);
    sa.sa_sigaction = stop;
    int sigs[] = { SIGTRAP, SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGALRM };
    for (unsigned i = 0; i < sizeof sigs / sizeof *sigs; i++) sigaction(sigs[i], &sa, NULL);

    while (fgets(line, sizeof line, stdin)) {
        char *t = strtok(line, " \n");
        if (!t) continue;
        uint32_t word = strtoul(t, NULL, 16);
        t = strtok(NULL, " \n");
        uint64_t seed = t ? strtoull(t, NULL, 16) : 0;
        for (int i = 0; i < NREGS; i++) in[i] = mix(seed, i);
        in[31] &= ~15ul;
        in[32] &= 0xF0000000u;
        for (int i = 0; i < PAGE / 8; i++) DATA[i] = mix(seed, 1000 + i);
        while ((t = strtok(NULL, " \n"))) {
            char *e;
            int mem = *t == 'm';
            unsigned long i = strtoul(t + mem, &e, 10);
            if (*e != '=' || i >= (mem ? PAGE / 8 : NREGS)) { printf("bad input\n"); return 1; }
            if (mem) DATA[i] = strtoull(e + 1, NULL, 16);
            else in[i] = strtoull(e + 1, NULL, 16);
        }
        if ((word & 0xFFE0001C) == 0xD4000000) {    /* a call of the system: not run */
            printf("FAULT %d\n", SIGSYS);
            continue;
        }
        memcpy(before, DATA, PAGE);
        CODE[INSN / 4] = word;
        __builtin___clear_cache((char *)CODE, (char *)CODE + PAGE);
        alarm(5);
        raise(SIGUSR1);
        if (fault) { printf("FAULT %d\n", fault); continue; }
        printf("OK %lx", (unsigned long)pc_out);
        for (int i = 0; i < NREGS; i++)
            if (out[i] != in[i]) printf(" %d=%lx", i, (unsigned long)out[i]);
        for (int i = 0; i < PAGE / 8; i++)
            if (DATA[i] != before[i]) printf(" m%d=%lx", i, (unsigned long)DATA[i]);
        printf("\n");
    }
    return 0;
}
