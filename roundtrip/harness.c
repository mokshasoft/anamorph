/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Round-trip harness: runs every test function of one corpus program on a
 * fixed set of inputs and prints the result and a hash of all the
 * program's variables after each call.
 *
 * The same file builds two programs:
 *   - the reference (calls the compiled program's rt_drive), and
 *   - with -DDEC the decompiled one (calls the decompiled rt_drive). It
 *     first maps the reference executable's segments at their original
 *     addresses, so the decompiled code finds its globals and tables where
 *     the original had them.
 * On ARM (bare-metal newlib under qemu-arm) the file calls are semihosting
 * and there are no signals: a crash ends the program, and run.py sees that.
 *
 * table.txt (generated, read at run time so the reference is linked only
 * once) lists the variables and the driver's addresses. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef __arm__
#include <fcntl.h>
#include <signal.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#endif

#ifdef DEC
#include "drive.h"     /* DRIVE_PROTO, DRIVE_CALL: the decompiled rt_drive */
DRIVE_PROTO;
#define DRIVE() DRIVE_CALL
#else
void rt_drive(void);
#define DRIVE() rt_drive()
#endif

#define U32(a) (*(volatile uint32_t *)(uintptr_t)(a))

struct var { uint64_t a, n; uint8_t *snap; };
static struct var G[4096];
static unsigned NG;
static struct { uint64_t vaddr, filesz, memsz, offset; } SEG[16];
static unsigned NSEG;
static uint64_t A_SEL, A_IN0, A_IN1, A_IN2, A_IN3, A_SINK, A_IRQ;
static int N_TESTS, N_VECTORS;
static char REF_PATH[4096];

/* (newlib's small scanf and printf have no 64-bit formats) */
static uint64_t num(FILE *f, int base)
{
    char word[32];
    if (fscanf(f, "%31s", word) != 1) exit(2);
    return strtoull(word, NULL, base);
}

static void read_table(void)
{
    FILE *f = fopen("table.txt", "r");
    char key[32];
    if (!f) { perror("table.txt"); exit(2); }
    while (fscanf(f, "%31s", key) == 1) {
        if (!strcmp(key, "G") && NG < 4096) { G[NG].a = num(f, 16); G[NG].n = num(f, 10); NG++; }
        else if (!strcmp(key, "SEG") && NSEG < 16) {
            SEG[NSEG].vaddr = num(f, 16); SEG[NSEG].filesz = num(f, 10);
            SEG[NSEG].memsz = num(f, 10); SEG[NSEG].offset = num(f, 10); NSEG++;
        }
        else if (!strcmp(key, "REF")) { if (fscanf(f, "%4095s", REF_PATH) != 1) exit(2); }
        else if (!strcmp(key, "TESTS")) N_TESTS = (int)num(f, 10);
        else if (!strcmp(key, "VECTORS")) N_VECTORS = (int)num(f, 10);
        else if (!strcmp(key, "SEL")) A_SEL = num(f, 16);
        else if (!strcmp(key, "IN0")) A_IN0 = num(f, 16);
        else if (!strcmp(key, "IN1")) A_IN1 = num(f, 16);
        else if (!strcmp(key, "IN2")) A_IN2 = num(f, 16);
        else if (!strcmp(key, "IN3")) A_IN3 = num(f, 16);
        else if (!strcmp(key, "IRQ")) A_IRQ = num(f, 16);
        else if (!strcmp(key, "SINK")) A_SINK = num(f, 16);
    }
    fclose(f);
}
static volatile int cur_t, cur_v;

#ifndef __arm__
static void on_signal(int sig)
{
    char buf[96];
    int n = snprintf(buf, sizeof buf, "%s t=%d v=%d\n", sig == SIGALRM ? "TIMEOUT" : "CRASH", cur_t, cur_v);
    write(1, buf, n);
    _exit(3);
}
#endif

#if defined DEC && defined __arm__
/* mmap2 of anonymous memory at a fixed address, by the Linux system call
 * qemu-arm provides (newlib has no mmap) */
static uint32_t map_at(uint32_t at, uint32_t len)
{
    register uint32_t r0 __asm__("r0") = at;
    register uint32_t r1 __asm__("r1") = len;
    register uint32_t r2 __asm__("r2") = 7;             /* read, write, execute */
    register uint32_t r3 __asm__("r3") = 0x100022;      /* private, anonymous, fixed, no replace */
    register uint32_t r4 __asm__("r4") = (uint32_t)-1;
    register uint32_t r5 __asm__("r5") = 0;
    __asm__ volatile("push {r7}\n movs r7, #192\n svc 0\n pop {r7}"
                     : "+r"(r0) : "r"(r1), "r"(r2), "r"(r3), "r"(r4), "r"(r5) : "memory");
    return r0;
}

static void map_reference(void)
{
    FILE *f = fopen(REF_PATH, "rb");
    uint32_t done = 0;                                  /* segments may share a page */
    if (!f) { printf("no reference\n"); exit(2); }
    for (unsigned i = 0; i < NSEG; i++) {
        uint32_t lo = (uint32_t)SEG[i].vaddr & ~4095u;
        uint32_t hi = (uint32_t)(SEG[i].vaddr + SEG[i].memsz + 4095) & ~4095u;
        if (lo < done) lo = done;
        if (lo < hi && map_at(lo, hi - lo) != lo) { printf("mmap failed\n"); exit(2); }
        if (hi > done) done = hi;
        fseek(f, (long)SEG[i].offset, SEEK_SET);
        if (fread((void *)(uintptr_t)SEG[i].vaddr, 1, SEG[i].filesz, f) != SEG[i].filesz) { printf("read failed\n"); exit(2); }
    }
    fclose(f);
}

#ifndef HYBRID
/* As on x86 (below): ldr.w pc, [pc, #n] and the address, 8 or 10 bytes;
 * in A32 code, ldr pc, [pc, #-4] and the address. */
#define X(a, f) extern void f(void);
ENTRIES
#undef X
static void patch_entries(void)
{
#define X(a, f) { (uintptr_t)(a), (uintptr_t)&f },
    static const struct { uintptr_t at, to; } e[] = { ENTRIES };
#undef X
    unsigned n = sizeof e / sizeof e[0];
    for (unsigned i = 0; i < n; i++) {
#ifdef __thumb__
        uint16_t *p = (uint16_t *)e[i].at;
        unsigned pad = (e[i].at & 2) ? 1 : 0;           /* the word must be 4-aligned */
        if (i + 1 < n && e[i + 1].at - e[i].at < 8 + 2 * pad) continue;
        p[0] = 0xF8DF; p[1] = (uint16_t)(0xF000 + 4 * pad);
        p[2 + pad] = (uint16_t)e[i].to; p[3 + pad] = (uint16_t)(e[i].to >> 16);
#else
        uint32_t *p = (uint32_t *)e[i].at;
        if (i + 1 < n && e[i + 1].at - e[i].at < 8) continue;
        p[0] = 0xE51FF004; p[1] = (uint32_t)e[i].to;
#endif
    }
}
#endif
#elif defined DEC
static void map_reference(void)
{
    int fd = open(REF_PATH, O_RDONLY);
    if (fd < 0) { perror(REF_PATH); exit(2); }
    for (unsigned i = 0; i < NSEG; i++) {
        uintptr_t lo = SEG[i].vaddr & ~(uintptr_t)4095;
        uintptr_t hi = (SEG[i].vaddr + SEG[i].memsz + 4095) & ~(uintptr_t)4095;
#ifdef HYBRID
        /* original code runs too: functions not under test call into it */
        int prot = PROT_READ | PROT_WRITE | PROT_EXEC;
#else
        /* executable only for the entry trampolines (patch_entries) */
        int prot = PROT_READ | PROT_WRITE | PROT_EXEC;
#endif
        void *p = mmap((void *)lo, hi - lo, prot,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
        if (p != (void *)lo) { perror("mmap"); exit(2); }
        if (pread(fd, (void *)(uintptr_t)SEG[i].vaddr, SEG[i].filesz, SEG[i].offset) != (ssize_t)SEG[i].filesz) {
            perror("pread"); exit(2);
        }
    }
    close(fd);
}

#ifndef HYBRID
/* A code address the program stored as data (a handler table, a callback)
   is an original entry. Each one gets "jmp rel32" to its decompiled
   function (on Hexagon a jump with an extender, 8 bytes), so such a pointer
   reaches decompiled code and no original code runs. An entry closer than
   that to the next keeps its code. */
#define X(a, f) extern void f(void);
ENTRIES
#undef X
static void patch_entries(void)
{
#define X(a, f) { (uintptr_t)(a), (uintptr_t)&f },
    static const struct { uintptr_t at, to; } e[] = { ENTRIES };
#undef X
    unsigned n = sizeof e / sizeof e[0];
    for (unsigned i = 0; i < n; i++) {
        uintptr_t next = (i + 1 < n) ? e[i + 1].at : (uintptr_t)-1;
#ifdef __hexagon__
        /* one packet: immext(#off & ~63); jump #off, relative to the entry */
        if (next - e[i].at < 8) continue;
        uint32_t off = (uint32_t)(e[i].to - e[i].at);
        uint32_t w[2] = { 0x4000 | ((off >> 6) & 0x3fff) | (((off >> 20) & 0xfff) << 16),
                          0x5800c000 | ((off & 0x3f) << 1) };
        memcpy((void *)e[i].at, w, 8);
#elif defined __x86_64__ || defined __i386__
        if (next - e[i].at < 5) continue;
        int64_t rel = (int64_t)e[i].to - (int64_t)(e[i].at + 5);
        if (rel != (int32_t)rel) { fprintf(stderr, "entry %lx out of jmp range\n", (unsigned long)e[i].at); exit(2); }
        unsigned char *p = (unsigned char *)e[i].at;
        int32_t r = (int32_t)rel;
        p[0] = 0xE9;
        memcpy(p + 1, &r, 4);
#elif defined __aarch64__
        /* b: 128 MB either way (run.py links the decompiled program near) */
        int64_t rel = (int64_t)e[i].to - (int64_t)e[i].at;
        if (rel < -0x8000000 || rel >= 0x8000000) { fprintf(stderr, "entry %lx out of b range\n", (unsigned long)e[i].at); exit(2); }
        uint32_t w = 0x14000000 | ((uint32_t)(rel >> 2) & 0x3ffffff);
        memcpy((void *)e[i].at, &w, 4);
        __builtin___clear_cache((char *)e[i].at, (char *)e[i].at + 4);
#elif defined __riscv
        /* auipc t1, high; jr low(t1): jal reaches only 1 MB. (t1 is no
           argument, and a call may change it.) */
        if (next - e[i].at < 8) continue;
        int64_t rel = (int64_t)e[i].to - (int64_t)e[i].at;
        if (rel < -0x7ffff000 || rel > 0x7ffff000) { fprintf(stderr, "entry %lx out of auipc range\n", (unsigned long)e[i].at); exit(2); }
        uint32_t off = (uint32_t)rel;
        uint32_t w[2] = { ((off + 0x800) & 0xfffff000) | 0x317, (off & 0xfff) << 20 | 0x30067 };
        memcpy((void *)e[i].at, w, 8);
        __builtin___clear_cache((char *)e[i].at, (char *)e[i].at + 8);
#else
#error "no jump from an original entry to its decompiled function for this CPU"
#endif
    }
}
#endif
#endif

/* The program's interrupt handler, if it has one, called from a timer
 * every 50 microseconds (on ARM by the Linux system calls qemu-arm has, and
 * every 500: it is slow to deliver a signal) */
#ifdef __arm__
#ifdef __thumb__
#define CODE_BIT 1     /* the reference is Thumb code */
#else
#define CODE_BIT 0
#endif
static void interrupt(int sig) { (void)sig; ((void (*)(void))(uintptr_t)(A_IRQ | CODE_BIT))(); }
__attribute__((naked)) static void restorer(void) { __asm__("movs r7, #119\n svc 0"); }
static int system_call(uint32_t n, uint32_t a, const void *b, void *c, uint32_t d)
{
    register uint32_t r0 __asm__("r0") = a;
    register const void *r1 __asm__("r1") = b;
    register void *r2 __asm__("r2") = c;
    register uint32_t r3 __asm__("r3") = d;
    __asm__ volatile("push {r7}\n mov r7, %4\n svc 0\n pop {r7}" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r3), "r"(n) : "memory");
    return (int)r0;
}
static void start_interrupts(void)
{
    struct { void (*handler)(int); uint32_t flags; void (*restorer)(void); uint32_t mask[2]; }
        action = { interrupt, 0x14000000, restorer, { 0, 0 } };     /* restart, restorer */
    uint32_t every[4] = { 0, 500, 0, 500 };
    if (system_call(174, 14, &action, 0, 8) || system_call(104, 0, every, 0, 0)) { printf("no timer\n"); exit(2); }
}
#else
static void interrupt(int sig) { (void)sig; ((void (*)(void))(uintptr_t)A_IRQ)(); }
static void start_interrupts(void)
{
    timer_t t;
    struct sigevent e = { .sigev_notify = SIGEV_SIGNAL, .sigev_signo = SIGUSR1 };
    struct itimerspec every = { { 0, 50000 }, { 0, 50000 } };
    signal(SIGUSR1, interrupt);
    if (timer_create(CLOCK_MONOTONIC, &e, &t) || timer_settime(t, 0, &every, 0)) { perror("timer"); exit(2); }
}
#endif

static uint32_t xs;
static uint32_t rnd(void) { xs ^= xs << 13; xs ^= xs >> 17; xs ^= xs << 5; return xs; }

static const uint32_t edge[] = { 0, 1, 0xffffffffu, 0x7fff, 0x8000, 0xffff, 0x80000000u, 0x7fffffffu,
                                 0x7f, 0x80, 0xff, 2, 3, 10, 100, 1000 };
#define NEDGE (sizeof edge / sizeof edge[0])

int main(void)
{
    read_table();
#ifdef DEC
    map_reference();
#ifndef HYBRID
    patch_entries();
#endif
#endif
#ifndef __arm__
    signal(SIGSEGV, on_signal); signal(SIGBUS, on_signal); signal(SIGFPE, on_signal);
    signal(SIGILL, on_signal); signal(SIGALRM, on_signal);
    alarm(20);
#endif
    setvbuf(stdout, NULL, _IOFBF, 1 << 16);
    for (unsigned i = 0; i < NG; i++) {
        G[i].snap = malloc(G[i].n);
        memcpy(G[i].snap, (void *)(uintptr_t)G[i].a, G[i].n);
    }
    if (A_IRQ) start_interrupts();
    for (int t = 0; t < N_TESTS; t++) {
        xs = 0x9e3779b9u ^ (uint32_t)(t * 7919);
        for (int v = 0; v < N_VECTORS; v++) {
            cur_t = t; cur_v = v;
            for (unsigned i = 0; i < NG; i++)
                memcpy((void *)(uintptr_t)G[i].a, G[i].snap, G[i].n);
            uint32_t in[4];
            for (int k = 0; k < 4; k++)
                in[k] = v < 64 ? edge[(v * (k + 1) * 7 + k * 3 + v / 16) % NEDGE] : rnd();
            U32(A_SEL) = (uint32_t)t;
            U32(A_IN0) = in[0]; U32(A_IN1) = in[1]; U32(A_IN2) = in[2]; U32(A_IN3) = in[3];
            DRIVE();
            uint64_t h = 1469598103934665603ull;
            for (unsigned i = 0; i < NG; i++)
                for (uint64_t j = 0; j < G[i].n; j++)
                    h = (h ^ ((uint8_t *)(uintptr_t)G[i].a)[j]) * 1099511628211ull;
            printf("%d %d %08lx %08lx%08lx\n", t, v, (unsigned long)U32(A_SINK),
                   (unsigned long)(h >> 32), (unsigned long)(h & 0xffffffff));
        }
    }
    return 0;
}
