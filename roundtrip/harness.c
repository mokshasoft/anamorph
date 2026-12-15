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
 * table.txt (generated, read at run time so the reference is linked only
 * once) lists the variables and the driver's addresses. */
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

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
static uint64_t A_SEL, A_IN0, A_IN1, A_IN2, A_IN3, A_SINK;
static int N_TESTS, N_VECTORS;
static char REF_PATH[4096];

static void read_table(void)
{
    FILE *f = fopen("table.txt", "r");
    char key[32];
    if (!f) { perror("table.txt"); exit(2); }
    while (fscanf(f, "%31s", key) == 1) {
        unsigned long long x = 0, y = 0, z = 0, w = 0;
        if (!strcmp(key, "G") && fscanf(f, "%llx %llu", &x, &y) == 2 && NG < 4096) { G[NG].a = x; G[NG].n = y; NG++; }
        else if (!strcmp(key, "SEG") && fscanf(f, "%llx %llu %llu %llu", &x, &y, &z, &w) == 4 && NSEG < 16) {
            SEG[NSEG].vaddr = x; SEG[NSEG].filesz = y; SEG[NSEG].memsz = z; SEG[NSEG].offset = w; NSEG++;
        }
        else if (!strcmp(key, "REF")) { if (fscanf(f, "%4095s", REF_PATH) != 1) exit(2); }
        else if (!strcmp(key, "TESTS")) { if (fscanf(f, "%d", &N_TESTS) != 1) exit(2); }
        else if (!strcmp(key, "VECTORS")) { if (fscanf(f, "%d", &N_VECTORS) != 1) exit(2); }
        else if (fscanf(f, "%llx", &x) == 1) {
            if (!strcmp(key, "SEL")) A_SEL = x;
            else if (!strcmp(key, "IN0")) A_IN0 = x;
            else if (!strcmp(key, "IN1")) A_IN1 = x;
            else if (!strcmp(key, "IN2")) A_IN2 = x;
            else if (!strcmp(key, "IN3")) A_IN3 = x;
            else if (!strcmp(key, "SINK")) A_SINK = x;
        }
    }
    fclose(f);
}
static volatile int cur_t, cur_v;

static void on_signal(int sig)
{
    char buf[96];
    int n = snprintf(buf, sizeof buf, "%s t=%d v=%d\n", sig == SIGALRM ? "TIMEOUT" : "CRASH", cur_t, cur_v);
    write(1, buf, n);
    _exit(3);
}

#ifdef DEC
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
   function, so such a pointer reaches decompiled code and no original
   code runs. An entry closer than 5 bytes to the next keeps its code. */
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
        if (next - e[i].at < 5) continue;
        int64_t rel = (int64_t)e[i].to - (int64_t)(e[i].at + 5);
        if (rel != (int32_t)rel) { fprintf(stderr, "entry %lx out of jmp range\n", (unsigned long)e[i].at); exit(2); }
        unsigned char *p = (unsigned char *)e[i].at;
        int32_t r = (int32_t)rel;
        p[0] = 0xE9;
        memcpy(p + 1, &r, 4);
    }
}
#endif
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
    signal(SIGSEGV, on_signal); signal(SIGBUS, on_signal); signal(SIGFPE, on_signal);
    signal(SIGILL, on_signal); signal(SIGALRM, on_signal);
    alarm(20);
    setvbuf(stdout, NULL, _IOFBF, 1 << 16);
    for (unsigned i = 0; i < NG; i++) {
        G[i].snap = malloc(G[i].n);
        memcpy(G[i].snap, (void *)(uintptr_t)G[i].a, G[i].n);
    }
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
            printf("%d %d %08x %016llx\n", t, v, U32(A_SINK), (unsigned long long)h);
        }
    }
    return 0;
}
