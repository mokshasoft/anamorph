/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* The C28x round trip's harness (run_c28x.py): runs every test function of
 * one corpus program on a fixed set of inputs, and prints the result and a
 * hash of the program's variables after each call.
 *
 * Built twice, both for the host. The reference has the source program in
 * it. With -DDEC it has the decompiled one, whose memory is an array of
 * 16-bit words, MEM, with the C28x's addresses (an address there counts
 * words): a 32-bit value has its low word first, as it has on the host.
 *
 * vars.h (generated): VARS, X(address, name, words) for each variable. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include "vars.h"

#ifdef DEC
#include "c28x_mem.h"
uint16_t *rt_frames = MEM + 0x400;
#define AT(a, name) ((uint16_t *)(MEM + (a)))
void DRIVE(void);
#else
#define AT(a, name) ((uint16_t *)&name)
#define X(a, name, n) extern uint16_t name;
VARS
#undef X
#define DRIVE rt_drive
void rt_drive(void);
#endif

static struct { const char *name; uint16_t *p; unsigned n; uint16_t *snap; } G[] = {
#define X(a, name, n) { #name, AT(a, name), n, 0 },
VARS
#undef X
};
#define NG (sizeof G / sizeof G[0])

static volatile int cur_t, cur_v;

static void on_signal(int sig)
{
    char buf[96];
    int n = snprintf(buf, sizeof buf, "%s t=%d v=%d\n", sig == SIGALRM ? "TIMEOUT" : "CRASH", cur_t, cur_v);
    fflush(stdout);                     /* (the fault is in the code under test, not in stdio) */
    if (write(1, buf, n) < 0) _exit(4);
    _exit(3);
}

#ifdef IRQ
/* The program's interrupt handler, every 50 microseconds */
void IRQ(void);
static void interrupt(int sig) { (void)sig; IRQ(); }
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

static uint16_t *var(const char *name)
{
    for (unsigned i = 0; i < NG; i++)
        if (!strcmp(G[i].name, name)) return G[i].p;
    printf("no variable %s\n", name);
    exit(2);
}

int main(int argc, char **argv)
{
    int tests = atoi(argv[1]), vectors = atoi(argv[2]), show = argc > 5 && !strcmp(argv[3], "show");
    int show_t = show ? atoi(argv[4]) : 0, show_v = show ? atoi(argv[5]) : 0;
#ifdef DEC
    /* ref.mem: address, number of words, the words */
    FILE *f = fopen("ref.mem", "rb");
    uint32_t h[2];
    if (mmap(MEM, 0x800000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)MEM) {
        perror("mmap");
        return 2;
    }
    if (!f) { perror("ref.mem"); return 2; }
    while (fread(h, 4, 2, f) == 2)
        if (fread(MEM + h[0], 2, h[1], f) != h[1]) return 2;
    fclose(f);
#endif
    signal(SIGSEGV, on_signal); signal(SIGBUS, on_signal); signal(SIGFPE, on_signal);
    signal(SIGILL, on_signal); signal(SIGALRM, on_signal);
    alarm(20);
    setvbuf(stdout, NULL, _IOFBF, 1 << 16);
    for (unsigned i = 0; i < NG; i++) {
        G[i].snap = malloc(2 * G[i].n);
        memcpy(G[i].snap, G[i].p, 2 * G[i].n);
    }
    volatile uint16_t *sel = var("rt_sel"), *sink = var("rt_sink");
    volatile uint16_t *ins[4] = { var("rt_in0"), var("rt_in1"), var("rt_in2"), var("rt_in3") };
#ifdef IRQ
    start_interrupts();
#endif
    for (int t = 0; t < tests; t++) {
        xs = 0x9e3779b9u ^ (uint32_t)(t * 7919);
        for (int v = 0; v < vectors; v++) {
            cur_t = t; cur_v = v;
            for (unsigned i = 0; i < NG; i++) memcpy(G[i].p, G[i].snap, 2 * G[i].n);
            for (int k = 0; k < 4; k++) {
                uint32_t in = v < 64 ? edge[(v * (k + 1) * 7 + k * 3 + v / 16) % NEDGE] : rnd();
                ins[k][0] = (uint16_t)in; ins[k][1] = (uint16_t)(in >> 16);
            }
            sel[0] = (uint16_t)t; sel[1] = 0;
            DRIVE();
            uint64_t hash = 1469598103934665603ull;
            for (unsigned i = 0; i < NG; i++)
                for (unsigned j = 0; j < G[i].n; j++) hash = (hash ^ G[i].p[j]) * 1099511628211ull;
            if (!show)
                printf("%d %d %04x%04x %016llx\n", t, v, sink[1], sink[0], (unsigned long long)hash);
            else if (t == show_t && v == show_v)
                for (unsigned i = 0; i < NG; i++) {
                    printf("%s", G[i].name);
                    for (unsigned j = 0; j < G[i].n; j++) printf(" %04x", G[i].p[j]);
                    printf("\n");
                }
        }
    }
    return 0;
}
