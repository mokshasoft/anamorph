/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single Hexagon packets for the lifter test (test/CpuHexagon.hs).
 * Built with the dev shell's hexagon-clang (static, musl) and run under
 * qemu-hexagon.
 *
 * Each input line:   <words> <r0> ... <r27> <p3:0> <sa0> <lc0> <sa1> <lc1> <seed>
 * (words: the packet's words in hex, joined by ',', up to 16: a few packets
 * run one after the other; seed: the data area's
 * bytes, see fill). Each output line:
 *   OK <exit> <r0> ... <r27> <p3:0> <sa0> <lc0> <sa1> <lc1> <offset>=<byte>,...
 * with the exit the packet left by (0: after it, 1: to CODE+0x80, 2: to
 * CODE+0xc0) and the bytes of the data area that changed (or -); or
 *   FAULT <signal>
 * when the packet faulted (an address outside the data area, an invalid
 * packet).
 *
 * The packet runs at CODE with r0-r27 and the predicates set; r28 is the
 * harness's, r29-r31 are the C code's (the packet must not use them). Each
 * exit is a copy of a stub that jumps back into the harness.
 */
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define DATA ((uint8_t *)0x20000000)
#define DATALEN 0x10000
#define CODE ((uint8_t *)0x30000000)

uint32_t st[34] __attribute__((aligned(8)));   /* r0-r27, p3:0, sa0, lc0, sa1, lc1 */
uint32_t save[16] __attribute__((aligned(8)));  /* r16-r27, r29, r30:31 */
uint32_t exitv;
uint32_t scratch;

void run_packet(void);
void stub0(void), stub1(void), stub2(void), stub_end(void);

__asm__(
    ".text\n"
    ".globl run_packet\n"
    ".p2align 4\n"
    "run_packet:\n"
    "  { r28 = ##save }\n"
    "  { memd(r28+#0) = r17:16 }\n  { memd(r28+#8) = r19:18 }\n  { memd(r28+#16) = r21:20 }\n"
    "  { memd(r28+#24) = r23:22 }\n  { memd(r28+#32) = r25:24 }\n  { memd(r28+#40) = r27:26 }\n"
    "  { memw(r28+#48) = r29 }\n  { memd(r28+#56) = r31:30 }\n"
    /* a conditional store that is done: of one that was not, in the packet
     * before, qemu keeps a mark by which a later packet's store is not
     * done either (bugs/qemu/hexagon-cancelled-store) */
    "  { p0 = cmp.eq(r0,r0) }\n  { r28 = ##scratch }\n  { if (p0) memw(r28+#0) = r0 }\n"
    "  { r28 = ##st }\n"
    "  { r0 = memw(r28+#112) }\n  { p3:0 = r0 }\n"
    "  { r0 = memw(r28+#116) }\n  { sa0 = r0 }\n  { r0 = memw(r28+#120) }\n  { lc0 = r0 }\n"
    "  { r0 = memw(r28+#124) }\n  { sa1 = r0 }\n  { r0 = memw(r28+#128) }\n  { lc1 = r0 }\n"
    "  { r1:0 = memd(r28+#0) }\n  { r3:2 = memd(r28+#8) }\n  { r5:4 = memd(r28+#16) }\n"
    "  { r7:6 = memd(r28+#24) }\n  { r9:8 = memd(r28+#32) }\n  { r11:10 = memd(r28+#40) }\n"
    "  { r13:12 = memd(r28+#48) }\n  { r15:14 = memd(r28+#56) }\n  { r17:16 = memd(r28+#64) }\n"
    "  { r19:18 = memd(r28+#72) }\n  { r21:20 = memd(r28+#80) }\n  { r23:22 = memd(r28+#88) }\n"
    "  { r25:24 = memd(r28+#96) }\n  { r27:26 = memd(r28+#104) }\n"
    "  { r28 = ##0x30000000 }\n"
    "  { jumpr r28 }\n"
    /* the exits: the stubs jump here */
    "back0:\n  { memw(##st) = r0 }\n  { r0 = #0 }\n  { jump back }\n"
    "back1:\n  { memw(##st) = r0 }\n  { r0 = #1 }\n  { jump back }\n"
    "back2:\n  { memw(##st) = r0 }\n  { r0 = #2 }\n  { jump back }\n"
    "back:\n"
    "  { memw(##exitv) = r0 }\n"
    "  { r28 = ##st }\n"
    "  { memw(r28+#4) = r1 }\n"
    "  { memd(r28+#8) = r3:2 }\n  { memd(r28+#16) = r5:4 }\n  { memd(r28+#24) = r7:6 }\n"
    "  { memd(r28+#32) = r9:8 }\n  { memd(r28+#40) = r11:10 }\n  { memd(r28+#48) = r13:12 }\n"
    "  { memd(r28+#56) = r15:14 }\n  { memd(r28+#64) = r17:16 }\n  { memd(r28+#72) = r19:18 }\n"
    "  { memd(r28+#80) = r21:20 }\n  { memd(r28+#88) = r23:22 }\n  { memd(r28+#96) = r25:24 }\n"
    "  { memd(r28+#104) = r27:26 }\n"
    "  { r0 = p3:0 }\n  { memw(r28+#112) = r0 }\n"
    "  { r0 = sa0 }\n  { memw(r28+#116) = r0 }\n  { r0 = lc0 }\n  { memw(r28+#120) = r0 }\n"
    "  { r0 = sa1 }\n  { memw(r28+#124) = r0 }\n  { r0 = lc1 }\n  { memw(r28+#128) = r0 }\n"
    "  { r28 = ##save }\n"
    "  { r17:16 = memd(r28+#0) }\n  { r19:18 = memd(r28+#8) }\n  { r21:20 = memd(r28+#16) }\n"
    "  { r23:22 = memd(r28+#24) }\n  { r25:24 = memd(r28+#32) }\n  { r27:26 = memd(r28+#40) }\n"
    "  { r29 = memw(r28+#48) }\n  { r31:30 = memd(r28+#56) }\n"
    "  { jumpr r31 }\n"
    /* copied to the exits: position-independent */
    ".globl stub0\n.globl stub1\n.globl stub2\n.globl stub_end\n"
    "stub0:\n  { r28 = ##back0 }\n  { jumpr r28 }\n"
    "stub1:\n  { r28 = ##back1 }\n  { jumpr r28 }\n"
    "stub2:\n  { r28 = ##back2 }\n  { jumpr r28 }\n"
    "stub_end:\n");

static sigjmp_buf env;

static volatile int running;

/* A fault of the packet: back to main. Any other (the packet wrote over the
 * harness): give up, so that the test sees the end of the output. */
static void on_fault(int sig)
{
    if (!running) _exit(3);
    running = 0;
    siglongjmp(env, sig);
}

/* The data area's bytes, from the seed (test/CpuHexagon.hs computes the same). */
static uint8_t fill(uint32_t seed, uint32_t i)
{
    uint32_t x = i * 2654435761u + seed * 40503u;
    return (uint8_t)(x >> 11);
}

int main(void)
{
    static char line[4096];
    static uint8_t before[DATALEN];
    if (mmap(DATA, DATALEN, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != DATA
        || mmap(CODE, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != CODE) {
        printf("mmap failed\n");
        return 1;
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fault;
    sa.sa_flags = SA_NODEFER;
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
    sigaction(SIGALRM, &sa, NULL);   /* a packet that never comes back */
    size_t stublen = (size_t)((uint8_t *)stub1 - (uint8_t *)stub0);
    while (fgets(line, sizeof line, stdin)) {
        char *words = strtok(line, " \n");
        if (!words) continue;
        for (int i = 0; i < 33; i++) st[i] = strtoul(strtok(NULL, " \n"), NULL, 16);
        uint32_t seed = strtoul(strtok(NULL, " \n"), NULL, 16);
        for (uint32_t i = 0; i < DATALEN; i++) DATA[i] = before[i] = fill(seed, i);

        uint32_t n = 0;
        for (char *w = strtok(words, ","); w && n < 16; w = strtok(NULL, ",")) {
            uint32_t v = strtoul(w, NULL, 16);
            memcpy(CODE + 4 * n++, &v, 4);
        }
        memcpy(CODE + 4 * n, (void *)stub0, stublen);
        memcpy(CODE + 0x80, (void *)stub1, stublen);
        memcpy(CODE + 0xc0, (void *)stub2, stublen);

        int sig = sigsetjmp(env, 1);
        if (sig) {
            alarm(0);
            printf("FAULT %d\n", sig);
            fflush(stdout);
            continue;
        }
        alarm(2);
        running = 1;
        run_packet();
        running = 0;
        alarm(0);
        printf("OK %lu", (unsigned long)exitv);
        for (int i = 0; i < 33; i++) printf(" %lx", (unsigned long)st[i]);
        printf(" ");
        int any = 0;
        for (uint32_t i = 0; i < DATALEN; i++)
            if (DATA[i] != before[i]) { printf("%s%lx=%x", any ? "," : "", (unsigned long)i, DATA[i]); any = 1; }
        if (!any) printf("-");
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
