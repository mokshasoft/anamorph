/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single x86 instructions in 32-bit mode on the real CPU, for the
 * lifter test (CpuX8632.hs).
 *
 * Each input line:   <insn hex> <eax> <ecx> <edx> <ebx> <esp> <ebp> <esi> <edi> <eflags> <mem hex>
 * (registers in the order of their numbers; mem = 256 bytes at DATA).
 * Each output line, one of
 *   OK <eax> ... <edi> <eflags> <eip> <outside> <mem hex>
 *   FAULT <signal> <eip>          it trapped (divide error, no such access, no such instruction)
 *   TIMEOUT                       it never left the code
 *   REFUSED                       it would call the kernel or leave 32-bit mode
 * eip is where the CPU went: the next instruction, or what was jumped to.
 * outside counts the bytes of DATA's page it changed beyond the 256.
 *
 * The code is at CODE, in a page full of int3: wherever it goes, the next
 * thing that runs is a trap, and the state is what the kernel saved there.
 * It is started the same way, by changing what a signal returns to. So no
 * register is needed here: esp and ebp are as free as the others, and
 * jumps, calls and returns run too. Nothing of this program is in the page,
 * which the instruction cannot write.
 *
 * fs and gs have bases of their own, FSBASE and GSBASE: the first above
 * DATA (an address is right only if the sum wraps), the second 0x8000 below
 * it (so that a 16-bit address reaches DATA).
 *
 * Only eflags' CF, PF, AF, ZF, SF and OF are set; DF is clear, and given back.
 */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <ucontext.h>
#include <unistd.h>

#ifndef __i386__
#error "a 32-bit program"
#endif

#define DATA ((uint8_t *)0x10000000)
#define DATALEN 256
#define PAGE 4096
#define CODEPAGE 0x11000000u
#define CODE (CODEPAGE + 0x800)
#define FSBASE 0x30000000u
#define GSBASE 0x0FFF8000u
#define FLAGS 0x8D5

struct descriptor { /* struct user_desc of the kernel */
    unsigned entry, base, limit;
    unsigned seg32 : 1, contents : 2, read_only : 1, pages : 1, not_present : 1, useable : 1;
};

static const int numbers[8] = { REG_EAX, REG_ECX, REG_EDX, REG_EBX, REG_ESP, REG_EBP, REG_ESI, REG_EDI };

static uint32_t st[8], flags;             /* before, then after */
static uint32_t ended_at;
static volatile int running, result;      /* result: 0 done, else the signal */
static gregset_t home;
static int fs_sel, gs_sel;

/* The first int3 (in go) enters the code, the next signal leaves it. */
static void on_signal(int sig, siginfo_t *si, void *u) {
    (void)si;
    greg_t *g = ((ucontext_t *)u)->uc_mcontext.gregs;
    if (!running) {
        if (sig != SIGTRAP) { if (sig == SIGALRM) return; signal(sig, SIG_DFL); return; }
        memcpy(home, g, sizeof home);
        for (int i = 0; i < 8; i++) g[numbers[i]] = (greg_t)st[i];
        g[REG_UESP] = (greg_t)st[4];
        g[REG_EFL] = (greg_t)(flags | 0x202);
        g[REG_EIP] = (greg_t)CODE;
        g[REG_FS] = fs_sel;
        g[REG_GS] = gs_sel;
        running = 1;
        return;
    }
    for (int i = 0; i < 8; i++) st[i] = (uint32_t)g[numbers[i]];
    st[4] = (uint32_t)g[REG_UESP];
    flags = (uint32_t)g[REG_EFL];
    ended_at = (uint32_t)g[REG_EIP];
    result = sig;
    if (sig == SIGTRAP && g[REG_TRAPNO] == 3) {
        ended_at--;
        result = 0;
    }
    /* fetching the next instruction: it went there, to where nothing is */
    if (sig == SIGSEGV && g[REG_TRAPNO] == 14 && (g[REG_ERR] & 0x10))
        result = 0;
    memcpy(g, home, sizeof home);
    running = 0;
}

__attribute__((noinline)) static void go(void) {
    __asm__ volatile("int3" : : : "memory", "cc");
}

static int segment(uint32_t base) {
    struct descriptor d;
    memset(&d, 0, sizeof d);
    d.entry = (unsigned)-1;
    d.base = base;
    d.limit = 0xFFFFF;
    d.seg32 = 1;
    d.pages = 1;
    d.useable = 1;
    if (syscall(SYS_set_thread_area, &d)) { perror("set_thread_area"); return -1; }
    return (int)(d.entry * 8 + 3);
}

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* -1: not hex, an odd number of digits, or too many */
static int unhex(const char *s, uint8_t *out, int max) {
    int n = 0;
    while (*s) {
        int a = hexval(s[0]), b = a < 0 ? -1 : hexval(s[1]);
        if (b < 0 || n >= max) return -1;
        out[n++] = (uint8_t)(a * 16 + b);
        s += 2;
    }
    return n;
}

/* What would reach the kernel, or change cs: int, sysenter, syscall, far
 * calls, jumps and returns, iret. */
static int refused(const uint8_t *b, int n) {
    int i = 0;
    while (i < n && (b[i] == 0x66 || b[i] == 0x67 || b[i] == 0xF0 || b[i] == 0xF2 || b[i] == 0xF3
                     || b[i] == 0x26 || b[i] == 0x2E || b[i] == 0x36 || b[i] == 0x3E || b[i] == 0x64 || b[i] == 0x65)) i++;
    if (i >= n) return 1;
    int next = i + 1 < n ? b[i + 1] : 0, reg = (next >> 3) & 7;
    switch (b[i]) {
    case 0xCD: case 0xCE: case 0xCF: case 0xCA: case 0xCB: case 0x9A: case 0xEA: return 1;
    case 0x0F: return next == 0x05 || next == 0x34;
    case 0xFF: return reg == 3 || reg == 5;
    default: return 0;
    }
}

int main(void) {
    static uint8_t altstack[65536], before[PAGE];
    static char line[2048], insn[128], mem[1024];

    int fd = memfd_create("code", 0);
    if (fd < 0 || ftruncate(fd, PAGE)) { perror("memfd"); return 1; }
    uint8_t *code = mmap(NULL, PAGE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (code == MAP_FAILED
        || mmap((void *)CODEPAGE, PAGE, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, 0) != (void *)CODEPAGE
        || mmap(DATA, PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != DATA) {
        perror("mmap");
        return 1;
    }
    fs_sel = segment(FSBASE);
    gs_sel = segment(GSBASE);
    if (fs_sel < 0 || gs_sel < 0) return 1;

    stack_t ss;
    memset(&ss, 0, sizeof ss);
    ss.ss_sp = altstack;
    ss.ss_size = sizeof altstack;
    sigaltstack(&ss, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_signal;
    sa.sa_flags = SA_NODEFER | SA_SIGINFO | SA_ONSTACK;
    static const int sigs[] = { SIGTRAP, SIGFPE, SIGSEGV, SIGILL, SIGBUS, SIGALRM };
    for (unsigned i = 0; i < sizeof sigs / sizeof *sigs; i++) sigaction(sigs[i], &sa, NULL);

    while (fgets(line, sizeof line, stdin)) {
        uint8_t bytes[32];
        int off;
        char *p = line;
        if (sscanf(p, "%127s%n", insn, &off) != 1) continue;
        p += off;
        int ok = 1;
        for (int i = 0; i < 8 && ok; i++) { ok = sscanf(p, "%x%n", &st[i], &off) == 1; if (ok) p += off; }
        if (ok) { ok = sscanf(p, "%x%n", &flags, &off) == 1; if (ok) p += off; }
        ok = ok && sscanf(p, "%1023s", mem) == 1;
        memset(DATA, 0, PAGE);
        int n = unhex(insn, bytes, sizeof bytes);
        if (!ok || n <= 0 || unhex(mem, DATA, DATALEN) != DATALEN) { printf("BADLINE\n"); fflush(stdout); continue; }
        if (refused(bytes, n)) { printf("REFUSED\n"); fflush(stdout); continue; }
        memcpy(before, DATA, PAGE);
        memset(code, 0xCC, PAGE);
        memcpy(code + (CODE - CODEPAGE), bytes, (size_t)n);
        flags &= FLAGS;

        struct itimerval t = { { 0, 0 }, { 1, 0 } }, none = { { 0, 0 }, { 0, 0 } };
        setitimer(ITIMER_REAL, &t, NULL);
        go();
        setitimer(ITIMER_REAL, &none, NULL);

        if (result == SIGALRM) {
            printf("TIMEOUT\n");
        } else if (result) {
            printf("FAULT %d %x\n", result, ended_at);
        } else {
            int outside = 0;
            for (int i = DATALEN; i < PAGE; i++) outside += DATA[i] != before[i];
            printf("OK");
            for (int i = 0; i < 8; i++) printf(" %x", st[i]);
            printf(" %x %x %d ", flags & (FLAGS | 0x400), ended_at, outside);
            for (int i = 0; i < DATALEN; i++) printf("%02x", DATA[i]);
            printf("\n");
        }
        fflush(stdout);
    }
    return 0;
}
