/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single x86-64 instructions on the real CPU, for the lifter test.
 *
 * Each input line:   <insn hex> <rax> <rcx> ... <r15> <rflags> <xmm0> ... <mem hex>
 * (16 register values in hex, rsp's ignored; 32 halves of xmm registers, the
 * low one first; mem = 256 bytes of the data area at DATA). Each output line:
 *   OK <rax> ... <r15> <rflags> <xmm0> ... <mem hex>      or      FAULT
 *
 * The instruction runs from an executable page, followed by a jump back.
 * It must not use rsp or change control flow; memory operands must point
 * into the data area. The base of gs is GSBASE. A trapping instruction (divide error) reports FAULT.
 */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <asm/prctl.h>

#define DATA ((uint8_t *)0x10000000)
#define DATALEN 256
#define GSBASE 0x30000000ul

struct state { uint64_t r[16]; uint64_t flags; uint64_t x[32]; };

struct state st;
uint64_t saved_rsp;
uint8_t *code;
static sigjmp_buf env;

void run_insn(void);
void back(void);

/* run_insn: load st, jump to code, which jumps back to `back`, store st. */
__asm__(
    ".globl run_insn\n"
    "run_insn:\n"
    "  push %rbx; push %rbp; push %r12; push %r13; push %r14; push %r15\n"
    "  mov %rsp, saved_rsp(%rip)\n"
    "  lea st(%rip), %rdi\n"
    "  movups 136(%rdi), %xmm0\n"
    "  movups 152(%rdi), %xmm1\n"
    "  movups 168(%rdi), %xmm2\n"
    "  movups 184(%rdi), %xmm3\n"
    "  movups 200(%rdi), %xmm4\n"
    "  movups 216(%rdi), %xmm5\n"
    "  movups 232(%rdi), %xmm6\n"
    "  movups 248(%rdi), %xmm7\n"
    "  movups 264(%rdi), %xmm8\n"
    "  movups 280(%rdi), %xmm9\n"
    "  movups 296(%rdi), %xmm10\n"
    "  movups 312(%rdi), %xmm11\n"
    "  movups 328(%rdi), %xmm12\n"
    "  movups 344(%rdi), %xmm13\n"
    "  movups 360(%rdi), %xmm14\n"
    "  movups 376(%rdi), %xmm15\n"
    "  pushq 128(%rdi); popfq\n"
    "  mov 0(%rdi), %rax; mov 8(%rdi), %rcx; mov 16(%rdi), %rdx; mov 24(%rdi), %rbx\n"
    "  mov 40(%rdi), %rbp; mov 48(%rdi), %rsi\n"
    "  mov 64(%rdi), %r8; mov 72(%rdi), %r9; mov 80(%rdi), %r10; mov 88(%rdi), %r11\n"
    "  mov 96(%rdi), %r12; mov 104(%rdi), %r13; mov 112(%rdi), %r14; mov 120(%rdi), %r15\n"
    "  mov 56(%rdi), %rdi\n"
    "  jmp *code(%rip)\n"
    ".globl back\n"
    "back:\n"
    "  pushfq\n"
    "  push %rdi\n"
    "  lea st(%rip), %rdi\n"
    "  mov %rax, 0(%rdi); mov %rcx, 8(%rdi); mov %rdx, 16(%rdi); mov %rbx, 24(%rdi)\n"
    "  mov %rbp, 40(%rdi); mov %rsi, 48(%rdi)\n"
    "  mov %r8, 64(%rdi); mov %r9, 72(%rdi); mov %r10, 80(%rdi); mov %r11, 88(%rdi)\n"
    "  mov %r12, 96(%rdi); mov %r13, 104(%rdi); mov %r14, 112(%rdi); mov %r15, 120(%rdi)\n"
    "  pop %rax; mov %rax, 56(%rdi)\n"
    "  pop %rax; mov %rax, 128(%rdi)\n"
    "  movups %xmm0, 136(%rdi)\n"
    "  movups %xmm1, 152(%rdi)\n"
    "  movups %xmm2, 168(%rdi)\n"
    "  movups %xmm3, 184(%rdi)\n"
    "  movups %xmm4, 200(%rdi)\n"
    "  movups %xmm5, 216(%rdi)\n"
    "  movups %xmm6, 232(%rdi)\n"
    "  movups %xmm7, 248(%rdi)\n"
    "  movups %xmm8, 264(%rdi)\n"
    "  movups %xmm9, 280(%rdi)\n"
    "  movups %xmm10, 296(%rdi)\n"
    "  movups %xmm11, 312(%rdi)\n"
    "  movups %xmm12, 328(%rdi)\n"
    "  movups %xmm13, 344(%rdi)\n"
    "  movups %xmm14, 360(%rdi)\n"
    "  movups %xmm15, 376(%rdi)\n"
    "  mov saved_rsp(%rip), %rsp\n"
    "  pop %r15; pop %r14; pop %r13; pop %r12; pop %rbp; pop %rbx\n"
    "  ret\n");

static void on_fault(int sig) { (void)sig; siglongjmp(env, 1); }

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int unhex(const char *s, uint8_t *out, int max) {
    int n = 0;
    while (s[0] && s[1] && n < max) {
        int a = hexval(s[0]), b = hexval(s[1]);
        if (a < 0 || b < 0) break;
        out[n++] = (uint8_t)(a * 16 + b);
        s += 2;
    }
    return n;
}

int main(void) {
    code = mmap(NULL, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mmap(DATA, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != DATA) {
        perror("mmap data");
        return 1;
    }
    if (syscall(SYS_arch_prctl, ARCH_SET_GS, GSBASE)) {
        perror("gs");
        return 1;
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fault;
    sa.sa_flags = SA_NODEFER;
    sigaction(SIGFPE, &sa, NULL);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);

    static char line[8192], insn[64], mem[1024];
    while (fgets(line, sizeof line, stdin)) {
        uint64_t r[16], x[32], fl;
        char *p = line;
        int off;
        if (sscanf(p, "%63s%n", insn, &off) != 1) continue;
        p += off;
        for (int i = 0; i < 16; i++) { sscanf(p, "%lx%n", &r[i], &off); p += off; }
        sscanf(p, "%lx%n", &fl, &off); p += off;
        for (int i = 0; i < 32; i++) { sscanf(p, "%lx%n", &x[i], &off); p += off; }
        sscanf(p, "%1023s", mem);

        uint8_t bytes[32];
        int n = unhex(insn, bytes, 16);
        memcpy(code, bytes, n);
        /* jmp *0(%rip); .quad back */
        code[n] = 0xFF; code[n + 1] = 0x25; memset(code + n + 2, 0, 4);
        uint64_t b = (uint64_t)back;
        memcpy(code + n + 6, &b, 8);
        __builtin___clear_cache((char *)code, (char *)code + n + 14);

        memset(DATA, 0, DATALEN);
        unhex(mem, DATA, DATALEN);
        memcpy(st.r, r, sizeof r);
        memcpy(st.x, x, sizeof x);
        /* only the arithmetic flags; keep the reserved bit and IF */
        st.flags = (fl & 0x8D5) | 0x202;

        if (sigsetjmp(env, 1) == 0) {
            run_insn();
            printf("OK");
            for (int i = 0; i < 16; i++) printf(" %lx", st.r[i]);
            printf(" %lx", st.flags & 0x8D5);
            for (int i = 0; i < 32; i++) printf(" %lx", st.x[i]);
            printf(" ");
            for (int i = 0; i < DATALEN; i++) printf("%02x", DATA[i]);
            printf("\n");
        } else {
            printf("FAULT\n");
        }
        fflush(stdout);
    }
    return 0;
}
