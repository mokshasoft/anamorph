/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Runs single Thumb-2 instructions (optionally behind an IT) for the lifter
 * test. Built for the Cortex-M3 with newlib's semihosting and run under
 * qemu-arm.
 *
 * Each input line:   <code hex> <r0> ... <r12> <apsr> <mem hex>
 * (mem = 256 bytes of the data area at DATA). Each output line:
 *   OK <r0> ... <r12> <apsr> <mem hex>
 *
 * The instructions run from an executable page, followed by a jump back.
 * They must not use sp, lr or pc; memory operands must point into the data
 * area. There is no handler for a fault: it ends the program, and the test
 * sees that lines are missing.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DATA ((uint8_t *)0x10000000)
#define CODE ((uint8_t *)0x11000000)
#define DATALEN 256

uint32_t st[14];                  /* r0-r12, apsr */

void run_insn(void);
void back(void);

__asm__(
    ".syntax unified\n.thumb\n.text\n.align 2\n"
    ".globl run_insn\n.thumb_func\n"
    "run_insn:\n"
    "  push {r4-r11, lr}\n"
    "  ldr r0, =st\n"
    "  ldr r1, [r0, #52]\n"
    "  msr apsr_nzcvq, r1\n"
    "  ldr lr, =0x11000001\n"
    "  ldmia.w r0, {r0-r12}\n"
    "  bx lr\n"
    /* nothing from here to the mrs changes the flags */
    ".globl back\n.thumb_func\n"
    "back:\n"
    "  push {r0}\n"
    "  ldr r0, =st\n"
    "  str r1, [r0, #4]\n  str r2, [r0, #8]\n  str r3, [r0, #12]\n"
    "  str r4, [r0, #16]\n  str r5, [r0, #20]\n  str r6, [r0, #24]\n"
    "  str r7, [r0, #28]\n  str.w r8, [r0, #32]\n  str.w r9, [r0, #36]\n"
    "  str.w r10, [r0, #40]\n  str.w r11, [r0, #44]\n  str.w r12, [r0, #48]\n"
    "  mrs r1, apsr\n"
    "  str r1, [r0, #52]\n"
    "  pop {r1}\n"
    "  str r1, [r0, #0]\n"
    "  pop {r4-r11, pc}\n"
    ".ltorg\n");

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

static int hexval(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

static int unhex(const char *s, uint8_t *out, int max)
{
    int n = 0;
    while (s[0] && s[1] && n < max) {
        int a = hexval(s[0]), b = hexval(s[1]);
        if (a < 0 || b < 0) break;
        out[n++] = (uint8_t)(a * 16 + b);
        s += 2;
    }
    return n;
}

int main(void)
{
    static char line[2048];
    if (map_at((uint32_t)DATA, 4096) != (uint32_t)DATA || map_at((uint32_t)CODE, 4096) != (uint32_t)CODE) {
        printf("mmap failed\n");
        return 1;
    }
    while (fgets(line, sizeof line, stdin)) {
        uint8_t code[16];
        char *p = strtok(line, " \n");
        if (!p) continue;
        int n = unhex(p, code, sizeof code);
        for (int i = 0; i < 14; i++) st[i] = strtoul(strtok(NULL, " \n"), NULL, 16);
        unhex(strtok(NULL, " \n"), DATA, DATALEN);

        memcpy(CODE, code, n);
        if (n & 2) { CODE[n] = 0x00; CODE[n + 1] = 0xBF; n += 2; }          /* nop */
        uint16_t jump[2] = { 0xF8DF, 0xF000 };                              /* ldr.w pc, [pc, #0] */
        uint32_t to = (uint32_t)back | 1;
        memcpy(CODE + n, jump, 4);
        memcpy(CODE + n + 4, &to, 4);
        __asm__ volatile("dsb\n isb");

        run_insn();
        printf("OK");
        for (int i = 0; i < 13; i++) printf(" %lx", (unsigned long)st[i]);
        printf(" %lx ", (unsigned long)(st[13] & 0xF0000000));
        for (int i = 0; i < DATALEN; i++) printf("%02x", DATA[i]);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
