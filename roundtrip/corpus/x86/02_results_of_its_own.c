/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Results where the calling convention has none, as code written by hand
 * gives them: a second one in rcx, one a function in between hands on, three
 * at once, one in the carry flag; and a register whose low byte alone is
 * written after the call, of which nothing of the callee's is read. */
#include <stdint.h>

#define FUNCTION(name, body) \
    __asm__(".text\n.globl " #name "\n.type " #name ", @function\n" #name ":\n" body ".size " #name ", . - " #name "\n")

/* rax = 3 a, rcx = a + 7 */
FUNCTION(two, " lea (%rdi,%rdi,2), %rax\n lea 7(%rdi), %rcx\n ret\n");
/* rax changed, rcx as two left it */
FUNCTION(between, " call two\n xor $0x55, %rax\n ret\n");
/* rax, r8, r9 */
FUNCTION(three, " mov %rdi, %rax\n lea 1(%rdi), %r8\n imul $5, %rdi, %r9\n ret\n");
/* carry: whether the argument is odd */
FUNCTION(odd, " bt $0, %edi\n ret\n");

uint32_t t_second(uint32_t a);
FUNCTION(t_second, " mov %edi, %edi\n call two\n add %rcx, %rax\n ret\n");

uint32_t t_handed_on(uint32_t a);
FUNCTION(t_handed_on, " mov %edi, %edi\n call between\n shl $3, %rcx\n sub %rcx, %rax\n ret\n");

uint32_t t_three(uint32_t a);
FUNCTION(t_three, " mov %edi, %edi\n call three\n imul %r8, %rax\n xor %r9, %rax\n ret\n");

uint32_t t_carry(uint32_t a);
FUNCTION(t_carry, " call odd\n jc 1f\n mov $10, %eax\n ret\n1: lea 20(%rdi), %eax\n ret\n");

uint32_t t_low_byte(uint32_t a);
FUNCTION(t_low_byte, " mov %edi, %edi\n call two\n mov $5, %cl\n movzbl %cl, %ecx\n add %rcx, %rax\n ret\n");

uint32_t t_way_round(uint32_t a);
FUNCTION(t_way_round, " mov %edi, %edi\n call two\n test $1, %al\n jz 1f\n mov $9, %ecx\n1: add %rcx, %rax\n ret\n");
