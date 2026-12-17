/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* What C cannot say: a context switch between two stacks, and an instruction
 * that is not lifted (cpuid).
 * Assembly: switch_stack, maker */
#include <stdint.h>

void switch_stack(uintptr_t *from, uintptr_t to);
__asm__(".text\n.globl switch_stack\n.type switch_stack, @function\nswitch_stack:\n"
        " push %rbp\n push %rbx\n push %r12\n push %r13\n push %r14\n push %r15\n"
        " mov %rsp, (%rdi)\n mov %rsi, %rsp\n"
        " pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbx\n pop %rbp\n ret\n"
        ".size switch_stack, . - switch_stack\n");

static uint64_t own_stack[512];
static uintptr_t main_sp, other_sp;
static uint32_t channel;
uint32_t switches;

__attribute__((noinline)) static void give(uint32_t v)
{
    channel = v;
    switches++;
    switch_stack(&other_sp, main_sp);
}

/* runs on its own stack, and never returns */
__attribute__((noinline)) void generator(void)
{
    uint32_t a = 1, b = 1;
    for (;;) {
        uint32_t next = a + b;
        give(a);
        a = b;
        b = next;
    }
}

__attribute__((noinline)) uint32_t resume(void)
{
    switch_stack(&main_sp, other_sp);
    return channel;
}

uint32_t t_fibonacci(uint32_t a)
{
    uint32_t sum = 0;
    uintptr_t *top = (uintptr_t *)(own_stack + 504);
    top[-2] = (uintptr_t)generator;
    other_sp = (uintptr_t)(top - 8);        /* six registers, the address */
    for (uint32_t i = 0; i < (a & 15) + 1; i++)
        sum = sum * 3 + resume();
    /* (what is left there has addresses of code, which differ) */
    for (uint32_t i = 0; i < 512; i++) own_stack[i] = 0;
    main_sp = other_sp = 0;
    return sum;
}

__attribute__((noinline)) uint32_t maker(uint32_t leaf)
{
    uint32_t a = leaf, b, c = 0, d;
    __asm__ volatile("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
    return b ^ (c * 3u) ^ (d * 5u);
}

uint32_t t_maker(uint32_t a)
{
    return maker(0) + a;
}
