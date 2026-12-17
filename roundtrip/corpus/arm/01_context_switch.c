/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* What C cannot say: a context switch between two stacks, and an instruction
 * that is not lifted (ldrex, strex).
 * Assembly: switch_stack, atomic_add */
#include <stdint.h>

void switch_stack(uintptr_t *from, uintptr_t to);
__asm__(".syntax unified\n.text\n.thumb\n.thumb_func\n.globl switch_stack\n.type switch_stack, %function\nswitch_stack:\n"
        " push {r4-r11, lr}\n mov r2, sp\n str r2, [r0]\n mov sp, r1\n pop {r4-r11, pc}\n"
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
    top[-1] = (uintptr_t)generator;
    other_sp = (uintptr_t)(top - 9);        /* eight registers, the address */
    for (uint32_t i = 0; i < (a & 15) + 1; i++)
        sum = sum * 3 + resume();
    /* (what is left there has addresses of code, which differ) */
    for (uint32_t i = 0; i < 512; i++) own_stack[i] = 0;
    main_sp = other_sp = 0;
    return sum;
}

static uint32_t total;

__attribute__((noinline)) uint32_t atomic_add(volatile uint32_t *at, uint32_t n)
{
    uint32_t now, failed;
    do {
        __asm__ volatile("ldrex %0, [%1]" : "=r"(now) : "r"(at) : "memory");
        now += n;
        __asm__ volatile("strex %0, %2, [%1]" : "=&r"(failed) : "r"(at), "r"(now) : "memory");
    } while (failed);
    return now;
}

uint32_t t_atomic(uint32_t a, uint32_t b)
{
    uint32_t x = atomic_add(&total, a);
    return x ^ atomic_add(&total, b) * 3u;
}
