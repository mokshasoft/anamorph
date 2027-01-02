/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Accesses through fs, whose base is not 0: Linux keeps the thread's block
 * there, and its first word is its own address, so what is read through fs
 * can be read through that pointer too, and has to be the same. (The word at
 * 0x28 is the stack protector's, another in each run: only compared.) */
#include <stdint.h>

static uint32_t same;

/* both reads are of one word */
uint32_t t_guard(uint32_t x)
{
    uint64_t *block, guard;
    __asm__ volatile("mov %%fs:0, %0" : "=r"(block));
    __asm__ volatile("mov %%fs:0x28, %0" : "=r"(guard));
    same += block[5] == guard;
    return x + (block[5] == guard);
}

/* by a register, with an index, and of a byte */
uint32_t t_indexed(uint32_t x)
{
    uint64_t *block, at = 0x20, i = x % 8;
    uint8_t byte;
    __asm__ volatile("mov %%fs:0, %0" : "=r"(block));
    __asm__ volatile("movb %%fs:8(%1,%2), %0" : "=q"(byte) : "r"(at), "r"(i));
    return byte == ((uint8_t *)block)[0x28 + i] ? x : ~x;
}

/* a store: the word is changed through the pointer, put back through fs */
uint32_t t_store(uint32_t x)
{
    uint64_t *block, guard, now;
    __asm__ volatile("mov %%fs:0, %0" : "=r"(block));
    guard = block[5];
    *(volatile uint64_t *)&block[5] = x;
    __asm__ volatile("mov %%fs:0x28, %0" : "=r"(now) : : "memory");
    __asm__ volatile("mov %0, %%fs:0x28" : : "r"(guard) : "memory");
    return (uint32_t)now + (*(volatile uint64_t *)&block[5] == guard);
}
