/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: functions called directly and through a table, with an argument
 * on the stack; 64-bit division with large numerators, its remainder alone */
#include <stdint.h>

struct range { uint64_t low, high; };
uint32_t seen[4];
struct range last;

/* (the third argument in two registers, so on ARM r3 is left over) */
__attribute__((noinline)) uint32_t weighed(int16_t a, uint32_t b, uint64_t c, int32_t d)
{
    seen[0] += 1;
    return (uint32_t)a + b * 3u + (uint32_t)c - (uint32_t)d * 7u;
}

__attribute__((noinline)) uint32_t shifted(int16_t a, uint32_t b, uint64_t c, int32_t d)
{
    seen[1] += b;
    return (uint32_t)(c >> 32) ^ (b << (a & 7)) ^ (uint32_t)d;
}

uint32_t (*const handlers[2])(int16_t, uint32_t, uint64_t, int32_t) = { weighed, shifted };

uint32_t t_table(uint32_t a, int32_t b, uint16_t n)
{
    uint64_t wide = ((uint64_t)a << 16) + (uint32_t)b;
    uint32_t direct = weighed((int16_t)n, a, wide, b);
    /* (its address is taken, so the frame stays in memory) */
    struct range r = { wide, wide * 3u };
    struct range *p = (n & 4) ? &last : &r;
    p->low += 1;
    return direct ^ handlers[n & 1]((int16_t)a, (uint32_t)p->low, p->high, b);
}

uint32_t t_quotient(uint32_t a, uint32_t b, uint32_t c)
{
    uint64_t n = ((uint64_t)a << 32) | b;
    uint64_t q = n / (c | 1u);
    return (uint32_t)(q >> 32) ^ (uint32_t)q;
}

uint32_t t_remainder(uint32_t a, uint32_t b, uint32_t c)
{
    uint64_t n = ((uint64_t)a << 32) | b;
    return (uint32_t)(n % (((uint64_t)(c & 0xffffu) << 20) | 1u)) + (uint32_t)(n % (c | 1u));
}

int32_t t_signed(int32_t a, uint32_t b, int32_t c)
{
    int64_t n = (int64_t)(((uint64_t)(uint32_t)(a >> 1) << 32) | b);
    int32_t d = (c >> 1) | 1;
    if (d == -1) d = 1;
    return (int32_t)(n / d) ^ (int32_t)(n % d);
}
