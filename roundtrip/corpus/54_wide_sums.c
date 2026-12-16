/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: 64-bit sums, differences and comparisons, where the low half carries into the high one */
#include <stdint.h>

int64_t total;
uint64_t ticks;

static uint64_t wide(uint32_t hi, uint32_t lo)
{
    return ((uint64_t)hi << 32) | lo;
}

uint32_t t_add_high(uint32_t a, uint32_t b, uint32_t c, uint32_t d)
{
    uint64_t s = wide(a, b) + wide(c, d);
    ticks = s;
    return (uint32_t)(s >> 32);
}

uint32_t t_sub_high(uint32_t a, uint32_t b, uint32_t c, uint32_t d)
{
    uint64_t s = wide(a, b) - wide(c, d);
    ticks = s;
    return (uint32_t)(s >> 32);
}

int32_t t_accumulate(int32_t a, int32_t b)
{
    total += a;
    total -= (int64_t)b * 3;
    return (int32_t)(total >> 16);
}

uint32_t t_carry_out(uint32_t a, uint32_t b)
{
    uint32_t s = a + b;
    return s + (s < a);
}

int16_t t_compare(uint32_t a, uint32_t b, uint32_t c, uint32_t d)
{
    uint64_t x = wide(a, b), y = wide(c, d);
    if (x < y)
        return -1;
    return (int16_t)(x > y) + (int16_t)((int64_t)x < (int64_t)y) * 2;
}
