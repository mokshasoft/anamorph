/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: bit manipulation (popcount, clz/ctz by loop, bit reversal, rotate, parity) */
#include <stdint.h>

uint32_t last_popcount;

static uint32_t popcount_loop(uint32_t x)
{
    uint32_t n = 0;
    while (x) {
        x &= x - 1u;
        n++;
    }
    return n;
}

static uint32_t clz_loop(uint32_t x)
{
    uint32_t n = 0;
    if (x == 0)
        return 32;
    while (!(x & 0x80000000u)) {
        x <<= 1;
        n++;
    }
    return n;
}

static uint32_t ctz_loop(uint32_t x)
{
    uint32_t n = 0;
    if (x == 0)
        return 32;
    while ((x & 1u) == 0) {
        x >>= 1;
        n++;
    }
    return n;
}

static uint32_t rotl(uint32_t x, uint32_t r)
{
    r &= 31u;
    if (r == 0)
        return x;
    return (x << r) | (x >> (32u - r));
}

uint32_t t_popcount(uint32_t x)
{
    uint32_t swar = x - ((x >> 1) & 0x55555555u);
    swar = (swar & 0x33333333u) + ((swar >> 2) & 0x33333333u);
    swar = (((swar + (swar >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24;
    last_popcount = popcount_loop(x);
    return swar * 256u + last_popcount;
}

uint32_t t_clz_ctz(uint32_t x)
{
    return clz_loop(x) << 8 | ctz_loop(x);
}

uint32_t t_reverse(uint32_t x)
{
    uint32_t r = 0, i;
    for (i = 0; i < 32; i++) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

uint32_t t_rotate_mix(uint32_t x, uint8_t r, int8_t s)
{
    uint32_t a = rotl(x, r);
    uint32_t b = rotl(x, 32u - (r & 31u));          /* rotate right */
    uint32_t sh = (uint32_t)(s < 0 ? -(int32_t)s : s) & 31u;
    uint32_t parity = popcount_loop(a ^ b) & 1u;
    return (a ^ (b >> sh)) + parity;
}
