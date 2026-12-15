/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: clamp / min / max / abs helpers and ternary chains */
#include <stdint.h>

int32_t clamp_hits;

static int32_t imin(int32_t a, int32_t b) { return a < b ? a : b; }
static int32_t imax(int32_t a, int32_t b) { return a > b ? a : b; }
static uint32_t umin(uint32_t a, uint32_t b) { return a < b ? a : b; }

static uint32_t iabs_u(int32_t x)
{
    return x < 0 ? 0u - (uint32_t)x : (uint32_t)x;
}

int32_t t_clamp(int32_t x, int16_t lo, int16_t hi)
{
    int32_t l = lo, h = hi;
    if (l > h) {
        int32_t t = l;
        l = h;
        h = t;
    }
    if (x < l || x > h)
        clamp_hits++;
    return imin(imax(x, l), h);
}

uint32_t t_abs_diff(int32_t a, int32_t b)
{
    uint32_t d = a > b ? (uint32_t)a - (uint32_t)b : (uint32_t)b - (uint32_t)a;
    return umin(d, iabs_u(a) + iabs_u(b));
}

int8_t t_sign3(int32_t x, int32_t y)
{
    return (int8_t)(x > y ? 1 : x < y ? -1 : x == 0 ? 0 : 2);
}

uint8_t t_level(uint16_t v)
{
    return v < 100 ? 0 :
           v < 500 ? 1 :
           v < 1000 ? 2 :
           v < 5000 ? 3 :
           v < 20000 ? 4 : 5;
}
