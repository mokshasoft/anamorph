/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: signed and unsigned division / modulo by constants and by guarded variables */
#include <stdint.h>

int32_t rem_out;
uint32_t div_by_zero_count;

static int16_t div16(int16_t a, int8_t b)
{
    int32_t q;
    if (b == 0)
        return 0;
    q = (int32_t)a / b;               /* -32768 / -1 does not fit in 16 bits */
    return (int16_t)(q > 32767 ? 32767 : q);
}

int32_t t_sdiv_const(int32_t x)
{
    int32_t a = x / 3;
    int32_t b = x / 10;
    int32_t c = x / -7;
    int32_t d = x % 16;
    int32_t e = x / 64;
    int32_t f = x % 1000;
    rem_out = d + f;
    return (int32_t)((uint32_t)a + (uint32_t)b * 3u + (uint32_t)c * 5u + (uint32_t)e * 7u);
}

uint32_t t_udiv_const(uint32_t x)
{
    uint32_t a = x / 3u;
    uint32_t b = x / 10u;
    uint32_t c = x / 1000u;
    uint32_t d = x % 7u;
    uint32_t e = x / 65536u;
    uint32_t f = x % 60u;
    return a ^ (b << 1) ^ (c << 2) ^ (d << 24) ^ e ^ (f << 26);
}

int32_t t_sdiv_var(int32_t num, int32_t den)
{
    int32_t q, r;
    if (den == 0) {
        div_by_zero_count++;
        return 0;
    }
    if (den == -1 && num == INT32_MIN)
        return INT32_MIN;
    q = num / den;
    r = num % den;
    rem_out = r;
    return q;
}

uint32_t t_udiv_var(uint32_t num, uint16_t den, uint8_t den8)
{
    uint32_t q1, q2;
    rem_out = div16((int16_t)num, (int8_t)den8);
    if (den == 0 || den8 == 0) {
        div_by_zero_count++;
        return 0xFFFFFFFFu;
    }
    q1 = num / den;
    q2 = (num % den) / den8;
    return q1 + (q2 << 16);
}

/* what C leaves undefined and ARM's instructions do not: by 0, and the one
 * quotient that does not fit */
#ifdef __ARM_FEATURE_IDIV
static uint32_t udiv(uint32_t a, uint32_t b)
{
    uint32_t q;
    __asm__("udiv %0, %1, %2" : "=r"(q) : "r"(a), "r"(b));
    return q;
}

static int32_t sdiv(int32_t a, int32_t b)
{
    int32_t q;
    __asm__("sdiv %0, %1, %2" : "=r"(q) : "r"(a), "r"(b));
    return q;
}
#else
static uint32_t udiv(uint32_t a, uint32_t b)
{
    return b == 0 ? 0 : a / b;
}

static int32_t sdiv(int32_t a, int32_t b)
{
    return b == 0 ? 0 : b == -1 ? (int32_t)(0u - (uint32_t)a) : a / b;
}
#endif

int32_t t_div_any(int32_t a, int32_t b)
{
    uint32_t q = udiv((uint32_t)a, (uint32_t)b & 3u);
    int32_t s = sdiv(a, b % 3);
    /* (a compiler that took b for not 0, having divided by it, would drop
     * this) */
    if (b % 3 == 0)
        s += 77;
    return (int32_t)((uint32_t)s * 3u + q + (uint32_t)sdiv(INT32_MIN, b % 3));
}
