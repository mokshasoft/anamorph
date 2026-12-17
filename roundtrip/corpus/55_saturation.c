/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: saturating arithmetic. For the C28x it is the compiler's intrinsics, which use the CPU's overflow mode, flag and counter; elsewhere the same in C */
#include <stdint.h>

/* (LIMIT keeps a that far from the largest and the smallest number) */
#ifdef __TMS320C28XX__
#define SUM3(a, b, c)     __sat((a) + (b) + (c))
#define LIMIT(a, l)       __sat32(a, l)
#define ABS16(a)          __abs16_sat(a)
#define HIGH16(a, n)      __sathigh16(a, n)
#define LOW16(a)          __satlow16(a)
#define BETWEEN(a, h, l)  __IQsat(a, h, l)
#else
static int32_t clamp(int64_t x, int32_t lo, int32_t hi)
{
    return x < lo ? lo : x > hi ? hi : (int32_t)x;
}

#define SUM3(a, b, c)     clamp((int64_t)(a) + (b) + (c), INT32_MIN, INT32_MAX)
#define LIMIT(a, l)       clamp(a, INT32_MIN + (l), INT32_MAX - (l))
#define ABS16(a)          ((int16_t)clamp((a) < 0 ? -(int32_t)(a) : (a), 0, 32767))
#define HIGH16(a, n)      LIMIT(a, (int32_t)(n) << 16)
#define LOW16(a)          ((int16_t)clamp(a, -32768, 32767))
#define BETWEEN(a, h, l)  clamp(a, l, h)
#endif

int32_t total;

int32_t t_sum3(int32_t a, int32_t b, int32_t c)
{
    total = SUM3(a, b, c);
    return total;
}

int32_t t_limit(int32_t a)
{
    return LIMIT(a, 2147000000L);
}

int16_t t_abs16(int16_t a)
{
    return ABS16(a);
}

int32_t t_high16(int32_t a)
{
    return HIGH16(a, 0x7F00);
}

int16_t t_low16(int32_t a)
{
    return LOW16(a);
}

int32_t t_between(int32_t a)
{
    return BETWEEN(a, 70000L, -50000L);
}

int32_t t_max64(int32_t a, uint32_t b, int32_t c, uint32_t d)
{
    int64_t x = (int64_t)(((uint64_t)(uint32_t)a << 32) | b);
    int64_t y = (int64_t)(((uint64_t)(uint32_t)c << 32) | d);
    int64_t m = x > y ? x : y;
    return (int32_t)(m >> 32) ^ (int32_t)m;
}

int16_t t_sign64(int32_t a, uint32_t b)
{
    int64_t x = (int64_t)(((uint64_t)(uint32_t)a << 32) | b);
    if (x < 0) return -1;
    return x > 0;
}
