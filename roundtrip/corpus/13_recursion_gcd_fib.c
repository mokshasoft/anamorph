/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: simple recursion (gcd, bounded fib, power, Ackermann-lite) with depth limits */
#include <stdint.h>

uint32_t max_depth_seen;
uint32_t call_count;

static uint32_t gcd_r(uint32_t a, uint32_t b, uint32_t depth)
{
    call_count++;
    if (depth > max_depth_seen)
        max_depth_seen = depth;
    if (b == 0)
        return a;
    if (depth >= 20) {                 /* depth cap: finish iteratively */
        while (b != 0) {
            uint32_t t = a % b;
            a = b;
            b = t;
        }
        return a;
    }
    return gcd_r(b, a % b, depth + 1);
}

static uint32_t fib_r(uint32_t n)
{
    call_count++;
    if (n < 2)
        return n;
    return fib_r(n - 1) + fib_r(n - 2);
}

static uint32_t pow_mod(uint32_t base, uint32_t exp, uint32_t mod)
{
    uint32_t half;
    if (exp == 0)
        return 1u % mod;
    half = pow_mod(base, exp / 2u, mod);
    half = (half * half) % mod;
    if (exp & 1u)
        half = (half * (base % mod)) % mod;
    return half;
}

uint32_t t_gcd(uint32_t a, uint32_t b)
{
    max_depth_seen = 0;
    return gcd_r(a, b, 0);
}

uint32_t t_fib(uint8_t n)
{
    return fib_r(n % 18u);
}

uint32_t t_pow_mod(uint16_t base, uint8_t exp, uint16_t mod)
{
    uint32_t m = (mod & 0x0FFFu) + 1u;  /* 1..4096, products fit in 32 bits */
    return pow_mod(base, exp, m);
}

int32_t t_digit_sum_r(int32_t x)
{
    uint32_t u = x < 0 ? 0u - (uint32_t)x : (uint32_t)x;
    if (u < 10)
        return (int32_t)u;
    return (int32_t)(u % 10u) + t_digit_sum_r((int32_t)(u / 10u));
}
