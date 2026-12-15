/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: bool-returning predicates combined by callers (_Bool returns, setcc-style code) */
#include <stdint.h>

uint32_t pred_mask;

static _Bool is_pow2(uint32_t x) { return x != 0 && (x & (x - 1u)) == 0; }
static _Bool is_digit(uint8_t c) { return c >= '0' && c <= '9'; }
static _Bool is_alpha(uint8_t c) { return (uint8_t)((c | 0x20u) - 'a') < 26u; }
static _Bool in_range(int32_t x, int32_t lo, int32_t hi) { return x >= lo && x <= hi; }

static _Bool is_leap(uint32_t y)
{
    return (y % 4u == 0 && y % 100u != 0) || y % 400u == 0;
}

static _Bool is_prime_small(uint32_t n)
{
    uint32_t d;
    if (n < 2)
        return 0;
    if (n % 2u == 0)
        return n == 2;
    for (d = 3; d * d <= n && d < 256; d += 2)
        if (n % d == 0)
            return 0;
    return 1;
}

uint32_t t_preds(uint32_t x)
{
    uint32_t m = 0;
    m |= (uint32_t)is_pow2(x) << 0;
    m |= (uint32_t)is_digit((uint8_t)x) << 1;
    m |= (uint32_t)is_alpha((uint8_t)x) << 2;
    m |= (uint32_t)in_range((int32_t)x, -1000, 1000) << 3;
    m |= (uint32_t)is_leap(x & 0xFFFFu) << 4;
    m |= (uint32_t)is_prime_small(x & 0xFFFFu) << 5;
    m |= (uint32_t)(is_digit((uint8_t)x) || is_alpha((uint8_t)x)) << 6;
    m |= (uint32_t)(is_pow2(x) != is_prime_small(x & 0xFFu)) << 7;
    pred_mask = m;
    return m;
}

uint8_t t_valid_ident(uint32_t packed)
{
    uint8_t c0 = (uint8_t)packed, c1 = (uint8_t)(packed >> 8);
    uint8_t c2 = (uint8_t)(packed >> 16), c3 = (uint8_t)(packed >> 24);
    _Bool ok = (is_alpha(c0) || c0 == '_') &&
              (is_alpha(c1) || is_digit(c1) || c1 == '_') &&
              (c2 == 0 || is_alpha(c2) || is_digit(c2)) &&
              !(c2 == 0 && c3 != 0);
    return ok;
}

uint16_t t_count_primes(uint16_t lo, uint8_t span)
{
    uint32_t n, cnt = 0;
    for (n = lo; n < (uint32_t)lo + (span & 63u); n++)
        cnt += is_prime_small(n);
    return (uint16_t)cnt;
}
