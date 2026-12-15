/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: static helpers with 7-8 parameters (forces stack-passed arguments), mixed widths */
#include <stdint.h>

int32_t weighted_out;
uint16_t mixed_out;

static int32_t weighted8(int32_t a, int32_t b, int16_t c, int16_t d,
                         uint8_t e, uint8_t f, int32_t g, uint16_t h)
{
    /* all operands bounded by callers: |a|,|b|,|g| < 2^20 */
    int32_t r = a * 2 - b + c * 3 - d + e * 5 - f + g / 4 + (int32_t)(h >> 3);
    return r;
}

static uint16_t mix7(uint8_t a, uint16_t b, uint8_t c, uint16_t d,
                     uint8_t e, uint16_t f, uint8_t g)
{
    uint16_t r = (uint16_t)(a ^ b);
    r = (uint16_t)(r + c * d);
    r = (uint16_t)(r ^ (uint16_t)(e << 8));
    r = (uint16_t)(r - f);
    return (uint16_t)(r + g);
}

static int32_t bound20(int32_t x)
{
    return (int32_t)((uint32_t)x & 0xFFFFFu) - 0x80000;
}

int32_t t_weighted(int32_t a, int32_t b, int16_t c, int16_t d)
{
    int32_t r1 = weighted8(bound20(a), bound20(b), c, d, (uint8_t)a, (uint8_t)b, bound20(a ^ b), (uint16_t)c);
    int32_t r2 = weighted8(bound20(b), bound20(a), d, c, (uint8_t)(b >> 8), (uint8_t)(a >> 8), 0, (uint16_t)d);
    weighted_out = r1;
    return r1 - r2;
}

uint16_t t_mix(uint32_t x, uint16_t y)
{
    mixed_out = mix7((uint8_t)x, y, (uint8_t)(x >> 8), (uint16_t)(x >> 16), (uint8_t)(x >> 24), (uint16_t)(y * 3u), 7);
    return (uint16_t)(mixed_out ^ mix7(1, 2, 3, 4, 5, 6, (uint8_t)y));
}
