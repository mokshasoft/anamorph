/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: multiplication by constants (shift/add/lea strength reduction) and unit scaling */
#include <stdint.h>

uint32_t scaled_power;

static int16_t q8_scale(int16_t x, uint8_t gain)
{
    int32_t v = (int32_t)x * gain;     /* fits: |x|*255 < 2^24 */
    return (int16_t)(v >> 8);          /* arithmetic shift of negative: impl-defined but gcc/clang agree */
}

uint32_t t_mul_consts(uint32_t x)
{
    uint32_t a = x * 3u;
    uint32_t b = x * 5u;
    uint32_t c = x * 9u;
    uint32_t d = x * 10u;
    uint32_t e = x * 100u;
    uint32_t f = x * 1000u;
    uint32_t g = x * 0xFFFFFFFFu;     /* -x */
    uint32_t h = x * 0x9E3779B9u;     /* golden-ratio hash */
    return a ^ (b + c) ^ (d - e) ^ f ^ g ^ h;
}

int32_t t_smul_consts(int16_t x)
{
    int32_t v = x;
    return v * 7 - v * 12 + v * 31 + v * -3 + v * 1023 + q8_scale(x, (uint8_t)(x >> 4));
}

uint32_t t_adc_to_mv(uint16_t raw)
{
    /* 12-bit ADC, 3300 mV ref, divider 11:1 -> mv = raw * 3300 * 11 / 4096 */
    uint32_t r = raw & 0x0FFFu;
    return (r * 36300u) >> 12;
}

uint32_t t_power(uint16_t mv, uint16_t ma)
{
    /* mW = mv * ma / 1000, done in two stages to stay in 32 bits */
    uint32_t p = ((uint32_t)mv * (ma >> 2)) / 250u;
    scaled_power = p * 4u + p / 2u;
    return p;
}
