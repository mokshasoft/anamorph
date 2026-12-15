/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: 16-bit and 8-bit arithmetic with wraparound, truncation and sign extension */
#include <stdint.h>

uint8_t seq8 = 250;
uint16_t seq16 = 65530;
int16_t acc16;
int8_t acc8;

uint16_t t_wrap16(uint16_t a, uint16_t b)
{
    uint16_t s = (uint16_t)(a + b);
    uint16_t d = (uint16_t)(a - b);
    uint16_t m = (uint16_t)((uint32_t)a * b);
    seq16 = (uint16_t)(seq16 + 7u);
    return (uint16_t)(s ^ d ^ m ^ seq16);
}

uint8_t t_wrap8(uint8_t a, uint8_t b)
{
    uint8_t s = (uint8_t)(a + b);
    uint8_t m = (uint8_t)(a * b);
    uint8_t n = (uint8_t)~a;
    seq8 = (uint8_t)(seq8 + 3u);
    return (uint8_t)(s + m + n + seq8);
}

int32_t t_sext(uint8_t b, uint16_t h)
{
    int8_t sb = (int8_t)b;
    int16_t sh = (int16_t)h;
    int32_t from8 = sb;
    int32_t from16 = sh;
    uint32_t zx = b;
    return from8 * 3 + from16 + (int32_t)zx;
}

int16_t t_acc16(int16_t x)
{
    /* wrapping accumulate done in unsigned, then reinterpreted */
    acc16 = (int16_t)(uint16_t)((uint16_t)acc16 + (uint16_t)x);
    acc8 = (int8_t)(uint8_t)((uint8_t)acc8 + (uint8_t)x);
    return (int16_t)(acc16 + acc8);
}
