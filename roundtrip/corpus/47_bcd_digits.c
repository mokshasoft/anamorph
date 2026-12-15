/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: counting digits and BCD conversion (binary <-> packed BCD, RTC-style registers) */
#include <stdint.h>

uint8_t rtc_regs[3];   /* BCD seconds, minutes, hours */
uint8_t digits_out[10];

static uint32_t count_digits(uint32_t v)
{
    uint32_t n = 1;
    while (v >= 10) {
        v /= 10;
        n++;
    }
    return n;
}

static uint8_t to_bcd8(uint8_t v)
{
    return (uint8_t)(((v / 10u) % 10u) << 4 | (v % 10u));
}

static uint8_t from_bcd8(uint8_t b)
{
    uint8_t hi = (uint8_t)(b >> 4), lo = (uint8_t)(b & 0xFu);
    if (hi > 9 || lo > 9)
        return 0xFF;
    return (uint8_t)(hi * 10u + lo);
}

uint32_t t_to_bcd(uint32_t v)
{
    uint32_t out = 0, shift = 0;
    uint32_t n = count_digits(v), i;
    v %= 100000000u;           /* 8 BCD digits fit in 32 bits */
    for (i = 0; i < 10; i++)
        digits_out[i] = 0;
    i = 0;
    do {
        digits_out[i++] = (uint8_t)(v % 10u);
        out |= (v % 10u) << shift;
        shift += 4;
        v /= 10u;
    } while (v != 0 && shift < 32);
    return out ^ (n << 28);
}

int32_t t_from_bcd(uint32_t b)
{
    uint32_t v = 0, i;
    for (i = 0; i < 8; i++) {
        uint32_t d = (b >> (28u - 4u * i)) & 0xFu;
        if (d > 9)
            return -(int32_t)i - 1;
        v = v * 10u + d;
    }
    return (int32_t)v;
}

uint8_t t_rtc_tick(uint8_t secs)
{
    uint8_t s = from_bcd8(rtc_regs[0]), m = from_bcd8(rtc_regs[1]), h = from_bcd8(rtc_regs[2]);
    uint32_t total;
    if (s > 59 || m > 59 || h > 23)
        s = m = h = 0;
    total = (uint32_t)h * 3600u + m * 60u + s + secs;
    total %= 86400u;
    rtc_regs[2] = to_bcd8((uint8_t)(total / 3600u));
    rtc_regs[1] = to_bcd8((uint8_t)((total / 60u) % 60u));
    rtc_regs[0] = to_bcd8((uint8_t)(total % 60u));
    return rtc_regs[1];
}

uint8_t t_bcd_add(uint8_t a, uint8_t b)
{
    uint8_t x = from_bcd8(a), y = from_bcd8(b);
    if (x == 0xFF || y == 0xFF)
        return 0xEE;
    return to_bcd8((uint8_t)((x + y) % 100u));
}
