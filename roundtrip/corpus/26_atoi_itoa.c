/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: atoi / itoa into global buffers (decimal and hex text, sign handling, saturation) */
#include <stdint.h>

uint8_t numbuf[16];
uint8_t parse_in[12] = "-12345";
uint8_t parse_end;

static uint32_t utoa_rev(uint32_t v, uint8_t *out, uint32_t base)
{
    uint32_t n = 0;
    do {
        uint32_t d = v % base;
        out[n++] = (uint8_t)(d < 10 ? '0' + d : 'a' + d - 10);
        v /= base;
    } while (v != 0 && n < 12);
    return n;
}

uint32_t t_itoa(int32_t v, uint8_t hex)
{
    uint8_t tmp[12];
    uint32_t mag, n, i, pos = 0;
    int neg = v < 0 && !hex;
    mag = neg ? 0u - (uint32_t)v : (uint32_t)v;
    n = utoa_rev(mag, tmp, hex ? 16u : 10u);
    if (neg)
        numbuf[pos++] = '-';
    for (i = 0; i < n; i++)
        numbuf[pos++] = tmp[n - 1 - i];
    numbuf[pos] = 0;
    return pos;
}

int32_t t_atoi(uint32_t seed, uint8_t len)
{
    static const uint8_t chars[16] = {
        '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ', '-', '+', 'x', '9', 'a'
    };
    uint32_t i, n = len % 12u, x = seed;
    uint32_t pos = 0, acc = 0;
    int neg = 0;
    for (i = 0; i < 12; i++) {
        x = x * 69069u + 1u;
        parse_in[i] = i < n ? chars[x >> 28] : 0;
    }
    while (pos < 12 && parse_in[pos] == ' ')
        pos++;
    if (pos < 12 && (parse_in[pos] == '-' || parse_in[pos] == '+')) {
        neg = parse_in[pos] == '-';
        pos++;
    }
    while (pos < 12 && parse_in[pos] >= '0' && parse_in[pos] <= '9') {
        uint32_t d = parse_in[pos] - '0';
        if (acc > (0x7FFFFFFFu - d) / 10u) {
            acc = 0x7FFFFFFFu;    /* saturate */
            pos++;
            continue;
        }
        acc = acc * 10u + d;
        pos++;
    }
    parse_end = (uint8_t)pos;
    return neg ? -(int32_t)acc : (int32_t)acc;
}

uint32_t t_roundtrip(int32_t v)
{
    uint32_t n = t_itoa(v, 0), i;
    uint32_t acc = 0;
    int neg = numbuf[0] == '-';
    for (i = neg ? 1u : 0u; i < n; i++)
        acc = acc * 10u + (uint32_t)(numbuf[i] - '0');
    if (neg)
        acc = 0u - acc;
    return acc ^ (uint32_t)v;
}
