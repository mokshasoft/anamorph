/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: checksums over arrays (8-bit sum, two's complement, XOR/LRC, Fletcher-16, Adler-32) */
#include <stdint.h>

uint8_t packet[40] = {
    0x7E, 0x10, 0x22, 0x03, 0x99, 0xF0, 0x0F, 0x55, 0xAA, 0x01,
    0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0xFF, 0xFE, 0x00,
    0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30,
    0xDE, 0xAD, 0xBE, 0xEF, 0xCA, 0xFE, 0xBA, 0xBE, 0x12, 0x34
};
uint16_t last_fletcher;

static uint8_t sum8(const uint8_t *p, uint32_t n)
{
    uint8_t s = 0;
    while (n--)
        s = (uint8_t)(s + *p++);
    return s;
}

static uint8_t lrc(const uint8_t *p, uint32_t n)
{
    uint8_t x = 0;
    uint32_t i;
    for (i = 0; i < n; i++)
        x ^= p[i];
    return x;
}

static uint16_t fletcher16(const uint8_t *p, uint32_t n)
{
    uint16_t a = 0, b = 0;
    uint32_t i;
    for (i = 0; i < n; i++) {
        a = (uint16_t)((a + p[i]) % 255u);
        b = (uint16_t)((b + a) % 255u);
    }
    return (uint16_t)((b << 8) | a);
}

static uint32_t adler32(const uint8_t *p, uint32_t n)
{
    uint32_t a = 1, b = 0;
    while (n) {
        a = (a + *p++) % 65521u;
        b = (b + a) % 65521u;
        n--;
    }
    return (b << 16) | a;
}

uint32_t t_sums(uint8_t len)
{
    uint32_t n = len % 41u;
    uint8_t s = sum8(packet, n);
    uint8_t twos = (uint8_t)(0u - s);
    return ((uint32_t)s << 24) | ((uint32_t)twos << 16) | ((uint32_t)lrc(packet, n) << 8) | (uint8_t)(s + twos);
}

uint16_t t_fletcher(uint8_t off, uint8_t len)
{
    uint32_t o = off % 40u;
    uint32_t n = len % 41u;
    if (o + n > 40)
        n = 40 - o;
    last_fletcher = fletcher16(packet + o, n);
    return last_fletcher;
}

uint32_t t_adler(uint8_t idx, uint8_t val)
{
    packet[idx % 40u] = val;
    return adler32(packet, 40);
}

uint8_t t_verify_sum(uint8_t len)
{
    uint32_t n = (len % 39u) + 1u;   /* payload n bytes, checksum at packet[n] */
    packet[n] = (uint8_t)(0u - sum8(packet, n));
    return sum8(packet, n + 1u) == 0 ? 1 : 0;
}
