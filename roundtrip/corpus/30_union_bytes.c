/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: unions and byte access to 32-bit locals (endianness swap, type punning without UB) */
#include <stdint.h>

typedef union {
    uint32_t u32;
    int32_t i32;
    uint16_t u16[2];
    uint8_t b[4];
} word_t;

/* (with a 16-bit char, b is larger than u32: the rest of it is set first) */
#define CLEAR(w) ((w).b[0] = (w).b[1] = (w).b[2] = (w).b[3] = 0)

uint8_t wire[8];
uint32_t decoded;

static uint32_t bswap_bytes(uint32_t v)
{
    word_t in, out;
    CLEAR(in);
    in.u32 = v;
    out.b[0] = in.b[3];
    out.b[1] = in.b[2];
    out.b[2] = in.b[1];
    out.b[3] = in.b[0];
    return out.u32;
}

static void put_be32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

static uint32_t get_le32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

uint32_t t_bswap(uint32_t v)
{
    uint32_t a = bswap_bytes(v);
    uint32_t b = ((v & 0xFFu) << 24) | ((v & 0xFF00u) << 8) | ((v >> 8) & 0xFF00u) | (v >> 24);
    return a ^ b ^ (a >> 1);
}

uint32_t t_byte_sum(int32_t v)
{
    word_t w;
    uint32_t i, s = 0;
    CLEAR(w);
    w.i32 = v;
    for (i = 0; i < 4; i++)
        s = s * 7u + w.b[i];
    return s + w.u16[0] + w.u16[1] - (w.u32 & 0xFFu);
}

uint32_t t_wire(uint32_t v, uint32_t w2)
{
    put_be32(wire, v);
    put_be32(wire + 4, w2);
    decoded = get_le32(wire + 2);
    return decoded;
}

int16_t t_hi_half(uint32_t v, uint8_t which)
{
    word_t w;
    w.u32 = v;
    w.b[which & 3u] = 0x80;
    return (int16_t)w.u16[(which >> 2) & 1u];
}
