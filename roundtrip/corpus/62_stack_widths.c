/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: functions that take one stack slot at different widths, called
 * from one function: its frame in variables, its frame's address given
 * away, and through a pointer with locals live across the call */
#include <stdint.h>

#define NOINLINE __attribute__((noinline))

uint32_t seen;

NOINLINE uint32_t word(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f, uint32_t g)
{
    seen = a;
    return a ^ b ^ c ^ d ^ (e * 3u) ^ (f * 7u) ^ g;
}

NOINLINE uint32_t halves(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint16_t e, uint16_t f, uint16_t g)
{
    seen = b;
    return a + b + c + d + e * 5u + f + g * 9u;
}

NOINLINE uint32_t byte(uint32_t a, uint32_t b, uint32_t c, uint32_t d, int8_t e, uint8_t f, int8_t g)
{
    seen = c;
    return a - b - c - d - (uint32_t)e - f - (uint32_t)g;
}

NOINLINE void fill(uint32_t *p, uint32_t v)
{
    uint16_t i;
    for (i = 0; i < 4; i++)
        p[i] = v * i;
}

uint32_t t_plain(uint32_t a, uint32_t b)
{
    return word(a, b, 1, 2, a * b, a, b) + halves(b, a, 3, 4, (uint16_t)(a >> 3), (uint16_t)b, 9)
         + byte(a, a, b, b, (int8_t)(a + b), (uint8_t)a, 5);
}

/* (its own argument in the slot too) */
NOINLINE uint32_t own(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint16_t e)
{
    return word(a, b, c, d, a * b + e, c, d) + halves(b, a, c, d, e, (uint16_t)b, (uint16_t)c);
}

uint32_t t_own(uint32_t a, uint32_t b, uint32_t c, uint16_t d)
{
    return own(a, b, c, a ^ c, d);
}

uint32_t t_escaped(uint32_t a, uint32_t b)
{
    uint32_t q[4];
    fill(q, a);
    return word(a, b, q[b & 3], 2, q[a & 3], b, a) + halves(b, q[1], 3, 4, (uint16_t)q[2], (uint16_t)b, 1)
         + byte(a, a, b, b, (int8_t)q[3], 2, (int8_t)a);
}

/* (through a pointer one argument on the stack, at two widths) */
NOINLINE uint32_t one_word(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e)
{
    seen = d;
    return (a ^ b) + (c ^ d) + e * 3u;
}

NOINLINE uint32_t one_half(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint16_t e)
{
    seen = a;
    return (a + b) ^ (c + d) ^ (e * 5u);
}

uint32_t (*const words[2])(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t) = { one_word, one_word };
uint32_t (*const narrow[2])(uint32_t, uint32_t, uint32_t, uint32_t, uint16_t) = { one_half, one_half };

uint32_t t_pointer(uint32_t a, uint32_t b)
{
    uint32_t q[4], r;
    fill(q, b);
    r = words[a & 1](a, b, q[1], q[2], q[3]);
    r += narrow[b & 1](b, a, 3, 4, (uint16_t)(a >> 3));
    return r + q[b & 3] + q[a & 3] * 3u;
}

/* (and with more: words, halves, a gap before 64 bits, and a slot that
 * nobody reads) */
NOINLINE uint32_t many(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f, uint32_t g, uint32_t h, uint32_t i)
{
    seen = c;
    return a ^ (b + c) ^ (d + e * 3u) ^ (f * 5u) ^ (g * 7u) ^ (h * 11u) ^ (i * 13u);
}

NOINLINE uint32_t mixed(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f, uint16_t g, uint64_t h, uint16_t i)
{
    seen = a;
    return (a + b) ^ (c + d) ^ (e * 3u) ^ (f * 5u) ^ (g * 7u) ^ (uint32_t)(h >> 7) ^ (uint32_t)(h >> 40) ^ (i * 9u);
}

NOINLINE uint32_t unread(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f, uint32_t g, uint32_t h, uint32_t i)
{
    seen = d;
    return (a - b) ^ (c - d) ^ (e * 3u) ^ (i * 5u);
}

/* (a slot of which only the upper half is read) */
struct halfwords { uint16_t lo, hi; };

NOINLINE uint32_t upper(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f, struct halfwords g, uint32_t h)
{
    seen = b;
    return (a ^ b) + (c ^ d) + (e ^ f) + g.hi * 3u + h * 5u;
}

uint32_t (*const halved[2])(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, struct halfwords, uint32_t) = { upper, upper };
uint32_t (*const more[2])(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t) = { many, unread };
uint32_t (*const mix[2])(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint16_t, uint64_t, uint16_t) = { mixed, mixed };

uint32_t t_more(uint32_t a, uint32_t b)
{
    return more[a & 1](a, b, a + b, a ^ b, a * 3u, b * 5u, a - b, a * b, b + 9u);
}

uint32_t t_mixed(uint32_t a, uint32_t b)
{
    return mix[a & 1](a, b, a + b, a ^ b, a * 3u, b * 5u, (uint16_t)a, ((uint64_t)a << 32) | b, (uint16_t)b) + a;
}

uint32_t t_halved(uint32_t a, uint32_t b)
{
    struct halfwords g = { (uint16_t)a, (uint16_t)(b >> 3) };
    return halved[b & 1](a, b, a + b, a ^ b, a * 3u, b * 5u, g, a - b) + upper(b, a, 1, 2, 3, 4, g, 5);
}

/* (a result that only a function called through a pointer is given) */
NOINLINE uint32_t scaled(uint32_t a)
{
    seen = a;
    return a * 10u;
}

NOINLINE uint32_t second(uint32_t a, uint32_t b)
{
    return (a ^ 0x5au) + b * 3u;
}

uint32_t (*const pairs[2])(uint32_t, uint32_t) = { second, second };

uint32_t t_handed(uint32_t a, uint32_t b)
{
    return pairs[a & 1](b, scaled(a)) + 1;
}

/* (as its first argument, where the result already is; and of a function
 * whose argument only its result says it reads) */
NOINLINE uint32_t pure(uint32_t a)
{
    return (a ^ 0x1234u) * 9u;
}

uint32_t t_straight(uint32_t a, uint32_t b)
{
    return pairs[b & 1](pure(a), b) + 1;
}

NOINLINE uint32_t last(uint32_t a)
{
    return pure(a + 3u);
}

NOINLINE uint64_t wide(uint32_t a, uint32_t b)
{
    return ((uint64_t)a * b) ^ 0x123456789abcdefull;
}

NOINLINE uint32_t folded(uint64_t a, uint32_t b)
{
    return (uint32_t)(a >> 32) * 7u + (uint32_t)a + b;
}

uint32_t (*const folds[2])(uint64_t, uint32_t) = { folded, folded };

uint32_t t_through(uint32_t a, uint32_t b)
{
    return pairs[b & 1](last(a), b) ^ folds[a & 1](wide(a, b), b);
}
