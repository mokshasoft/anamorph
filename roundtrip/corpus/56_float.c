/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: floating-point arithmetic, comparisons and conversions */
/* Needs: hardware floats */
#include <stdint.h>

static uint32_t bits(float x)
{
    union { float f; uint32_t u; } v;
    v.f = x;
    return v.u;
}

/* a number of ordinary size from any argument */
static float number(int32_t a)
{
    return (float)(a >> 8) * 0.03125f;
}

uint32_t t_add(int32_t a, int32_t b)
{
    return bits(number(a) + number(b));
}

uint32_t t_sub_mul(int32_t a, int32_t b, int32_t c)
{
    return bits((number(a) - number(b)) * number(c));
}

uint32_t t_constants(int32_t a)
{
    float x = number(a);
    return bits(1.5f - x * 0.1f + 3.14159f);
}

uint32_t t_negative(int32_t a, int32_t b)
{
    return bits(-number(a) * number(b) - number(b));
}

int16_t t_compare(int32_t a, int32_t b)
{
    float x = number(a), y = number(b);
    int16_t r = 0;
    if (x < y) r |= 1;
    if (x <= y) r |= 2;
    if (x == y) r |= 4;
    if (x > 2.0f) r |= 8;
    if (y >= -0.5f) r |= 16;
    if (x != 0.0f) r |= 32;
    return r;
}

uint32_t t_larger(int32_t a, int32_t b)
{
    float x = number(a), y = number(b);
    return bits(x > y ? x : y);
}

uint32_t t_limited(int32_t a)
{
    float x = number(a);
    if (x > 100.0f) x = 100.0f;
    if (x < -20.0f) x = -20.0f;
    return bits(x);
}

uint32_t t_size(int32_t a)
{
    float x = number(a);
    return bits(x < 0 ? -x : x);
}

int16_t t_to_int16(int32_t a)
{
    return (int16_t)((float)(a >> 16) * 0.75f);
}

uint16_t t_to_uint16(uint32_t a)
{
    return (uint16_t)((float)(a >> 16) * 0.5f);
}

int32_t t_to_int32(int32_t a, int32_t b)
{
    return (int32_t)(number(a) + (float)(b >> 8));
}

uint32_t t_to_uint32(uint32_t a)
{
    return (uint32_t)((float)a * 0.25f);
}

uint32_t t_from_int(int16_t a, uint16_t b, uint32_t c)
{
    return bits((float)a + (float)b * 2.0f - (float)c);
}

uint32_t t_pick(int32_t a, int32_t b, int16_t n)
{
    float x = number(a);
    return bits(n > 3 ? x : number(b) + x);
}
