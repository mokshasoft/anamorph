/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: doubles, and how floats, doubles and integers are passed together */
/* Needs: hardware floats, hardware doubles */
#include <stdint.h>

struct point { float x, y; };
struct sample { int32_t when; double value; float weight; };

struct sample samples[4] = { { 1, 0.5, 1.0f }, { 2, -2.25, 0.5f }, { 4, 8.0, 0.25f }, { 8, 1.75, 2.0f } };
double total;

static uint32_t mixed(double d)
{
    union { double d; uint32_t u[2]; } v;
    v.d = d;
    return v.u[0] ^ v.u[1];
}

static double number(int32_t a)
{
    return (double)a * 0.001;
}

__attribute__((noinline)) double blend(int32_t n, float a, double b, int32_t m, float c)
{
    return n * (double)a + b * m - c;
}

__attribute__((noinline)) double many(double a, float b, double c, float d, double e, float f, double g, float h, double i, float j)
{
    return a - b + c - d + e - f + g - h + i * 2.0 - j * 4.0f;
}

__attribute__((noinline)) struct point turned(struct point p, float by)
{
    struct point r;
    r.x = p.y * by;
    r.y = -p.x;
    return r;
}

__attribute__((noinline)) float halved(float x) { return x * 0.5f; }
__attribute__((noinline)) float raised(float x) { return x + 1.0f; }
float (*const steps[2])(float) = { halved, raised };

uint32_t t_arithmetic(int32_t a, int32_t b)
{
    double x = number(a), y = number(b);
    return mixed((x + y) * (x - y) / (y * y + 1.0));
}

uint32_t t_compare(int32_t a, int32_t b)
{
    double x = number(a), y = number(b);
    uint32_t r = 0;
    if (x < y) r |= 1;
    if (x >= y) r |= 2;
    if (x != y) r |= 4;
    if (x == 0.0) r |= 8;
    if (!(y > 1e6)) r |= 16;
    return r;
}

uint32_t t_size(int32_t a)
{
    double x = number(a);
    return mixed(x < 0 ? -x : x) ^ mixed(__builtin_fabs(x)) ^ mixed(-x);
}

uint32_t t_bounds(int32_t a, int32_t b)
{
    double x = number(a), y = number(b);
    double low = x < y ? x : y, high = x < y ? y : x;
    return mixed(high - low);
}

uint32_t t_conversions(int32_t a, uint32_t b)
{
    int64_t wide = (int64_t)a * 1000;
    uint64_t large = (uint64_t)b << 31;
    double x = (double)wide + (double)large + (double)b;
    float f = (float)x;
    return mixed((double)f) + (uint32_t)(int64_t)(x * 0.25) + (uint32_t)(int32_t)(number(a)) + (uint32_t)((double)b * 0.5);
}

uint32_t t_blend(int32_t a, int32_t b)
{
    return mixed(blend(a >> 4, (float)(b >> 8), number(b), a & 255, 2.5f));
}

uint32_t t_many(int32_t a, int32_t b)
{
    double x = number(a >> 4);
    float y = (float)(b >> 12);
    return mixed(many(x, y, x + 1, y + 1, x + 2, y + 2, x + 3, y + 3, x + 4, y + 4));
}

uint32_t t_points(int32_t a, int32_t b)
{
    struct point p = { (float)(a >> 8), (float)(b >> 8) }, q = turned(p, 0.5f);
    return mixed((double)q.x - q.y);
}

uint32_t t_pointer(int32_t a, uint16_t n)
{
    return mixed(steps[n & 1]((float)(a >> 8)));
}

uint32_t t_samples(int32_t a, uint16_t n)
{
    double s = 0;
    int i;
    samples[n & 3].value = number(a);
    samples[n & 3].weight = (float)(n & 15);
    for (i = 0; i < 4; i++)
        s += samples[i].value * samples[i].weight + samples[i].when;
    total += s;
    return mixed(s) ^ mixed(total);
}

uint32_t t_root(uint32_t a)
{
    return mixed(__builtin_sqrt((double)a)) ^ mixed((double)__builtin_sqrtf((float)(a >> 4)));
}
