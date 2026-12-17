/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: floats in memory, loops and calls: a controller, a filter, sums over arrays */
/* Needs: hardware floats */
#include <stdint.h>

struct controller { float gain, rate, sum, limit; int16_t steps; float out; };

struct controller ctl = { 2.5f, 0.125f, 0.0f, 40.0f, 0, 0.0f };
float history[8];
int16_t place;
float level;

static const float taps[8] = { 0.05f, 0.1f, 0.15f, 0.2f, 0.2f, 0.15f, 0.1f, 0.05f };

static uint32_t bits(float x)
{
    union { float f; uint32_t u; } v;
    v.f = x;
    return v.u;
}

__attribute__((noinline)) float limited(float x, float low, float high)
{
    return x < low ? low : x > high ? high : x;
}

__attribute__((noinline)) float control(struct controller *c, float error)
{
    c->sum = limited(c->sum + c->rate * error, -c->limit, c->limit);
    c->steps++;
    c->out = c->gain * error + c->sum;
    return c->out;
}

__attribute__((noinline)) float dot(const float *a, const float *b, int16_t n)
{
    float s = 0;
    int16_t i;
    for (i = 0; i < n; i++)
        s += a[i] * b[i];
    return s;
}

__attribute__((noinline)) float halved(float x, float y) { return (x + y) * 0.5f; }
__attribute__((noinline)) float larger(float x, float y) { return x > y ? x : y; }
float (*const joined[2])(float, float) = { halved, larger };

uint32_t t_control(int16_t wanted, int16_t is)
{
    return bits(control(&ctl, (float)wanted * 0.01f - (float)is * 0.01f));
}

uint32_t t_filter(int16_t x)
{
    history[place & 7] = (float)x;
    place = (place + 1) & 7;
    return bits(dot(history, taps, 8));
}

void t_smooth(int16_t x)
{
    level += 0.1f * ((float)x - level);
}

int16_t t_level(void)
{
    return (int16_t)limited(level, -1000.0f, 1000.0f);
}

uint32_t t_mean(int16_t n)
{
    float s = 0;
    int16_t i;
    n &= 7;
    for (i = 0; i <= n; i++)
        s += history[i];
    return bits(s * (1.0f / 8.0f));
}

int16_t t_crossings(int16_t limit)
{
    float l = (float)limit;
    int16_t i, n = 0;
    for (i = 1; i < 8; i++)
        if (history[i - 1] < l && history[i] >= l)
            n++;
    return n;
}

void t_scale(int16_t k)
{
    int16_t i;
    for (i = 0; i < 8; i++)
        history[i] = history[i] * (float)(k & 3) + 1.0f;
}

uint32_t t_through_pointer(int16_t x, int16_t y, uint16_t n)
{
    return bits(joined[n & 1]((float)x, (float)y) + 1.0f);
}
