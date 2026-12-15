/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: local arrays whose address is passed to helpers (escaping stack frame) */
#include <stdint.h>

int32_t result_sum;
uint16_t result_max;
uint8_t out_hist[8];

static void fill(uint16_t *buf, uint32_t n, uint32_t seed)
{
    uint32_t i;
    for (i = 0; i < n; i++) {
        seed = seed * 214013u + 2531011u;
        buf[i] = (uint16_t)(seed >> 16);
    }
}

static uint16_t max_of(const uint16_t *buf, uint32_t n, uint32_t *where)
{
    uint16_t m = 0;
    uint32_t i;
    *where = 0;
    for (i = 0; i < n; i++) {
        if (buf[i] > m) {
            m = buf[i];
            *where = i;
        }
    }
    return m;
}

static void histogram(const uint16_t *buf, uint32_t n, uint8_t *hist)
{
    uint32_t i;
    for (i = 0; i < 8; i++)
        hist[i] = 0;
    for (i = 0; i < n; i++)
        hist[buf[i] >> 13]++;
}

static void add_into(int32_t *acc, const uint16_t *a, const uint16_t *b, uint32_t n)
{
    uint32_t i;
    for (i = 0; i < n; i++)
        acc[i] += (int32_t)a[i] - (int32_t)b[i];
}

uint32_t t_stats(uint32_t seed, uint8_t n)
{
    uint16_t buf[32];
    uint8_t hist[8];
    uint32_t cnt = (n & 31u) + 1u, where, i;
    fill(buf, cnt, seed);
    result_max = max_of(buf, cnt, &where);
    histogram(buf, cnt, hist);
    for (i = 0; i < 8; i++)
        out_hist[i] = hist[i];
    return where;
}

int32_t t_diff(uint32_t s1, uint32_t s2)
{
    uint16_t a[16], b[16];
    int32_t acc[16];
    uint32_t i;
    int32_t total = 0;
    for (i = 0; i < 16; i++)
        acc[i] = (int32_t)i;
    fill(a, 16, s1);
    fill(b, 16, s2);
    add_into(acc, a, b, 16);
    add_into(acc + 8, b, a, 8);
    for (i = 0; i < 16; i++)
        total += acc[i];
    result_sum = total;
    return total;
}
