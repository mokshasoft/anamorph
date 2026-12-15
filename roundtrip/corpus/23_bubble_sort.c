/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: bubble sort with early-exit swapped flag on a global array, descending option */
#include <stdint.h>

uint8_t cell_mv_lsb[16] = {
    200, 17, 43, 255, 0, 128, 128, 64, 1, 99, 250, 33, 77, 12, 180, 5
};
uint8_t passes;
uint16_t compares;

static void bubble(uint8_t *a, uint32_t n, int descending)
{
    uint32_t i, j;
    int swapped;
    passes = 0;
    for (i = 0; i + 1 < n; i++) {
        swapped = 0;
        for (j = 0; j + 1 < n - i; j++) {
            int out_of_order;
            compares++;
            out_of_order = descending ? (a[j] < a[j + 1]) : (a[j] > a[j + 1]);
            if (out_of_order) {
                uint8_t t = a[j];
                a[j] = a[j + 1];
                a[j + 1] = t;
                swapped = 1;
            }
        }
        passes++;
        if (!swapped)
            break;
    }
}

uint32_t t_sort(uint8_t n, uint8_t desc)
{
    uint32_t cnt = n & 15u;
    uint32_t i, h = 0;
    if (cnt == 0)
        cnt = 16;
    bubble(cell_mv_lsb, cnt, desc & 1u);
    for (i = 0; i < 16; i++)
        h = (h << 5) - h + cell_mv_lsb[i];
    return h;
}

void t_load(uint32_t seed)
{
    uint32_t i;
    for (i = 0; i < 16; i++) {
        seed = seed * 1664525u + 1013904223u;
        cell_mv_lsb[i] = (uint8_t)(seed >> 24);
    }
}

uint8_t t_spread_after_sort(uint32_t seed)
{
    t_load(seed);
    bubble(cell_mv_lsb, 16, 0);
    return (uint8_t)(cell_mv_lsb[15] - cell_mv_lsb[0]);
}
