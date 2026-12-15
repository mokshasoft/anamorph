/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: insertion sort on a global array (signed keys), plus median and inversion count */
#include <stdint.h>

#define N 20

int16_t vals[N] = {
    512, -3, 77, 1024, -512, 0, 13, 13, 32767, -32768,
    99, -99, 250, 4, 8000, -1, 600, 31, -7000, 2
};
uint32_t swaps;

static void insertion_sort(int16_t *a, uint32_t n)
{
    uint32_t i;
    for (i = 1; i < n; i++) {
        int16_t key = a[i];
        uint32_t j = i;
        while (j > 0 && a[j - 1] > key) {
            a[j] = a[j - 1];
            j--;
            swaps++;
        }
        a[j] = key;
    }
}

void t_set(uint8_t idx, int16_t v)
{
    vals[idx % N] = v;
}

int32_t t_sort_prefix(uint8_t n)
{
    uint32_t cnt = n % (N + 1u);
    uint32_t i;
    uint32_t chk = 0;
    insertion_sort(vals, cnt);
    for (i = 0; i < N; i++)
        chk = chk * 31u + (uint16_t)vals[i];   /* unsigned: wraps, no overflow */
    return (int32_t)(chk & 0x7FFFFFFFu);
}

int16_t t_median(int16_t extra)
{
    int16_t local[N + 1];
    uint32_t i;
    for (i = 0; i < N; i++)
        local[i] = vals[i];
    local[N] = extra;
    insertion_sort(local, N + 1);
    return local[N / 2];
}

uint32_t t_inversions(void)
{
    uint32_t i, j, inv = 0;
    for (i = 0; i < N; i++)
        for (j = i + 1; j < N; j++)
            if (vals[i] > vals[j])
                inv++;
    return inv;
}
