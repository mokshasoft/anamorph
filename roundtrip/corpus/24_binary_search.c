/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: binary search (exact match, lower bound, signed keys) over sorted const tables */
#include <stdint.h>

const uint16_t baud_table[12] = {
    300, 600, 1200, 2400, 4800, 9600, 14400, 19200, 38400, 57600, 62500, 65000
};
const int16_t temp_points[16] = {
    -400, -300, -200, -100, -50, 0, 50, 100, 150, 200, 250, 300, 400, 550, 700, 850
};
uint8_t probes;

int32_t t_find_baud(uint16_t baud)
{
    int32_t lo = 0, hi = 11;
    probes = 0;
    while (lo <= hi) {
        int32_t mid = lo + (hi - lo) / 2;
        probes++;
        if (baud_table[mid] == baud)
            return mid;
        if (baud_table[mid] < baud)
            lo = mid + 1;
        else
            hi = mid - 1;
    }
    return -1;
}

uint32_t t_lower_bound(int16_t t)
{
    uint32_t lo = 0, hi = 16;
    while (lo < hi) {
        uint32_t mid = (lo + hi) >> 1;
        if (temp_points[mid] < t)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

int32_t t_nearest(int16_t t)
{
    uint32_t i = t_lower_bound(t);
    int32_t d_hi, d_lo;
    if (i == 0)
        return 0;
    if (i >= 16)
        return 15;
    d_hi = temp_points[i] - t;
    d_lo = t - temp_points[i - 1];
    return d_lo <= d_hi ? (int32_t)i - 1 : (int32_t)i;
}
