/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: nested loops with break out of the inner loop, and search over a 2D grid */
#include <stdint.h>

uint8_t cell_v[8][6] = {
    {30, 31, 32, 33, 34, 35}, {36, 37, 38, 39, 40, 41},
    {33, 33, 33, 33, 33, 33}, {29, 30, 31, 45, 30, 29},
    {40, 40, 41, 41, 42, 42}, {32, 34, 36, 38, 40, 42},
    {35, 35, 20, 35, 35, 35}, {41, 39, 37, 35, 33, 31}
};
uint8_t found_row = 0xFF;
uint8_t found_col = 0xFF;
uint16_t row_sums[8];

uint32_t t_find_cell(uint8_t value)
{
    uint32_t r, c, scanned = 0;
    found_row = 0xFF;
    found_col = 0xFF;
    for (r = 0; r < 8; r++) {
        for (c = 0; c < 6; c++) {
            scanned++;
            if (cell_v[r][c] == value)
                break;
        }
        if (c < 6) {
            found_row = (uint8_t)r;
            found_col = (uint8_t)c;
            break;
        }
    }
    return scanned;
}

uint16_t t_rows_until(uint8_t limit)
{
    uint32_t r, c;
    uint16_t good_rows = 0;
    for (r = 0; r < 8; r++) {
        uint16_t s = 0;
        for (c = 0; c < 6; c++) {
            if (cell_v[r][c] > limit)
                break;
            s = (uint16_t)(s + cell_v[r][c]);
        }
        row_sums[r] = s;
        if (c == 6)
            good_rows++;
    }
    return good_rows;
}

void t_bump_cells(uint8_t lo, uint8_t delta)
{
    uint32_t r, c;
    for (r = 0; r < 8; r++) {
        c = 0;
        while (c < 6) {
            if (cell_v[r][c] < lo) {
                cell_v[r][c] = (uint8_t)(cell_v[r][c] + delta);
                break;
            }
            c++;
        }
    }
}
