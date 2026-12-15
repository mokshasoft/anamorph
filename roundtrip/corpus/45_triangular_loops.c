/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: triangular nested loops (j depends on i): pair sums, prefix sums, lower-triangular solve */
#include <stdint.h>

int16_t pts[12] = { 5, -3, 12, 40, -22, 7, 0, 19, -8, 33, 2, -15 };
int32_t prefix[12];
uint16_t close_pairs;

uint32_t t_pair_dist(uint8_t thresh)
{
    uint32_t i, j, best = 0xFFFFFFFFu, bi = 0, bj = 0;
    close_pairs = 0;
    for (i = 0; i < 12; i++) {
        for (j = i + 1; j < 12; j++) {
            int32_t d = pts[i] - pts[j];
            uint32_t ad = d < 0 ? (uint32_t)-d : (uint32_t)d;
            if (ad <= thresh)
                close_pairs++;
            if (ad < best) {
                best = ad;
                bi = i;
                bj = j;
            }
        }
    }
    return (best << 8) | (bi << 4) | bj;
}

int32_t t_prefix(uint8_t upto)
{
    uint32_t i, j, n = upto % 13u;
    for (i = 0; i < 12; i++)
        prefix[i] = 0;
    for (i = 0; i < n; i++)
        for (j = 0; j <= i; j++)
            prefix[i] += pts[j];
    return n ? prefix[n - 1] : 0;
}

int32_t t_lower_solve(int16_t b0, int16_t b1, int16_t b2, int16_t b3)
{
    /* L is unit lower triangular with small integer entries: x[i] = b[i] - sum L[i][j]*x[j] */
    static const int8_t L[4][4] = { {1, 0, 0, 0}, {2, 1, 0, 0}, {-1, 3, 1, 0}, {1, -2, 2, 1} };
    int32_t b[4], x[4];
    uint32_t i, j;
    b[0] = b0; b[1] = b1; b[2] = b2; b[3] = b3;
    for (i = 0; i < 4; i++) {
        int32_t s = b[i];
        for (j = 0; j < i; j++)
            s -= L[i][j] * x[j];     /* |x| stays below 2^22 */
        x[i] = s;
    }
    return x[3] + x[2] * 3 - x[1];
}

void t_set_pt(uint8_t i, int16_t v)
{
    pts[i % 12u] = v;
}
