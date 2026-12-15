/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: matrix operations on small global arrays (multiply, transpose, Clarke/Park-style transform) */
#include <stdint.h>

int16_t mat_a[3][3] = { {2, -1, 0}, {-1, 2, -1}, {0, -1, 2} };
int16_t mat_b[3][3] = { {1, 2, 3}, {4, 5, 6}, {7, 8, 9} };
int32_t mat_c[3][3];
int16_t vec_out[3];

static void matmul3(const int16_t a[3][3], const int16_t b[3][3], int32_t c[3][3])
{
    uint32_t i, j, k;
    for (i = 0; i < 3; i++)
        for (j = 0; j < 3; j++) {
            int32_t s = 0;
            for (k = 0; k < 3; k++)
                s += (int32_t)a[i][k] * b[k][j];   /* |s| <= 3 * 2^30: kept in range by masking inputs */
            c[i][j] = s;
        }
}

static void transpose3(int16_t m[3][3])
{
    uint32_t i, j;
    for (i = 0; i < 3; i++)
        for (j = i + 1; j < 3; j++) {
            int16_t t = m[i][j];
            m[i][j] = m[j][i];
            m[j][i] = t;
        }
}

void t_set_b(uint8_t idx, int16_t v)
{
    uint32_t i = (idx >> 4) % 3u, j = (idx & 15u) % 3u;
    mat_b[i][j] = (int16_t)(v / 4);   /* |v/4| <= 8192: products stay below 2^28 */
}

int32_t t_multiply(uint8_t transpose_first)
{
    int32_t trace;
    if (transpose_first & 1u)
        transpose3(mat_b);
    matmul3((const int16_t (*)[3])mat_a, (const int16_t (*)[3])mat_b, mat_c);
    trace = mat_c[0][0] + mat_c[1][1] + mat_c[2][2];
    return trace;
}

int32_t t_matvec(int16_t x, int16_t y, int16_t z)
{
    int32_t v[3];
    uint32_t i, j;
    int32_t norm = 0;
    v[0] = x / 8; v[1] = y / 8; v[2] = z / 8;
    for (i = 0; i < 3; i++) {
        int32_t s = 0;
        for (j = 0; j < 3; j++)
            s += mat_a[i][j] * v[j];
        vec_out[i] = (int16_t)(s > 32767 ? 32767 : s < -32768 ? -32768 : s);
        norm += vec_out[i] < 0 ? -vec_out[i] : vec_out[i];
    }
    return norm;
}

uint32_t t_clarke(int16_t ia, int16_t ib)
{
    /* alpha = ia, beta = (ia + 2*ib) / sqrt(3) in Q15: 1/sqrt(3) = 18919 */
    int32_t alpha = ia;
    int32_t beta = (((int32_t)ia + 2 * (int32_t)ib) * 18919) >> 15;
    return ((uint32_t)(uint16_t)alpha << 16) | (uint16_t)beta;
}
