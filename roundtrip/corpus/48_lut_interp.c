/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: table-driven linear interpolation (NTC thermistor ADC->temp, SoC from OCV curve) */
#include <stdint.h>

/* ADC counts (descending) vs. temperature in 0.1 degC */
const uint16_t ntc_adc[12] = { 3900, 3750, 3500, 3150, 2700, 2200, 1720, 1300, 950, 680, 480, 330 };
const int16_t ntc_temp[12] = { -300, -200, -100, 0, 100, 200, 300, 400, 500, 600, 700, 800 };

/* LiFePO4 OCV curve per cell (mV, ascending) vs. SoC in 0.1 % */
const uint16_t ocv_mv[9] = { 2500, 3000, 3200, 3250, 3280, 3300, 3330, 3350, 3600 };
const uint16_t ocv_soc[9] = { 0, 50, 150, 300, 500, 700, 900, 970, 1000 };

int16_t last_temp;
uint16_t last_soc;

static int32_t lerp(int32_t x, int32_t x0, int32_t x1, int32_t y0, int32_t y1)
{
    if (x1 == x0)
        return y0;
    return y0 + (y1 - y0) * (x - x0) / (x1 - x0);
}

int16_t t_ntc_temp(uint16_t adc)
{
    uint32_t i;
    uint16_t a = adc & 0x0FFFu;
    if (a >= ntc_adc[0]) {
        last_temp = ntc_temp[0];
        return last_temp;
    }
    for (i = 1; i < 12; i++) {
        if (a >= ntc_adc[i]) {
            last_temp = (int16_t)lerp(a, ntc_adc[i - 1], ntc_adc[i], ntc_temp[i - 1], ntc_temp[i]);
            return last_temp;
        }
    }
    last_temp = ntc_temp[11];
    return last_temp;
}

uint16_t t_soc(uint16_t pack_mv, uint8_t cells)
{
    uint32_t n = (cells & 15u) + 1u;
    uint32_t cell = pack_mv / n;
    uint32_t lo = 0, hi = 8;
    if (cell <= ocv_mv[0]) { last_soc = 0; return 0; }
    if (cell >= ocv_mv[8]) { last_soc = 1000; return 1000; }
    while (hi - lo > 1) {
        uint32_t mid = (lo + hi) / 2u;
        if (ocv_mv[mid] <= cell)
            lo = mid;
        else
            hi = mid;
    }
    last_soc = (uint16_t)lerp((int32_t)cell, ocv_mv[lo], ocv_mv[hi], ocv_soc[lo], ocv_soc[hi]);
    return last_soc;
}

int16_t t_derate(int16_t temp_dc)
{
    /* charge current derating in percent, piecewise from a 2D table */
    static const int16_t pts[5][2] = { {-200, 0}, {0, 20}, {100, 100}, {450, 100}, {550, 0} };
    uint32_t i;
    if (temp_dc <= pts[0][0])
        return pts[0][1];
    for (i = 1; i < 5; i++)
        if (temp_dc <= pts[i][0])
            return (int16_t)lerp(temp_dc, pts[i - 1][0], pts[i][0], pts[i - 1][1], pts[i][1]);
    return pts[4][1];
}
