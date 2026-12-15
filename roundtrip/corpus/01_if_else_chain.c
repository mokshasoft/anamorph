/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: if / else-if chains (battery voltage -> charge stage, range bucketing) */
#include <stdint.h>

uint8_t charge_stage;
uint16_t last_comp_mv;
uint32_t stage_hits[8];

static int32_t temp_compensate(uint16_t mv, int8_t temp_c)
{
    /* -3 mV per degree away from 25 C */
    int32_t delta = ((int32_t)temp_c - 25) * -3;
    int32_t v = (int32_t)mv + delta;
    if (v < 0)
        v = 0;
    else if (v > 65535)
        v = 65535;
    return v;
}

uint8_t t_classify(uint16_t mv, int8_t temp_c)
{
    int32_t v = temp_compensate(mv, temp_c);
    uint8_t s;

    last_comp_mv = (uint16_t)v;
    if (v < 10500)
        s = 0;          /* deep discharge fault */
    else if (v < 11800)
        s = 1;          /* recovery */
    else if (v < 13200)
        s = 2;          /* bulk */
    else if (v < 13800)
        s = 3;          /* absorption */
    else if (v < 14400)
        s = 4;          /* float */
    else if (v <= 15000)
        s = 5;          /* equalise */
    else
        s = 6;          /* over-voltage */
    charge_stage = s;
    stage_hits[s & 7]++;
    return s;
}

int32_t t_bucket(int32_t x)
{
    if (x < -1000000)
        return -3;
    else if (x < -1000)
        return -2;
    else if (x < 0)
        return -1;
    else if (x == 0)
        return 0;
    else if (x <= 1000)
        return 1;
    else if (x <= 1000000)
        return 2;
    return 3;
}

uint16_t t_grade(uint8_t a, uint8_t b, uint16_t limit)
{
    uint16_t r;
    if (a > b) {
        if (a - b > 100)
            r = 1;
        else
            r = 2;
    } else if (a == b) {
        r = (a & 1) ? 3 : 4;
    } else if ((uint16_t)(a + b) > limit) {
        r = 5;
    } else if (b > 200) {
        r = 6;
    } else {
        r = (uint16_t)(a * 3 + b);
    }
    return r;
}
