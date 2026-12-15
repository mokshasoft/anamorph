/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: for / while / do-while loops in ADC filtering (moving average, IIR, median of 3) */
#include <stdint.h>

uint16_t adc_hist[16];
uint8_t adc_idx;
uint32_t adc_sum;
uint16_t iir_state;
uint16_t filtered;

static uint16_t med3(uint16_t a, uint16_t b, uint16_t c)
{
    if (a > b) { uint16_t t = a; a = b; b = t; }
    if (b > c) { uint16_t t = b; b = c; c = t; }
    if (a > b) { b = a; }
    return b;
}

uint16_t t_moving_avg(uint16_t sample)
{
    uint32_t sum = 0;
    uint32_t i;
    adc_hist[adc_idx & 15u] = sample & 0x0FFFu;
    adc_idx = (uint8_t)((adc_idx + 1u) & 15u);
    for (i = 0; i < 16; i++)
        sum += adc_hist[i];
    adc_sum = sum;
    filtered = (uint16_t)(sum >> 4);
    return filtered;
}

uint16_t t_iir(uint16_t sample, uint8_t shift)
{
    uint32_t k = (shift & 7u) + 1u;
    int32_t s = (int32_t)(sample & 0x0FFFu) << 4;
    int32_t st = iir_state;
    st += (s - st) / (int32_t)(1u << k);
    iir_state = (uint16_t)st;
    return (uint16_t)(st >> 4);
}

uint16_t t_burst_median(uint16_t seed, uint8_t n)
{
    uint32_t cnt = (n & 15u) + 3u;
    uint16_t a, b, c;
    uint32_t acc = 0, i = 0;
    uint16_t x = seed;
    a = b = c = 0;
    do {
        x = (uint16_t)(x * 25173u + 13849u);
        a = b;
        b = c;
        c = x >> 4;
        if (i >= 2)
            acc += med3(a, b, c);
        i++;
    } while (i < cnt);
    return (uint16_t)(acc / (cnt - 2u));
}

uint8_t t_settle(uint16_t target, uint16_t start)
{
    uint16_t v = start & 0x0FFFu;
    uint16_t t = target & 0x0FFFu;
    uint8_t steps = 0;
    while (v != t && steps < 200) {
        int32_t d = (int32_t)t - (int32_t)v;
        if (d > 0)
            v = (uint16_t)(v + (d > 3 ? d / 4 : 1));
        else
            v = (uint16_t)(v - (d < -3 ? -d / 4 : 1));
        steps++;
    }
    return steps;
}
