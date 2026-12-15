/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: loops with break and continue, condition tested first (while) vs. after */
#include <stdint.h>

int16_t samples[24] = {
    120, -45, 3000, 77, -1, 0, 512, -3000, 15, 15, 260, -260,
    999, 1001, -32768, 32767, 4, 8, 16, -16, 100, 200, 300, 400
};
uint8_t skipped;
uint8_t processed;

int32_t t_sum_valid(int16_t lo, int16_t hi, uint8_t stop_at)
{
    int32_t sum = 0;
    uint32_t i;
    skipped = 0;
    processed = 0;
    for (i = 0; i < 24; i++) {
        int16_t s = samples[i];
        if (s == stop_at)
            break;
        if (s < lo || s > hi) {
            skipped++;
            continue;
        }
        if (s == 0)
            continue;
        sum += s;
        processed++;
    }
    return sum;
}

int32_t t_first_negative_after(uint8_t start)
{
    uint32_t i = start;
    while (i < 24) {
        if (samples[i] >= 0) {
            i++;
            continue;
        }
        return (int32_t)i;
    }
    return -1;
}

void t_patch(uint8_t idx, int16_t val, uint8_t count)
{
    uint32_t i = idx;
    uint32_t n = count & 7u;
    while (n-- > 0) {
        if (i >= 24)
            break;
        if (samples[i] == val) {
            i += 2;
            continue;
        }
        samples[i] = val;
        i++;
    }
}

uint32_t t_skip_spaces(uint32_t bits)
{
    uint32_t pos = 0, words = 0, in_word = 0;
    do {
        uint32_t b = (bits >> pos) & 1u;
        pos++;
        if (!b) {
            in_word = 0;
            continue;
        }
        if (!in_word)
            words++;
        in_word = 1;
    } while (pos < 32);
    return words;
}
