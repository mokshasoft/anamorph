/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: loop controlled by a flag variable; button/input debouncing with counters */
#include <stdint.h>

uint8_t db_count[8];
uint8_t db_state;
uint8_t db_events;
uint32_t db_ticks;

#define DB_THRESHOLD 4

uint8_t t_debounce(uint8_t raw)
{
    uint32_t i;
    uint8_t changed = 0;
    db_ticks++;
    for (i = 0; i < 8; i++) {
        uint8_t bit = (uint8_t)(1u << i);
        uint8_t in = (uint8_t)((raw & bit) != 0);
        uint8_t cur = (uint8_t)((db_state & bit) != 0);
        if (in == cur) {
            db_count[i] = 0;
            continue;
        }
        db_count[i]++;
        if (db_count[i] >= DB_THRESHOLD) {
            db_state ^= bit;
            db_count[i] = 0;
            changed |= bit;
        }
    }
    if (changed)
        db_events++;
    return changed;
}

uint8_t t_feed_pattern(uint32_t pattern, uint8_t reps)
{
    uint32_t n = (reps & 15u) + 1u;
    uint8_t total = 0;
    uint32_t k;
    for (k = 0; k < n; k++)
        total = (uint8_t)(total | t_debounce((uint8_t)(pattern >> ((k & 3u) * 8u))));
    return total;
}

int32_t t_find_stable(uint32_t bits, uint8_t need)
{
    int done = 0;
    int32_t pos = 0;
    uint32_t run = 0, last = 2;
    uint32_t want = (need & 15u) + 1u;
    while (!done) {
        uint32_t b = (bits >> pos) & 1u;
        if (b == last) {
            run++;
        } else {
            run = 1;
            last = b;
        }
        if (run >= want)
            done = 1;
        else if (pos == 31) {
            done = 1;
            pos = -1;
        } else
            pos++;
    }
    return pos;
}
