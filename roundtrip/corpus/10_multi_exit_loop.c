/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: loops with two or more exits (goto-free multi-exit search) */
#include <stdint.h>

const uint16_t fault_codes[20] = {
    0x0101, 0x0102, 0x0200, 0x0201, 0x0305, 0x0306, 0x0400, 0x0410, 0x0500, 0x0501,
    0x0600, 0x0700, 0x0701, 0x0702, 0x0800, 0x0900, 0x0A00, 0x0B01, 0x0C02, 0x0D03
};
uint16_t event_log[16] = {
    5, 9, 0, 3, 0x0700, 12, 0xFFFF, 4, 0x0201, 8, 1, 1, 0, 7, 0x0D03, 2
};
uint8_t exit_reason;

int32_t t_scan_log(uint16_t stop_mark, uint8_t max_zero)
{
    uint32_t i, zeros = 0;
    for (i = 0; i < 16; i++) {
        uint16_t e = event_log[i];
        if (e == stop_mark) {
            exit_reason = 1;
            return (int32_t)i;
        }
        if (e == 0) {
            zeros++;
            if (zeros > max_zero) {
                exit_reason = 2;
                return -(int32_t)i;
            }
        }
        if (e == 0xFFFF) {
            exit_reason = 3;
            break;
        }
    }
    if (i == 16)
        exit_reason = 4;
    return 1000 + (int32_t)zeros;
}

int32_t t_known_fault(uint16_t code)
{
    uint32_t lo = 0, n = 0;
    while (lo < 20) {
        n++;
        if (fault_codes[lo] == code)
            return (int32_t)lo;
        if (fault_codes[lo] > code)
            return -(int32_t)n;
        if ((fault_codes[lo] >> 8) == (code >> 8) && (code & 0xFF) == 0xFF)
            return 100 + (int32_t)lo;
        lo++;
    }
    return -100;
}

uint32_t t_match_run(uint16_t v, uint8_t need)
{
    uint32_t i = 0, run = 0, best = 0;
    uint32_t want = (need & 7u) + 1u;
    while (1) {
        if (i >= 16)
            break;
        if (event_log[i] <= v) {
            run++;
            if (run > best)
                best = run;
            if (run >= want)
                return 0x100u | i;
        } else {
            run = 0;
        }
        i++;
    }
    return best;
}
