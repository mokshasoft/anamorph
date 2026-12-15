/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: switch with fallthrough, default in the middle, Duff-style unrolled copy */
#include <stdint.h>

uint8_t init_level;
uint32_t init_mask;
uint8_t dst_buf[32];
const uint8_t src_buf[32] = {
    1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 121, 98, 219, 61,
    24, 85, 109, 194, 47, 241, 32, 17, 49, 66, 115, 181, 40, 221, 5, 226
};

void t_init_from(uint8_t level)
{
    uint32_t m = 0;
    switch (level) {
    case 5:
        m |= 0x10;
        /* fallthrough */
    case 4:
        m |= 0x08;
        /* fallthrough */
    default:
        m |= 0x100;
        /* fallthrough */
    case 3:
        m |= 0x04;
        /* fallthrough */
    case 2:
        m |= 0x02;
        break;
    case 1:
        m |= 0x01;
        break;
    case 0:
        break;
    }
    init_level = level;
    init_mask = m;
}

uint32_t t_unrolled_copy(uint8_t count, uint8_t offset)
{
    uint32_t n = count & 31u;
    uint32_t i = offset & 31u;
    uint32_t sum = 0;
    uint32_t rounds = (n + 3u) / 4u;
    if (n == 0)
        return 0;
    switch (n & 3u) {
    case 0: do { dst_buf[i] = src_buf[i]; sum += dst_buf[i]; i = (i + 1u) & 31u;
            /* fallthrough */
    case 3:      dst_buf[i] = src_buf[i]; sum += dst_buf[i]; i = (i + 1u) & 31u;
            /* fallthrough */
    case 2:      dst_buf[i] = src_buf[i]; sum += dst_buf[i]; i = (i + 1u) & 31u;
            /* fallthrough */
    case 1:      dst_buf[i] = src_buf[i]; sum += dst_buf[i]; i = (i + 1u) & 31u;
            } while (--rounds > 0);
    }
    return sum;
}

int32_t t_days_before(uint8_t month, uint8_t leap)
{
    int32_t d = 0;
    switch (month) {
    case 12: d += 30; /* fallthrough */
    case 11: d += 31; /* fallthrough */
    case 10: d += 30; /* fallthrough */
    case 9:  d += 31; /* fallthrough */
    case 8:  d += 31; /* fallthrough */
    case 7:  d += 30; /* fallthrough */
    case 6:  d += 31; /* fallthrough */
    case 5:  d += 30; /* fallthrough */
    case 4:  d += 31; /* fallthrough */
    case 3:  d += leap ? 29 : 28; /* fallthrough */
    case 2:  d += 31; /* fallthrough */
    case 1:  break;
    default: d = -1; break;
    }
    return d;
}
