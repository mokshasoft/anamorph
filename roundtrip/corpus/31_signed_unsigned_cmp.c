/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: signed vs unsigned comparisons (jl/jb, lt/lo), mixed-width promotions */
#include <stdint.h>

uint32_t cmp_mask;

uint32_t t_cmp32(int32_t a, uint32_t b)
{
    uint32_t m = 0;
    if (a < 0) m |= 1;
    if ((uint32_t)a < b) m |= 2;
    if (a < (int32_t)(b & 0x7FFFFFFFu)) m |= 4;
    if ((uint32_t)a >= 0x80000000u) m |= 8;
    if (a > -100 && a < 100) m |= 16;
    if ((uint32_t)a + 100u < 200u) m |= 32;   /* unsigned range trick */
    if (b > 0xFFFFFF00u) m |= 64;
    if ((int32_t)b < 0) m |= 128;
    cmp_mask = m;
    return m;
}

uint32_t t_cmp16(int16_t a, uint16_t b, int8_t c, uint8_t d)
{
    uint32_t m = 0;
    if (a < b) m |= 1;               /* both promote to int: signed compare */
    if ((uint16_t)a < b) m |= 2;
    if (c < d) m |= 4;
    if ((uint8_t)c < d) m |= 8;
    if (a < c) m |= 16;
    if ((uint16_t)a > (uint8_t)c) m |= 32;
    if ((int8_t)d < 0) m |= 64;
    if ((int16_t)b < a) m |= 128;
    return m;
}

int32_t t_max_mixed(int32_t a, uint16_t b, int8_t c)
{
    int32_t m = a;
    if ((int32_t)b > m) m = b;
    if (c > m) m = c;
    return m;
}

uint8_t t_unsigned_wrap_cmp(uint32_t now, uint32_t deadline)
{
    /* timer comparison robust to wraparound */
    uint8_t r = 0;
    if ((int32_t)(now - deadline) >= 0) r |= 1;
    if (now >= deadline) r |= 2;
    if ((uint16_t)now - (uint16_t)deadline > 0) r |= 4;
    if ((uint16_t)(now - deadline) > 0x7FFFu) r |= 8;
    return r;
}
