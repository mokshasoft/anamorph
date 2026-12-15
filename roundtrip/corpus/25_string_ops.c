/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: byte-string operations on global buffers (strlen, strcmp, strcpy, reverse, toupper) */
#include <stdint.h>

#define BUF 24

uint8_t str_a[BUF] = "inverter ok";
uint8_t str_b[BUF] = "inverter fault";
uint8_t work[BUF];

static uint32_t my_strlen(const uint8_t *s, uint32_t max)
{
    uint32_t n = 0;
    while (n < max && s[n] != 0)
        n++;
    return n;
}

static int32_t my_strcmp(const uint8_t *a, const uint8_t *b, uint32_t max)
{
    uint32_t i;
    for (i = 0; i < max; i++) {
        if (a[i] != b[i])
            return (int32_t)a[i] - (int32_t)b[i];
        if (a[i] == 0)
            return 0;
    }
    return 0;
}

static uint32_t my_strcpy(uint8_t *dst, const uint8_t *src, uint32_t cap)
{
    uint32_t i = 0;
    if (cap == 0)
        return 0;
    while (i + 1 < cap && src[i] != 0) {
        dst[i] = src[i];
        i++;
    }
    dst[i] = 0;
    return i;
}

static void my_reverse(uint8_t *s, uint32_t n)
{
    uint32_t i = 0, j;
    if (n < 2)
        return;
    j = n - 1;
    while (i < j) {
        uint8_t t = s[i];
        s[i++] = s[j];
        s[j--] = t;
    }
}

uint32_t t_len_cmp(uint8_t which)
{
    uint32_t la = my_strlen(str_a, BUF), lb = my_strlen(str_b, BUF);
    int32_t c = my_strcmp(str_a, str_b, BUF);
    return (which & 1u) ? la * 100u + lb : (uint32_t)c;
}

int32_t t_set_char(uint8_t idx, uint8_t ch, uint8_t which)
{
    uint8_t *s = (which & 1u) ? str_b : str_a;
    s[idx % BUF] = ch;
    return my_strcmp(str_a, str_b, BUF);
}

uint32_t t_copy_reverse(uint8_t cap, uint8_t upper)
{
    uint32_t n = my_strcpy(work, str_b, cap % (BUF + 1u));
    uint32_t i;
    my_reverse(work, n);
    if (upper)
        for (i = 0; i < n; i++)
            if (work[i] >= 'a' && work[i] <= 'z')
                work[i] = (uint8_t)(work[i] - 32);
    return n | ((uint32_t)work[0] << 8);
}
