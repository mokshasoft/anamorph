/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: a variadic function whose arguments are read through a pointer
 * into its caller's frame (va_arg): its stack arguments are not the slots
 * it reads at known offsets, so its frame must be the machine's */
#include <stdarg.h>
#include <stdint.h>

int32_t result_last;

static __attribute__((noinline)) int32_t sum_n(int32_t n, ...)
{
    va_list ap;
    int32_t s = 0, i, x = 0;
    va_start(ap, n);
    for (i = 0; i < n; i++) {
        x = va_arg(ap, int32_t);
        s += x * (i + 1);
    }
    va_end(ap);
    result_last = x;
    return s;
}

int32_t t_varargs(int32_t a, int32_t b, uint8_t k)
{
    int32_t n = (k & 7) + 4;
    return sum_n(n, a, b, a + b, a - b, a ^ b, a * 3, b * 5, a + 7, b - 9, a & b, a | b);
}
