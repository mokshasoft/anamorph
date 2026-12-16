/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: functions known only through a pointer that return what another
 * function returned */
#include <stdint.h>

int32_t total;

typedef int32_t (*step_fn)(int32_t);

__attribute__((noinline)) static int32_t scale(int32_t a) { total += a; return a * 3 + 1; }
__attribute__((noinline)) static int32_t clampit(int32_t a) { total ^= a; return a > 1000 ? 1000 : a; }

static int32_t by_tail(int32_t a) { return scale(a); }
static int32_t by_call(int32_t a) { int32_t r = clampit(a + 1); total++; return r; }
static int32_t by_either(int32_t a) { return a & 1 ? scale(a) : clampit(a); }

static const step_fn steps[4] = { by_tail, by_call, by_either, scale };

int32_t t_chain(uint8_t which, int32_t a)
{
    int32_t r = steps[which & 3](a);
    total += r;
    return r;
}
