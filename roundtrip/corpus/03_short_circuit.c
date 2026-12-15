/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: && and || short circuits, including side effects in the operands */
#include <stdint.h>

uint32_t probe_calls;
uint32_t check_log;
uint8_t fault_flags;
int16_t counter_a;

static int probe(uint32_t v, uint32_t bit)
{
    probe_calls++;
    check_log = (check_log << 3) ^ (bit & 7u);
    return (v >> (bit & 31u)) & 1u;
}

static int bump(void)
{
    counter_a = (int16_t)((uint16_t)counter_a + 1u);
    return counter_a & 1;
}

uint32_t t_and_chain(uint32_t v)
{
    if (probe(v, 0) && probe(v, 3) && probe(v, 7))
        return 1;
    if (probe(v, 1) || probe(v, 2) || probe(v, 4))
        return 2;
    return 3;
}

uint8_t t_faults(uint16_t mv, int16_t temp, uint16_t ma)
{
    uint8_t f = 0;
    if (mv > 15500 || (mv < 10000 && ma > 100))
        f |= 1;
    if ((temp > 60 && ma > 500) || temp < -20)
        f |= 2;
    if (!(mv > 11000) && !(temp >= 0))
        f |= 4;
    fault_flags = f;
    return f;
}

int32_t t_side_effects(int32_t a, int32_t b)
{
    int32_t r = 0;
    int x = (a > 0) && bump();
    int y = (b < 0) || bump();
    r = x * 10 + y;
    if (bump() && (a & 1) && bump())
        r += 100;
    if ((a == b) || (bump() && !bump()))
        r += 1000;
    return r + counter_a;
}

uint8_t t_in_window(int8_t x, int8_t lo, int8_t hi)
{
    return (uint8_t)((lo <= hi && x >= lo && x <= hi) || (lo > hi && (x >= lo || x <= hi)));
}
