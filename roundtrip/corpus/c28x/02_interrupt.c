/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Interrupt handlers: one that does all itself, one that calls (and so
 * saves every register a call may change). */
#include <stdint.h>

volatile uint32_t ticks, total;
volatile uint16_t last;

__interrupt void tick(void)
{
    ticks++;
    if ((ticks & 7) == 0) last = 0;
}

void add(uint16_t x)
{
    total += x;
    last = x;
}

__interrupt void received(void)
{
    add(last + 1);
}

uint32_t t_add(uint16_t a)
{
    add(a);
    return total;
}
