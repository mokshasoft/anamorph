/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: variables shared with an interrupt handler. The harness calls
 * on_irq from a timer, at any instruction. A read or write that the
 * compiled C leaves out shows as a loop that never ends. */
#include <stdint.h>

volatile uint32_t request, ready, payload, line, seen, ticks, slot;
volatile uint16_t flags[4];
volatile union { uint32_t whole; uint16_t half[2]; } word;

/* (acts only when asked, so what it leaves is the same every time) */
void on_irq(void)
{
    switch (request) {
    case 1: payload = payload * 3u + 1u; ready = 1; request = 0; break;
    case 2: if (line == 1) { seen = 1; request = 0; } break;
    case 3: ticks++; break;
    case 4: flags[slot & 3] = 1; request = 0; break;
    case 5: word.half[0] = 7; request = 0; break;
    }
}

/* a wait loop that only reads */
uint32_t t_wait(uint32_t a)
{
    payload = a;
    ready = 0;
    request = 1;
    while (ready == 0) { }
    return payload;
}

/* two writes in a row: the first is seen by the handler only (a read
 * between them: two stores alone are one packet on Hexagon, which no
 * interrupt comes between) */
uint32_t t_pulse(uint32_t a)
{
    seen = 0;
    request = 2;
    do {
        line = 1;
        (void)seen;
        line = 0;
    } while (seen == 0);
    return a + seen;
}

/* two reads of one variable differ now and then (the reads of another, 0,
 * give the interrupt time to come between: many of them, in a loop; six
 * were so short a time that on x86-64 the timer, whose interrupts land
 * where the CPU likes to take them, often came between only after
 * seconds, and the run ran out of its 20) */
uint32_t t_twice(uint32_t a)
{
    uint32_t x, y, zero;
    slot = 0;
    request = 3;
    do {
        x = ticks;
        zero = 0;
        for (int k = 0; k < 64; k++)
            zero += slot;
        y = ticks;
    } while (x == y + zero);
    request = 0;
    ticks = 0;
    return a;
}

/* an element of an array */
uint32_t t_slot(uint32_t a)
{
    uint32_t i = a & 3;
    flags[i] = 0;
    slot = i;
    request = 4;
    while (flags[i] == 0) { }
    return flags[0] + 2u * flags[1] + 4u * flags[2] + 8u * flags[3];
}

/* half of a variable used whole elsewhere */
uint32_t t_half(uint32_t a)
{
    word.whole = a << 16;
    request = 5;
    while (word.half[0] == 0) { }
    return word.whole;
}
