/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: queue / ring buffer push and pop with head/tail indices (UART RX FIFO) */
#include <stdint.h>

#define QSIZE 16u

uint8_t q_buf[QSIZE];
uint8_t q_head;
uint8_t q_tail;
uint8_t q_count;
uint16_t q_overruns;

static int q_push(uint8_t v)
{
    if (q_count >= QSIZE) {
        q_overruns++;
        return 0;
    }
    q_buf[q_head] = v;
    q_head = (uint8_t)((q_head + 1u) % QSIZE);
    q_count++;
    return 1;
}

static int q_pop(uint8_t *out)
{
    if (q_count == 0)
        return 0;
    *out = q_buf[q_tail];
    q_tail = (uint8_t)((q_tail + 1u) & (QSIZE - 1u));
    q_count--;
    return 1;
}

uint8_t t_push(uint8_t v, uint8_t n)
{
    uint32_t i, ok = 0;
    for (i = 0; i < (n & 31u); i++)
        ok += (uint32_t)q_push((uint8_t)(v + i));
    return (uint8_t)ok;
}

int32_t t_pop(void)
{
    uint8_t v;
    if (!q_pop(&v))
        return -1;
    return v;
}

uint32_t t_drain_sum(uint8_t max)
{
    uint32_t sum = 0, n = 0;
    uint8_t v;
    while (n < max && q_pop(&v)) {
        sum += v;
        n++;
    }
    return (sum << 8) | n;
}

uint8_t t_peek(uint8_t k)
{
    if (k >= q_count)
        return 0;
    return q_buf[(q_tail + k) & (QSIZE - 1u)];
}
