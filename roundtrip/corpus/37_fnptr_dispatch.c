/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: function-pointer table dispatch (command handlers indexed by opcode) */
#include <stdint.h>

int32_t acc;
uint8_t last_op;
uint32_t op_counts[8];

typedef int32_t (*op_fn)(int32_t, int32_t);

static int32_t op_add(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }
static int32_t op_sub(int32_t a, int32_t b) { return (int32_t)((uint32_t)a - (uint32_t)b); }
static int32_t op_and(int32_t a, int32_t b) { return a & b; }
static int32_t op_xor(int32_t a, int32_t b) { return a ^ b; }
static int32_t op_min(int32_t a, int32_t b) { return a < b ? a : b; }

static int32_t op_shl(int32_t a, int32_t b)
{
    return (int32_t)((uint32_t)a << (b & 31));
}

static int32_t op_div(int32_t a, int32_t b)
{
    if (b == 0 || (b == -1 && a == INT32_MIN))
        return 0;
    return a / b;
}

static int32_t op_nop(int32_t a, int32_t b)
{
    (void)b;
    return a;
}

static const op_fn op_table[8] = { op_add, op_sub, op_and, op_xor, op_min, op_shl, op_div, op_nop };

int32_t t_exec(uint8_t op, int32_t operand)
{
    op_fn f = op_table[op & 7u];
    last_op = (uint8_t)(op & 7u);
    op_counts[op & 7u]++;
    acc = f(acc, operand);
    return acc;
}

int32_t t_program(uint32_t code, int32_t seed)
{
    uint32_t i;
    acc = seed;
    for (i = 0; i < 8; i++) {
        uint32_t op = (code >> (i * 4u)) & 7u;
        int32_t arg = (int32_t)((code >> i) & 0xFFu) - 100;
        acc = op_table[op](acc, arg);
    }
    return acc;
}

static op_fn pick(int32_t sel)
{
    return sel < 0 ? op_sub : sel > 0 ? op_add : op_nop;
}

int32_t t_pick(int32_t sel, int32_t a, int32_t b)
{
    return pick(sel)(a, b);
}
