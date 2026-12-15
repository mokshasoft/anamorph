/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: mutual recursion (even/odd, recursive-descent expression evaluator over a buffer) */
#include <stdint.h>

uint8_t expr[24];
uint8_t expr_pos;
uint8_t expr_err;

static int is_odd(uint32_t n, uint32_t depth);

static int is_even(uint32_t n, uint32_t depth)
{
    if (n == 0)
        return 1;
    if (depth >= 20)
        return (n & 1u) == 0;
    return is_odd(n - 1, depth + 1);
}

static int is_odd(uint32_t n, uint32_t depth)
{
    if (n == 0)
        return 0;
    if (depth >= 20)
        return (n & 1u) != 0;
    return is_even(n - 1, depth + 1);
}

static int32_t parse_sum(uint32_t depth);

static int32_t parse_atom(uint32_t depth)
{
    uint8_t c;
    if (expr_pos >= 24 || depth > 8) {
        expr_err = 1;
        return 0;
    }
    c = expr[expr_pos];
    if (c == '(') {
        int32_t v;
        expr_pos++;
        v = parse_sum(depth + 1);
        if (expr_pos < 24 && expr[expr_pos] == ')')
            expr_pos++;
        else
            expr_err = 2;
        return v;
    }
    if (c >= '0' && c <= '9') {
        expr_pos++;
        return c - '0';
    }
    expr_err = 3;
    return 0;
}

static int32_t parse_sum(uint32_t depth)
{
    int32_t v = parse_atom(depth);
    while (expr_pos < 24 && !expr_err) {
        uint8_t op = expr[expr_pos];
        int32_t r;
        if (op != '+' && op != '-' && op != '*')
            break;
        expr_pos++;
        r = parse_atom(depth);
        if (op == '+') v = (int32_t)((uint32_t)v + (uint32_t)r);
        else if (op == '-') v = (int32_t)((uint32_t)v - (uint32_t)r);
        else v = (int32_t)((uint32_t)v * (uint32_t)r);
    }
    return v;
}

uint8_t t_parity(uint32_t n)
{
    return (uint8_t)(is_even(n & 0xFFFFu, 0) * 2 + is_odd(n >> 28, 0));
}

int32_t t_eval(uint32_t seed, uint8_t len)
{
    static const uint8_t alphabet[8] = {'1', '2', '7', '+', '-', '*', '(', ')'};
    uint32_t i, n = len % 25u, x = seed;
    for (i = 0; i < 24; i++) {
        x = x * 1103515245u + 12345u;
        expr[i] = i < n ? alphabet[(x >> 16) & 7u] : 0;
    }
    expr_pos = 0;
    expr_err = 0;
    return parse_sum(0);
}
