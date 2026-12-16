/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: && and || whose operands call functions, with an else: which
 * calls are made, and in what order, shows in the globals */
#include <stdint.h>

uint32_t asked;
uint32_t counts[4];
uint8_t pins;

__attribute__((noinline)) static uint32_t pin(uint32_t n)
{
    asked = asked * 5 + n + 1;
    return (pins >> n) & 1;
}

__attribute__((noinline)) static uint64_t wide(uint32_t n)
{
    asked = asked * 7 + n;
    return ((uint64_t)(pins & n) << 32) | asked;
}

__attribute__((noinline)) static void pattern(void)
{
    if (pin(0) == 1 && pin(1) == 0 && pin(2) == 0 && pin(3) == 1) {
        counts[0]++;
        if (counts[0] == 4)
            counts[1] = 0;
    } else {
        if (counts[0] >= 2)
            counts[1]++;
        counts[0] = 0;
    }
}

__attribute__((noinline)) static uint32_t any(uint32_t x)
{
    if (pin(x & 3) || (x > 9 && pin(4)) || pin(5) != 0) {
        counts[2] += x;
        x ^= asked;
    } else {
        counts[3]++;
        x += 3;
    }
    return x + counts[2];
}

__attribute__((noinline)) static uint32_t high(uint32_t x)
{
    if (x != 3 && (wide(x) >> 32) != 0 && (wide(x + 1) >> 32) == 1) {
        counts[1] += x;
        counts[2]++;
    } else {
        counts[3] += 2;
        counts[0] ^= x;
    }
    return counts[0] + counts[3];
}

uint32_t t_pattern(uint8_t p) { pins = p; pattern(); return asked + counts[0]; }
uint32_t t_pattern_low(uint8_t p) { pins = (uint8_t)((p & 3) ? 9 : p >> 2); pattern(); return asked + counts[1]; }
uint32_t t_any(uint8_t p, uint8_t x) { pins = p; return any(x) ^ asked; }
uint32_t t_high(uint8_t p, uint8_t x) { pins = p; return high(x) + asked; }
uint32_t t_wide(uint8_t p, uint8_t x) { pins = p; uint64_t w = wide(x); return (uint32_t)w ^ (uint32_t)(w >> 32); }
