/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Functions called by name, where the result is not used, and through a
 * pointer, where it is. Who sees only the calls by name takes the result for
 * unused. The pointer's value is nowhere in the data: the code makes it, in
 * many ways: with two instructions, a part of it in each, or in memory at
 * once without a register. Each way has a function of its own, for one way
 * seen is enough for a function. (The pointer is in no variable of the
 * program: those are compared, and it differs.) */
#include <stdint.h>

typedef uint32_t (*step)(uint32_t, uint32_t);
static uint32_t total;

__attribute__((noinline)) static uint32_t chosen(uint32_t a, uint32_t b)
{
    total += a;
    return total * 3 + b;
}

__attribute__((noinline)) static uint32_t other(uint32_t a, uint32_t b)
{
    total ^= b;
    return a - total;
}

__attribute__((noinline)) static uint32_t stored(uint32_t a, uint32_t b)
{
    total -= a;
    return total ^ (b << 3);
}

__attribute__((noinline)) static uint32_t passed(uint32_t a, uint32_t b)
{
    total += b * 5;
    return total + a;
}

__attribute__((noinline)) static uint32_t passed_too(uint32_t a, uint32_t b)
{
    total ^= a * 3;
    return total - b;
}

__attribute__((noinline)) static uint32_t apply(step f, uint32_t a)
{
    return f(a, 9) * 2;
}

uint32_t t_by_name(uint32_t a, uint32_t b)
{
    chosen(a, b);
    other(b, a);
    stored(a, a);
    passed(b, b);
    passed_too(a, b);
    return total;
}

uint32_t t_one_of_two(uint32_t a, uint32_t b)
{
    step volatile f = a & 1 ? chosen : other;
    return f(b, a) + 1;
}

uint32_t t_stored(uint32_t a)
{
    step volatile f = stored;
    return f(a, 7);
}

uint32_t t_passed(uint32_t a)
{
    return apply(passed, a) + apply(passed_too, a);
}
