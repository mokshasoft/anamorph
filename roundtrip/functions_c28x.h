/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Between functions_c28x.c (the test) and the C that functions_c28x.py
 * makes of each decompiled function. */
#ifndef FUNCTIONS_C28X_H
#define FUNCTIONS_C28X_H
#include <stdint.h>
#include "c28x_mem.h"

/* A pointer has all 32 bits of its register. */
#undef W
#define W(a) ((void *)(MEM + (uint32_t)(a)))

struct drive { uint32_t at; void (*run)(void); int lines[2]; unsigned where[8]; };
/* (where: the places each result may be in, see places[] of the test) */
extern const struct drive drives[];

/* what a parameter has: a register, or the stack at SP - n */
uint64_t rt_start(const char *reg, int at, int bits);
uint64_t rt_start_stack(int n, int bits);
/* what the function returns */
void rt_return(int count, int bits, const uint64_t *values);

/* a call from the C: its registers, then run it */
void rt_call_begin(uint32_t at);
void rt_set(const char *reg, int at, int bits, uint64_t value);
void rt_set_stack(int n, int bits, uint64_t value);
void rt_call_run(uint32_t at);
uint64_t rt_get(const char *reg, int at, int bits);

void rt_cpu(const char *what);
#endif
