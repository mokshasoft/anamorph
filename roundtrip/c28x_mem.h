/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* The C28x's memory on the host, for decompiled C28x code: word address A
 * is the halfword MEM[A]. run_c28x.py puts W() around every address the
 * decompiled code makes a pointer of. */
#ifndef C28X_MEM_H
#define C28X_MEM_H
#include <stdint.h>

/* (above the program and its heap, below 2 GB for the linker's symbols) */
#define MEM ((uint16_t *)0x60000000)
/* (an address register has 32 bits, of which 22 reach memory) */
#define W(a) ((void *)(MEM + ((uint32_t)(a) & 0x3fffff)))

/* A frame kept in memory: on a stack of its own, at 16-bit addresses */
extern uint16_t *rt_frames;
static inline uint16_t *rt_push(unsigned n)
{
    uint16_t *p = rt_frames;
    rt_frames += (n + 1) & ~1u;
    return p;
}
static inline void rt_pop(uint16_t **p) { rt_frames = *p; }
#define FRAME __attribute__((cleanup(rt_pop)))
#define ADDR(p) ((uintptr_t)((uint16_t *)(p) - MEM))

/* Instructions that control the CPU: nothing here */
#define EALLOW
#define EDIS
#define DINT
#define EINT
#define ESTOP0
#define ASP
#define NASP
#define C28ADDR
#define IRET
#define SETC(bits)
#define CLRC(bits)
#endif
