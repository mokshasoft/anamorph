/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* What C cannot say: a context switch between two stacks, and an instruction
 * that is not lifted (IN, from an I/O space of its own).
 * Assembly: switch_stack, port */
#include <stdint.h>

/* (from in XAR4, to in AL; LCR left the caller's return address in RPC) */
void switch_stack(uint16_t *from, uint16_t to);
__asm("\t.text");
__asm("\t.global switch_stack");
__asm("switch_stack:");
__asm("\tPUSH RPC");
__asm("\tPUSH XAR1");
__asm("\tPUSH XAR2");
__asm("\tPUSH XAR3");
__asm("\tMOV AH, @SP");
__asm("\tMOV *+XAR4[0], AH");
__asm("\tMOV @SP, AL");
__asm("\tPOP XAR3");
__asm("\tPOP XAR2");
__asm("\tPOP XAR1");
__asm("\tPOP RPC");
__asm("\tLRETR");

uint16_t main_sp, other_sp;
uint32_t channel, switches;

void give(uint32_t v)
{
    channel = v;
    switches++;
    switch_stack(&other_sp, main_sp);
}

uint32_t t_resume(uint32_t a)
{
    switch_stack(&main_sp, other_sp);
    give(a);
    return channel;
}

uint16_t port(uint16_t a);
__asm("\t.global port");
__asm("port:");
__asm("\tMOV *SP++, AL");
__asm("\tIN *-SP[1], *(0x10)");
__asm("\tADD AL, *--SP");
__asm("\tLRETR");

uint32_t t_port(uint16_t a)
{
    return (uint32_t)port(a) * 3u;
}
