/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* fwdec.h: definitions the decompiler's C output uses (anamorph decompile).
 *
 * Values in the decompiler's IR are 64-bit patterns. These helpers give the
 * C the IR's meaning where plain C has none:
 *
 *   shl64(x, n), shr64(x, n)  x shifted as a uint64_t; 0 when n >= 64
 *                             (C leaves a shift by >= the width undefined)
 *   sar64(x, n)               x shifted arithmetically as an int64_t; all
 *                             sign bits when n >= 64
 *   sext_if(c, v)             c ? v sign-extended from 16 bits : v
 *                             (C28x: results that depend on the SXM mode bit)
 *   fw_ret                    what a function returning several registers
 *                             returns (x86-64 rax:rdx, a small struct):
 *                             r[i] is its i-th return register
 */
#ifndef FWDEC_H
#define FWDEC_H
#include <stdint.h>

static inline uint64_t shl64(uint64_t x, uint64_t n) { return n < 64 ? x << n : 0; }
static inline uint64_t shr64(uint64_t x, uint64_t n) { return n < 64 ? x >> n : 0; }
static inline uint64_t sar64(int64_t x, uint64_t n) { return (uint64_t)(x >> (n < 63 ? n : 63)); }
typedef struct { uint64_t r[4]; } fw_ret;
#define sext_if(c, v) ((c) ? (uint64_t)(int64_t)(int16_t)(v) : (uint64_t)(v))

#endif
