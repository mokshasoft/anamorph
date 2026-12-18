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
 *   sat32(x)                  the nearest int32_t to x (saturating arithmetic)
 *   sext_if(c, v)             c ? v sign-extended from 16 bits : v
 *                             (C28x: results that depend on the SXM mode bit)
 *   as_f32(x), as_u32(f)      a float's bits as the float, and back (registers
 *   as_f64(x), as_u64(d)      and memory hold bits; 64: a double)
 *   f64_to_s64(d),            d as an integer, toward zero; the smallest there
 *   f64_to_s32(d)             is when it does not fit (C leaves that undefined)
 *   sat_s16(d), sat_u16(d),   d toward zero, as the nearest integer of the type
 *   sat_s32(d), sat_u32(d)
 *   fw_ret                    what a function returning several registers
 *                             returns (x86-64 rax:rdx, a small struct):
 *                             r[i] is its i-th return register, then what
 *                             it returns on the stack
 *
 *   unknown("what")           a value the decompiler does not know: stops the
 *                             program
 *
 *   sqrtf(x), sqrt(d)         as in <math.h> (link with -lm)
 *
 * Firmware does what standard C leaves undefined: it reads one address at
 * two widths, and address 0 is memory. GCC and clang take such code as it
 * is meant with
 *
 *   -fno-strict-aliasing -fno-delete-null-pointer-checks
 *
 * The machine rounds after each operation on floats: a compiler must not
 * make one of a multiplication and an addition (the pragma below; GCC
 * ignores it and needs -ffp-contract=off).
 */
#ifndef FWDEC_H
#define FWDEC_H
#include <stdint.h>
#pragma STDC FP_CONTRACT OFF

#ifndef __TMS320C28XX__
#define __interrupt                     /* only TI's compiler has it */
#endif

void abort(void);
/* (<math.h> itself would take names the output may use: j0, y1, gamma) */
float sqrtf(float);
double sqrt(double);

static inline uint64_t shl64(uint64_t x, uint64_t n) { return n < 64 ? x << n : 0; }
static inline uint64_t shr64(uint64_t x, uint64_t n) { return n < 64 ? x >> n : 0; }
static inline uint64_t sar64(int64_t x, uint64_t n) { return (uint64_t)(x >> (n < 63 ? n : 63)); }
static inline int32_t sat32(int64_t x) { return x > INT32_MAX ? INT32_MAX : x < INT32_MIN ? INT32_MIN : (int32_t)x; }
static inline float as_f32(uint32_t x) { union { uint32_t u; float f; } v = { x }; return v.f; }
static inline uint32_t as_u32(float x) { union { float f; uint32_t u; } v = { x }; return v.u; }
static inline double as_f64(uint64_t x) { union { uint64_t u; double f; } v = { x }; return v.f; }
static inline uint64_t as_u64(double x) { union { double f; uint64_t u; } v = { x }; return v.u; }
static inline int64_t f64_to_s64(double x) { return x >= -9223372036854775808.0 && x < 9223372036854775808.0 ? (int64_t)x : INT64_MIN; }
static inline int32_t f64_to_s32(double x) { return x > -2147483649.0 && x < 2147483648.0 ? (int32_t)x : INT32_MIN; }
static inline int16_t sat_s16(double x) { return (int16_t)(x <= -32768.0 ? -32768.0 : x >= 32767.0 ? 32767.0 : x); }
static inline uint16_t sat_u16(double x) { return (uint16_t)(x <= 0.0 ? 0.0 : x >= 65535.0 ? 65535.0 : x); }
static inline int32_t sat_s32(double x) { return (int32_t)(x <= -2147483648.0 ? -2147483648.0 : x >= 2147483647.0 ? 2147483647.0 : x); }
static inline uint32_t sat_u32(double x) { return (uint32_t)(x <= 0.0 ? 0.0 : x >= 4294967295.0 ? 4294967295.0 : x); }
static inline uint64_t unknown(const char *what) { (void)what; for (;;) abort(); }
typedef struct { uint64_t r[8]; } fw_ret;
/* a function's name in assembly */
#define ASM_NAME_(f) #f
#define ASM_NAME(f) ASM_NAME_(f)
#define sext_if(c, v) ((c) ? (uint64_t)(int64_t)(int16_t)(v) : (uint64_t)(v))

#endif
