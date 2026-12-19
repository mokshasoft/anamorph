/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* What `anamorph lifted` prints, given a meaning: the IR's
 * (core/Disasm/IR/Typed/Eval.hs). A value of w bits is a uint64_t below
 * 2^w. Memory, calls and the CPU are the test's (functions_c28x.c). */
#ifndef LIFTED_H
#define LIFTED_H
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
struct lifted_function { uint32_t at; void (*run)(void); };
struct lifted_register { const char *name; u64 *value; };
extern const struct lifted_function lifted_functions[];
extern const struct lifted_register lifted_registers[];

void rt_block(int line);
u64 rt_load(int bits, u64 at);
void rt_store(int bits, u64 at, u64 value);
void rt_lifted_call(u64 at);
void rt_cpu(const char *what);
u64 rt_unknown(const char *what);
void rt_hole(const char *what);
/* the line of lifted.c at an access or a call: for time_c28x.py */
void rt_line(int line);

#define MASK(w) ((w) >= 64 ? ~0ull : (1ull << (w)) - 1)
#define REGISTER(r) u64 r;
#define GET(r, at, w) (((r) >> (at)) & MASK(w))
#define PUT(r, at, w, e) do { u64 v_ = (e); (r) = ((r) & ~(MASK(w) << (at))) | ((v_ & MASK(w)) << (at)); } while (0)
#define LOAD(w, a) (rt_line(__LINE__), rt_load(w, a))
#define STORE(w, a, e) do { u64 a_ = (a), v_ = (e); rt_line(__LINE__); rt_store(w, a_, v_); } while (0)
#define CALL(t) do { u64 t_ = (t); rt_line(__LINE__); rt_lifted_call(t_); } while (0)
#define CPU(what) rt_cpu(what)
#define UNKNOWN(what) rt_unknown(what)
#define HOLE(what) rt_hole(what)
#define BLOCK rt_block(__LINE__)

static inline int64_t s_(int w, u64 x) { return (int64_t)(x << (64 - w)) >> (64 - w); }
static inline float f_(u64 x) { uint32_t b = (uint32_t)x; float f; memcpy(&f, &b, 4); return f; }
static inline double d_(u64 x) { double d; memcpy(&d, &x, 8); return d; }
static inline u64 fb_(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
static inline u64 db_(double d) { u64 b; memcpy(&b, &d, 8); return b; }

/* (the operands in order, which C's own would not be) */
#define TWO_(a, b, e) ({ u64 x_ = (a); u64 y_ = (b); (e); })
#define BIN_(name, e) static inline u64 bin_##name(int w, u64 x, u64 y) { return (u64)(e) & MASK(w); }
BIN_(Add, x + y) BIN_(Sub, x - y) BIN_(Mul, x * y)
BIN_(And, x & y) BIN_(Or, x | y) BIN_(Xor, x ^ y)
BIN_(UDiv, y ? x / y : rt_unknown("x / 0"))
BIN_(UMod, y ? x % y : rt_unknown("x % 0"))
BIN_(SDiv, y && !(s_(w, y) == -1 && x == 1ull << (w - 1)) ? (u64)(s_(w, x) / s_(w, y)) : rt_unknown("x / 0"))
BIN_(SMod, y && !(s_(w, y) == -1 && x == 1ull << (w - 1)) ? (u64)(s_(w, x) % s_(w, y)) : rt_unknown("x % 0"))
BIN_(UMulHi, (unsigned __int128)x * y >> w)
BIN_(SMulHi, (__int128)s_(w, x) * s_(w, y) >> w)
BIN_(Fp_FAdd, w == 32 ? fb_(f_(x) + f_(y)) : db_(d_(x) + d_(y)))
BIN_(Fp_FSub, w == 32 ? fb_(f_(x) - f_(y)) : db_(d_(x) - d_(y)))
BIN_(Fp_FMul, w == 32 ? fb_(f_(x) * f_(y)) : db_(d_(x) * d_(y)))
BIN_(Fp_FDiv, w == 32 ? fb_(f_(x) / f_(y)) : db_(d_(x) / d_(y)))
BIN_(Shl, y >= (u64)w ? 0 : x << y)
BIN_(Shr, y >= (u64)w ? 0 : x >> y)
BIN_(Sar, s_(w, x) >> (y >= (u64)w ? w - 1 : (int)y))
BIN_(Eq, x == y) BIN_(Ne, x != y)
BIN_(Lt, s_(w, x) < s_(w, y)) BIN_(Gt, s_(w, x) > s_(w, y)) BIN_(Le, s_(w, x) <= s_(w, y)) BIN_(Ge, s_(w, x) >= s_(w, y))
BIN_(ULt, x < y) BIN_(UGt, x > y) BIN_(ULe, x <= y) BIN_(UGe, x >= y)
BIN_(FpIs_FEq, w == 32 ? f_(x) == f_(y) : d_(x) == d_(y))
BIN_(FpIs_FLt, w == 32 ? f_(x) < f_(y) : d_(x) < d_(y))
BIN_(FpIs_FLe, w == 32 ? f_(x) <= f_(y) : d_(x) <= d_(y))
#define BIN_Add(w, a, b) TWO_(a, b, bin_Add(w, x_, y_))
#define BIN_Sub(w, a, b) TWO_(a, b, bin_Sub(w, x_, y_))
#define BIN_Mul(w, a, b) TWO_(a, b, bin_Mul(w, x_, y_))
#define BIN_And(w, a, b) TWO_(a, b, bin_And(w, x_, y_))
#define BIN_Or(w, a, b) TWO_(a, b, bin_Or(w, x_, y_))
#define BIN_Xor(w, a, b) TWO_(a, b, bin_Xor(w, x_, y_))
#define BIN_UDiv(w, a, b) TWO_(a, b, bin_UDiv(w, x_, y_))
#define BIN_UMod(w, a, b) TWO_(a, b, bin_UMod(w, x_, y_))
#define BIN_SDiv(w, a, b) TWO_(a, b, bin_SDiv(w, x_, y_))
#define BIN_SMod(w, a, b) TWO_(a, b, bin_SMod(w, x_, y_))
#define BIN_UMulHi(w, a, b) TWO_(a, b, bin_UMulHi(w, x_, y_))
#define BIN_SMulHi(w, a, b) TWO_(a, b, bin_SMulHi(w, x_, y_))
#define BIN_Fp_FAdd(w, a, b) TWO_(a, b, bin_Fp_FAdd(w, x_, y_))
#define BIN_Fp_FSub(w, a, b) TWO_(a, b, bin_Fp_FSub(w, x_, y_))
#define BIN_Fp_FMul(w, a, b) TWO_(a, b, bin_Fp_FMul(w, x_, y_))
#define BIN_Fp_FDiv(w, a, b) TWO_(a, b, bin_Fp_FDiv(w, x_, y_))
#define SHIFT_Shl(w, a, b) TWO_(a, b, bin_Shl(w, x_, y_))
#define SHIFT_Shr(w, a, b) TWO_(a, b, bin_Shr(w, x_, y_))
#define SHIFT_Sar(w, a, b) TWO_(a, b, bin_Sar(w, x_, y_))
#define REL_Eq(w, a, b) TWO_(a, b, bin_Eq(w, x_, y_))
#define REL_Ne(w, a, b) TWO_(a, b, bin_Ne(w, x_, y_))
#define REL_Lt(w, a, b) TWO_(a, b, bin_Lt(w, x_, y_))
#define REL_Gt(w, a, b) TWO_(a, b, bin_Gt(w, x_, y_))
#define REL_Le(w, a, b) TWO_(a, b, bin_Le(w, x_, y_))
#define REL_Ge(w, a, b) TWO_(a, b, bin_Ge(w, x_, y_))
#define REL_ULt(w, a, b) TWO_(a, b, bin_ULt(w, x_, y_))
#define REL_UGt(w, a, b) TWO_(a, b, bin_UGt(w, x_, y_))
#define REL_ULe(w, a, b) TWO_(a, b, bin_ULe(w, x_, y_))
#define REL_UGe(w, a, b) TWO_(a, b, bin_UGe(w, x_, y_))
#define REL_FpIs_FEq(w, a, b) TWO_(a, b, bin_FpIs_FEq(w, x_, y_))
#define REL_FpIs_FLt(w, a, b) TWO_(a, b, bin_FpIs_FLt(w, x_, y_))
#define REL_FpIs_FLe(w, a, b) TWO_(a, b, bin_FpIs_FLe(w, x_, y_))

#define UN(name, e) static inline u64 UN_##name(int w, u64 x) { return (u64)(e) & MASK(w); }
UN(Neg, -x) UN(Inv, ~x) UN(Popcnt, __builtin_popcountll(x))
UN(Ctz, x ? __builtin_ctzll(x) : w) UN(Clz, x ? __builtin_clzll(x) - (64 - w) : w)
UN(Sat32, s_(w, x) > INT32_MAX ? INT32_MAX : s_(w, x) < INT32_MIN ? INT32_MIN : s_(w, x))
#define SATURATED(d, lo, hi) ((int64_t)((d) <= (lo) ? (lo) : (d) >= (hi) ? (hi) : (d)))
UN(FpTo_F32ToF64, db_(f_(x))) UN(FpTo_F64ToF32, fb_((float)d_(x)))
UN(FpTo_S64ToF32, fb_((float)(int64_t)x)) UN(FpTo_S64ToF64, db_((double)(int64_t)x))
UN(FpTo_F64ToS64, d_(x) >= -0x1p63 && d_(x) < 0x1p63 ? (int64_t)d_(x) : INT64_MIN)
UN(FpTo_F64ToS32, d_(x) > -0x1.00000002p31 && d_(x) < 0x1p31 ? (int64_t)d_(x) : INT32_MIN)
UN(FpTo_F64SatS16, SATURATED(d_(x), -32768.0, 32767.0)) UN(FpTo_F64SatU16, SATURATED(d_(x), 0.0, 65535.0))
UN(FpTo_F64SatS32, SATURATED(d_(x), -2147483648.0, 2147483647.0)) UN(FpTo_F64SatU32, SATURATED(d_(x), 0.0, 4294967295.0))
UN(FpTo_F32Sqrt, fb_(__builtin_sqrtf(f_(x)))) UN(FpTo_F64Sqrt, db_(__builtin_sqrt(d_(x))))
static inline u64 SEXT(int w, int from, u64 x) { return (u64)s_(from, x) & MASK(w); }
static inline u64 TRUNC(int w, u64 x) { return x & MASK(w); }
#endif
