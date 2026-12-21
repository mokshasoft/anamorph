-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Equality of expressions (core/Disasm/IR/Typed.hs's eqE, the Eq instance
-- of the typed IR): the same tree, the same widths. Written out per type, so
-- that Anamorph.IR.Equal.Sound can prove each says what it should: equal
-- only when equal.
module Anamorph.IR.Equal where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.Prim using (eqI)

eqFpOp : FpOp → FpOp → Bool
eqFpOp FAdd FAdd = True
eqFpOp FSub FSub = True
eqFpOp FMul FMul = True
eqFpOp FDiv FDiv = True
eqFpOp _    _    = False
{-# COMPILE AGDA2HS eqFpOp #-}

eqFpRel : FpRel → FpRel → Bool
eqFpRel FEq FEq = True
eqFpRel FLt FLt = True
eqFpRel FLe FLe = True
eqFpRel _   _   = False
{-# COMPILE AGDA2HS eqFpRel #-}

eqFpFun : FpFun → FpFun → Bool
eqFpFun F32ToF64  F32ToF64  = True
eqFpFun F64ToF32  F64ToF32  = True
eqFpFun S64ToF32  S64ToF32  = True
eqFpFun S64ToF64  S64ToF64  = True
eqFpFun F64ToS64  F64ToS64  = True
eqFpFun F64ToS32  F64ToS32  = True
eqFpFun F64SatS16 F64SatS16 = True
eqFpFun F64SatU16 F64SatU16 = True
eqFpFun F64SatS32 F64SatS32 = True
eqFpFun F64SatU32 F64SatU32 = True
eqFpFun F32Sqrt   F32Sqrt   = True
eqFpFun F64Sqrt   F64Sqrt   = True
eqFpFun _         _         = False
{-# COMPILE AGDA2HS eqFpFun #-}

eqBinOp : BinOp → BinOp → Bool
eqBinOp Add    Add    = True
eqBinOp Sub    Sub    = True
eqBinOp Mul    Mul    = True
eqBinOp And    And    = True
eqBinOp Or     Or     = True
eqBinOp Xor    Xor    = True
eqBinOp UDiv   UDiv   = True
eqBinOp UMod   UMod   = True
eqBinOp SDiv   SDiv   = True
eqBinOp SMod   SMod   = True
eqBinOp UMulHi UMulHi = True
eqBinOp SMulHi SMulHi = True
eqBinOp (Fp a) (Fp b) = eqFpOp a b
eqBinOp _      _      = False
{-# COMPILE AGDA2HS eqBinOp #-}

eqShOp : ShOp → ShOp → Bool
eqShOp Shl Shl = True
eqShOp Shr Shr = True
eqShOp Sar Sar = True
eqShOp _   _   = False
{-# COMPILE AGDA2HS eqShOp #-}

eqRelOp : RelOp → RelOp → Bool
eqRelOp Eq       Eq       = True
eqRelOp Ne       Ne       = True
eqRelOp Lt       Lt       = True
eqRelOp Gt       Gt       = True
eqRelOp Le       Le       = True
eqRelOp Ge       Ge       = True
eqRelOp ULt      ULt      = True
eqRelOp UGt      UGt      = True
eqRelOp ULe      ULe      = True
eqRelOp UGe      UGe      = True
eqRelOp (FpIs a) (FpIs b) = eqFpRel a b
eqRelOp _        _        = False
{-# COMPILE AGDA2HS eqRelOp #-}

eqLogOp : LogOp → LogOp → Bool
eqLogOp LAnd LAnd = True
eqLogOp LOr  LOr  = True
eqLogOp _    _    = False
{-# COMPILE AGDA2HS eqLogOp #-}

eqUnOp : UnOp → UnOp → Bool
eqUnOp Neg      Neg      = True
eqUnOp Inv      Inv      = True
eqUnOp Popcnt   Popcnt   = True
eqUnOp Ctz      Ctz      = True
eqUnOp Clz      Clz      = True
eqUnOp Sat32    Sat32    = True
eqUnOp (FpTo a) (FpTo b) = eqFpFun a b
eqUnOp _        _        = False
{-# COMPILE AGDA2HS eqUnOp #-}

-- | The same tree, the same widths (Typed.hs's eqE).
eqE : Expr → Expr → Bool
eqE (Const w a)   (Const v b)     = eqI a b && eqW w v
eqE (RegE r)      (RegE s)        = regName r == regName s && eqW (regW r) (regW s)
eqE (MemE w a)    (MemE v b)      = eqE a b && eqW w v
eqE (Bin o a b)   (Bin p a' b')   = eqBinOp o p && eqE a a' && eqE b b'
eqE (Shift o a b) (Shift p a' b') = eqShOp o p && eqE a a' && eqE b b'
eqE (Rel o a b)   (Rel p a' b')   = eqRelOp o p && eqE a a' && eqE b b'
eqE (Logic o a b) (Logic p a' b') = eqLogOp o p && eqE a a' && eqE b b'
eqE (Not a)       (Not b)         = eqE a b
eqE (Un o a)      (Un p b)        = eqUnOp o p && eqE a b
eqE (ZExt w a)    (ZExt v b)      = eqE a b && eqW w v
eqE (SExt w a)    (SExt v b)      = eqE a b && eqW w v
eqE (Trunc w a)   (Trunc v b)     = eqE a b && eqW w v
eqE (Sel c a b)   (Sel c' a' b')  = eqE c c' && eqE a a' && eqE b b'
eqE (Unk w s)     (Unk v t)       = s == t && eqW w v
eqE _             _               = False
{-# COMPILE AGDA2HS eqE #-}
