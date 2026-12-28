-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The typed IR's expressions (core/Disasm/IR/Typed.hs), in the shape the
-- spike chose (plan 0.16, section 0): the width is a value in the nodes
-- that fix it, and "e has width w" is the relation _∶_
-- (Anamorph.IR.Typing), which the proofs carry and the compiled code never
-- sees. Every constructor of the GADT is here, with its index constraints
-- moved into _∶_.
module Anamorph.IR.Expr where

open import Haskell.Prelude hiding (Eq)

-- ---------------------------------------------------------------------------
-- Widths

data W : Set where
  W1 W8 W16 W32 W64 : W
{-# COMPILE AGDA2HS W deriving (Eq, Ord, Show) #-}

-- | The same width (the run-time test).
eqW : W → W → Bool
eqW W1  W1  = True
eqW W8  W8  = True
eqW W16 W16 = True
eqW W32 W32 = True
eqW W64 W64 = True
eqW _   _   = False
{-# COMPILE AGDA2HS eqW #-}

-- | Strictly narrower (the run-time test, today's `narrower`).
ltW : W → W → Bool
ltW W1  W8  = True
ltW W1  W16 = True
ltW W1  W32 = True
ltW W1  W64 = True
ltW W8  W16 = True
ltW W8  W32 = True
ltW W8  W64 = True
ltW W16 W32 = True
ltW W16 W64 = True
ltW W32 W64 = True
ltW _   _   = False
{-# COMPILE AGDA2HS ltW #-}

-- | Strictly narrower: the fact the proofs use (today's type family `Lt`).
data _<W_ : W → W → Set where
  1<8   : W1  <W W8
  1<16  : W1  <W W16
  1<32  : W1  <W W32
  1<64  : W1  <W W64
  8<16  : W8  <W W16
  8<32  : W8  <W W32
  8<64  : W8  <W W64
  16<32 : W16 <W W32
  16<64 : W16 <W W64
  32<64 : W32 <W W64

-- ---------------------------------------------------------------------------
-- Registers

record Reg : Set where
  no-eta-equality
  pattern
  constructor MkReg
  field
    regName : String
    regW    : W
open Reg public
{-# COMPILE AGDA2HS Reg #-}

-- ---------------------------------------------------------------------------
-- Operators (Typed.hs; the float ones are Disasm.IR.Float's)

data FpOp : Set where
  FAdd FSub FMul FDiv : FpOp
{-# COMPILE AGDA2HS FpOp deriving (Eq, Show) #-}

data FpRel : Set where
  FEq FLt FLe : FpRel
{-# COMPILE AGDA2HS FpRel deriving (Eq, Show) #-}

data FpFun : Set where
  F32ToF64 F64ToF32 S64ToF32 S64ToF64 F64ToS64 F64ToS32 : FpFun
  F64SatS16 F64SatU16 F64SatS32 F64SatU32 F32Sqrt F64Sqrt : FpFun
{-# COMPILE AGDA2HS FpFun deriving (Eq, Show) #-}

-- | Operands and result of one width.
data BinOp : Set where
  Add Sub Mul And Or Xor UDiv UMod SDiv SMod UMulHi SMulHi : BinOp
  Fp : FpOp → BinOp
{-# COMPILE AGDA2HS BinOp deriving (Eq, Show) #-}

-- | The count may have any width.
data ShOp : Set where
  Shl Shr Sar : ShOp
{-# COMPILE AGDA2HS ShOp deriving (Eq, Show) #-}

-- | Two operands of one width, a 1-bit result.
data RelOp : Set where
  Eq Ne Lt Gt Le Ge ULt UGt ULe UGe : RelOp
  FpIs : FpRel → RelOp
{-# COMPILE AGDA2HS RelOp deriving (Eq, Show) #-}

data LogOp : Set where
  LAnd LOr : LogOp
{-# COMPILE AGDA2HS LogOp deriving (Eq, Show) #-}

data UnOp : Set where
  Neg Inv Popcnt Ctz Clz Sat32 : UnOp
  FpTo : FpFun → UnOp
{-# COMPILE AGDA2HS UnOp deriving (Eq, Show) #-}

-- ---------------------------------------------------------------------------
-- Expressions

-- | The width is a field only where no operand fixes it: a constant, a
-- load, a widening or narrowing, a hole.
data Expr : Set where
  Const : W → Integer → Expr
  RegE  : Reg → Expr
  MemE  : W → Expr → Expr
  Bin   : BinOp → Expr → Expr → Expr
  Shift : ShOp → Expr → Expr → Expr
  Rel   : RelOp → Expr → Expr → Expr
  Logic : LogOp → Expr → Expr → Expr
  Not   : Expr → Expr
  Un    : UnOp → Expr → Expr
  ZExt  : W → Expr → Expr
  SExt  : W → Expr → Expr
  Trunc : W → Expr → Expr
  Sel   : Expr → Expr → Expr → Expr
  Unk   : W → String → Expr
{-# COMPILE AGDA2HS Expr #-}

widthOf : Expr → W
widthOf (Const w _)   = w
widthOf (RegE r)      = regW r
widthOf (MemE w _)    = w
widthOf (Bin _ a _)   = widthOf a
widthOf (Shift _ a _) = widthOf a
widthOf (Rel _ _ _)   = W1
widthOf (Logic _ _ _) = W1
widthOf (Not _)       = W1
widthOf (Un _ a)      = widthOf a
widthOf (ZExt w _)    = w
widthOf (SExt w _)    = w
widthOf (Trunc w _)   = w
widthOf (Sel _ a _)   = widthOf a
widthOf (Unk w _)     = w
{-# COMPILE AGDA2HS widthOf #-}
