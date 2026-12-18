-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | C28x condition codes (SPRU430F, the COND field) as IR predicates.
--
-- A compare computes @lhs - rhs@ and sets the flags; a conditional branch
-- tests them. We reconstruct the branch predicate directly from the
-- compared operands: e.g. COND=EQ over (AX, #5) becomes @AX == 5@. The
-- codes HI/HIS/LO/LOS test the carry: after a compare that is @lhs >= rhs@,
-- unsigned, and they become unsigned comparisons; after an addition or a
-- shift it is what that left there. TC/NTC test the bit-test flag, held in
-- the virtual register @cmp.tc@.
module Disasm.ISA.C28x.Cond
  ( condExpr
  , isUnconditional
  , testsV
  , cndfExpr
  ) where

import           Disasm.IR.Float (FpRel(FEq, FLe, FLt))
import           Disasm.IR.Typed
  ( Expr(Logic, Not, Rel, Sel, SExt, Trunc)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne)
  , W(W1, W16, W32, W64, W8)
  , cnst
  )

isUnconditional :: Integer -> Bool
isUnconditional c = c == 0xF

-- | OV and NOV. The test clears the flag.
testsV :: Integer -> Bool
testsV c = c `elem` [0xA, 0xB]

-- | The operands are held zero-extended to 32 bits ("Disasm.ISA.C28x.Regs"),
-- so EQ and NEQ compare them as they are; the signed codes compare them as
-- signed values of the compare's width, @w@ (16 or 32). With 1 for a width they
-- are floats, which the FPU compared.
condExpr :: Integer       -- ^ COND code
         -> Expr 'W8      -- ^ compare width in bits (16 or 32), or 1
         -> Expr 'W32     -- ^ compare lhs
         -> Expr 'W32     -- ^ compare rhs
         -> Expr 'W1      -- ^ carry
         -> Expr 'W1      -- ^ overflow
         -> Expr 'W1      -- ^ tc flag (for TC/NTC)
         -> Maybe (Expr 'W1)
condExpr code w a b c v tc = case code of
  0x0 -> Just (Not equal)                        -- NEQ
  0x1 -> Just equal                              -- EQ
  0x2 -> Just (either' (Rel (FpIs FLt) b a) (Rel Gt (sx a) (sx b)))   -- GT  (signed)
  0x3 -> Just (either' (Rel (FpIs FLe) b a) (Rel Ge (sx a) (sx b)))   -- GEQ
  0x4 -> Just (either' (Rel (FpIs FLt) a b) (Rel Lt (sx a) (sx b)))   -- LT
  0x5 -> Just (either' (Rel (FpIs FLe) a b) (Rel Le (sx a) (sx b)))   -- LEQ
  0x6 -> Just (Logic LAnd c (Not equal))        -- HI:    C = 1 and Z = 0
  0x7 -> Just c                                  -- HIS/C: C = 1
  0x8 -> Just (Not c)                            -- LO/NC: C = 0
  0x9 -> Just (Logic LOr (Not c) equal)   -- LOS:   C = 0 or Z = 1
  0xA -> Just (Not v)                            -- NOV:   V = 0
  0xB -> Just v                                  -- OV:    V = 1
  0xC -> Just (Rel Eq  tc (cnst 0))  -- NTC
  0xD -> Just (Rel Ne  tc (cnst 0))  -- TC
  _   -> Nothing              -- NBIO/UNC: not modelled as data predicates
  where
    equal = either' (Rel (FpIs FEq) a b) (Rel Eq a b)
    either' = Sel (Rel Eq w (cnst 1))
    -- the operand as a signed value of the width, sign-extended to 64 bits
    sx :: Expr 'W32 -> Expr 'W64
    sx x = Sel (Rel Eq w (cnst 16)) (SExt (Trunc x :: Expr 'W16)) (SExt x)

-- | The FPU's conditions (SPRUHS1, the CNDF field), of the operands of its
-- last compare and its test flag. Nothing for the overflow and underflow
-- flags, which are not modelled.
cndfExpr :: Integer -> Expr 'W32 -> Expr 'W32 -> Expr 'W1 -> Maybe (Expr 'W1)
cndfExpr code a b tf = case code of
  0x0 -> Just (Not (Rel (FpIs FEq) a b))
  0x1 -> Just (Rel (FpIs FEq) a b)
  0x2 -> Just (Rel (FpIs FLt) b a)
  0x3 -> Just (Rel (FpIs FLe) b a)
  0x4 -> Just (Rel (FpIs FLt) a b)
  0x5 -> Just (Rel (FpIs FLe) a b)
  0xA -> Just tf
  0xB -> Just (Not tf)
  _   -> Nothing
