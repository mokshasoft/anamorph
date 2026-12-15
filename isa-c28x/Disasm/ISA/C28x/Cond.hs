-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | C28x condition codes (SPRU430F, the COND field) as IR predicates.
--
-- A compare computes @lhs - rhs@ and sets the flags; a conditional branch
-- tests them. We reconstruct the branch predicate directly from the
-- compared operands: e.g. COND=EQ over (AX, #5) becomes @AX == 5@. The
-- carry-based codes (HI/HIS/LO/LOS) map to unsigned comparisons, which is
-- what the C compiler emits them for. TC/NTC test the bit-test flag, held
-- in the virtual register @tc@.
module Disasm.ISA.C28x.Cond
  ( condExpr
  , isUnconditional
  ) where

import           Disasm.IR.Typed
  ( Expr(Rel, Sel, SExt, Trunc)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , W(W1, W16, W32, W64, W8)
  , cnst
  )

isUnconditional :: Integer -> Bool
isUnconditional c = c == 0xF

-- | The operands are held zero-extended to 32 bits ("Disasm.ISA.C28x.Regs"),
-- so the unsigned codes compare them as they are; the signed codes compare
-- them as signed values of the compare's width, @w@ (16 or 32).
condExpr :: Integer       -- ^ COND code
         -> Expr 'W8      -- ^ compare width in bits (16 or 32)
         -> Expr 'W32     -- ^ compare lhs
         -> Expr 'W32     -- ^ compare rhs
         -> Expr 'W1      -- ^ tc flag (for TC/NTC)
         -> Maybe (Expr 'W1)
condExpr code w a b tc = case code of
  0x0 -> Just (Rel Ne  a b)   -- NEQ
  0x1 -> Just (Rel Eq  a b)   -- EQ
  0x2 -> Just (Rel Gt  (sx a) (sx b))   -- GT  (signed)
  0x3 -> Just (Rel Ge  (sx a) (sx b))   -- GEQ
  0x4 -> Just (Rel Lt  (sx a) (sx b))   -- LT
  0x5 -> Just (Rel Le  (sx a) (sx b))   -- LEQ
  0x6 -> Just (Rel UGt a b)   -- HI  (unsigned >)
  0x7 -> Just (Rel UGe a b)   -- HIS/C (unsigned >=)
  0x8 -> Just (Rel ULt a b)   -- LO/NC (unsigned <)
  0x9 -> Just (Rel ULe a b)   -- LOS (unsigned <=)
  0xC -> Just (Rel Eq  tc (cnst 0))  -- NTC
  0xD -> Just (Rel Ne  tc (cnst 0))  -- TC
  _   -> Nothing              -- NOV/OV/NBIO/UNC: not modelled as data predicates
  where
    -- the operand as a signed value of the width, sign-extended to 64 bits
    sx :: Expr 'W32 -> Expr 'W64
    sx x = Sel (Rel Eq w (cnst 16)) (SExt (Trunc x :: Expr 'W16)) (SExt x)
