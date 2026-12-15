-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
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

import Disasm.IR

-- | 'True' for UNC (1111): the caller should emit an unconditional jump.
isUnconditional :: Integer -> Bool
isUnconditional c = c == 0xF

-- | Build the branch predicate for a COND code, given the last compare's
-- operands and the bit-test flag expression. 'Nothing' for UNC.
condExpr :: Integer   -- ^ COND code
         -> Expr       -- ^ compare width in bits (16 or 32), for signed codes
         -> Expr       -- ^ compare lhs
         -> Expr       -- ^ compare rhs
         -> Expr       -- ^ tc flag (for TC/NTC)
         -> Maybe Expr
condExpr code w a b tc = case code of
  0x0 -> Just (Bin Ne  a b)   -- NEQ
  0x1 -> Just (Bin Eq  a b)   -- EQ
  0x2 -> Just (Bin Gt  (sx a) (sx b))   -- GT  (signed)
  0x3 -> Just (Bin Ge  (sx a) (sx b))   -- GEQ
  0x4 -> Just (Bin Lt  (sx a) (sx b))   -- LT
  0x5 -> Just (Bin Le  (sx a) (sx b))   -- LEQ
  0x6 -> Just (Bin UGt a b)   -- HI  (unsigned >)
  0x7 -> Just (Bin UGe a b)   -- HIS/C (unsigned >=)
  0x8 -> Just (Bin ULt a b)   -- LO/NC (unsigned <)
  0x9 -> Just (Bin ULe a b)   -- LOS (unsigned <=)
  0xC -> Just (Bin Eq  tc (Const 0))  -- NTC
  0xD -> Just (Bin Ne  tc (Const 0))  -- TC
  _   -> Nothing              -- NOV/OV/NBIO/UNC: not modelled as data predicates
  where
    -- signed codes compare the operands as signed values of the width
    sx x = Sel (Bin Eq w (Const 16)) (Un SExt16 x) (Un SExt32 x)
