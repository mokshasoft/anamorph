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
  ) where

import           Disasm.IR.Typed
  ( Expr(Logic, Not, Rel, Sel, SExt, Trunc)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne)
  , W(W1, W16, W32, W64, W8)
  , cnst
  )

isUnconditional :: Integer -> Bool
isUnconditional c = c == 0xF

-- | The operands are held zero-extended to 32 bits ("Disasm.ISA.C28x.Regs"),
-- so EQ and NEQ compare them as they are; the signed codes compare them as
-- signed values of the compare's width, @w@ (16 or 32).
condExpr :: Integer       -- ^ COND code
         -> Expr 'W8      -- ^ compare width in bits (16 or 32)
         -> Expr 'W32     -- ^ compare lhs
         -> Expr 'W32     -- ^ compare rhs
         -> Expr 'W1      -- ^ carry
         -> Expr 'W1      -- ^ tc flag (for TC/NTC)
         -> Maybe (Expr 'W1)
condExpr code w a b c tc = case code of
  0x0 -> Just (Rel Ne  a b)   -- NEQ
  0x1 -> Just (Rel Eq  a b)   -- EQ
  0x2 -> Just (Rel Gt  (sx a) (sx b))   -- GT  (signed)
  0x3 -> Just (Rel Ge  (sx a) (sx b))   -- GEQ
  0x4 -> Just (Rel Lt  (sx a) (sx b))   -- LT
  0x5 -> Just (Rel Le  (sx a) (sx b))   -- LEQ
  0x6 -> Just (Logic LAnd c (Rel Ne a b))        -- HI:    C = 1 and Z = 0
  0x7 -> Just c                                  -- HIS/C: C = 1
  0x8 -> Just (Not c)                            -- LO/NC: C = 0
  0x9 -> Just (Logic LOr (Not c) (Rel Eq a b))   -- LOS:   C = 0 or Z = 1
  0xC -> Just (Rel Eq  tc (cnst 0))  -- NTC
  0xD -> Just (Rel Ne  tc (cnst 0))  -- TC
  _   -> Nothing              -- NOV/OV/NBIO/UNC: not modelled as data predicates
  where
    -- the operand as a signed value of the width, sign-extended to 64 bits
    sx :: Expr 'W32 -> Expr 'W64
    sx x = Sel (Rel Eq w (cnst 16)) (SExt (Trunc x :: Expr 'W16)) (SExt x)
