-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Expr, whose COMPILE pragmas --safe
-- refuses; formal/check.sh refuses what --safe would instead.)
--
-- What the value proofs of the simplifier take of a machine's floats,
-- beyond Machine: IEEE 754's comparisons (TRUSTED.md). A rule that drops
-- the checks for NaNs (x == x) before a comparison of floats stands on
-- them; Disasm.IR.Float compares with Haskell's Float and Double, which
-- keep them.
module Anamorph.IR.Simplify.Value.Laws where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Bool.Base using (true; false)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; ∃)

open import Anamorph.IR.Expr using (FEq)
open import Anamorph.IR.Eval using (Machine)

record FloatLaws (M : Machine) : Set where
  field
    -- A NaN (not equal to itself) compares false with anything, on
    -- either side.
    nan-F : ∀ o w x y → Machine.fpRel M FEq w x x ≡ just false →
            Machine.fpRel M o w x y ≡ just false × Machine.fpRel M o w y x ≡ just false
    -- What compares true is no NaN.
    nan-T : ∀ o w x y → Machine.fpRel M o w x y ≡ just true →
            Machine.fpRel M FEq w x x ≡ just true × Machine.fpRel M FEq w y y ≡ just true
    -- Floats of 32 and of 64 bits always compare.
    rel-32 : ∀ o x y → ∃ λ b → Machine.fpRel M o 32 x y ≡ just b
    rel-64 : ∀ o x y → ∃ λ b → Machine.fpRel M o 64 x y ≡ just b
