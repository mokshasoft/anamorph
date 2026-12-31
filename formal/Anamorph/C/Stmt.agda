-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The C statements of a printed function (plan 0.16, section 4, C6c, step
-- 1): what Print.hs prints for an IR statement, its values the formal
-- printer's (Anamorph.C.PrintE). Disasm.Decompile.CText gives the text. A
-- value's text is trusted where TRUSTED.md names it (a float's, the float
-- printer's; a symbol's address), as are the statements not yet here
-- (calls, intrinsics, comments): `SText`.
module Anamorph.C.Stmt where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.C.Syntax

data CS : Set where
  -- v = e;
  SSet    : String → CE → CS
  -- v = p; (a pointer variable, of a pointer expression)
  SSetP   : String → PE → CS
  -- place = e; (the place an lvalue PrintE prints: a load's, a global, an
  -- element, a field)
  SStore  : CE → CE → CS
  -- set(e); (a control register, by its setter as the CPU's model names
  -- it: the register, the setter)
  SSetter : String → String → CE → CS
  -- v = t; and place = t; of a value's trusted text
  SSetT   : String → String → CS
  SStoreT : CE → String → CS
  -- a statement's text, trusted
  SText   : String → CS
{-# COMPILE AGDA2HS CS #-}
