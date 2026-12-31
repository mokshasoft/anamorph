-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The statement printer (plan 0.16, section 4, C6c, step 3): an IR
-- statement as a C statement (Anamorph.C.Stmt), its values by the formal
-- printer (Anamorph.C.PrintE). Print.hs's choices that only refuse (the
-- target's types, the variables a value reads) stay there; what this
-- prints is proved in Anamorph.C.PrintS.Sound. First, the assignment.
module Anamorph.C.PrintS where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.Prim using (eqI; ltI)
open import Anamorph.IR.Expr
open import Anamorph.C.Syntax
open import Anamorph.C.Stmt
open import Anamorph.C.PrintE using (P; PCfg; prE; pe; exactP; pib; wB)

-- The value given to a variable of vw bits, of a value of w bits: PrintE's
-- where they are as wide (the variable keeps its low bits); exactly the
-- value where the variable is wider (Print.hs's `value`); none where it
-- is narrower.
setVal : Integer → Integer → Integer → P → Maybe CE
setVal ib vw w p = if eqI w vw then Just (pe p) else (if ltI w vw then Just (pe (exactP ib w p)) else Nothing)
{-# COMPILE AGDA2HS setVal #-}

-- v = e; of a variable of vw bits.
prSet : PCfg → Integer → String → Expr → Maybe CS
prSet c vw r e = prE c e >>= λ p → setVal (pib c) vw (wB e) p >>= λ ce → Just (SSet r ce)
{-# COMPILE AGDA2HS prSet #-}
