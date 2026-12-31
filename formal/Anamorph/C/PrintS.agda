-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The statement printer (plan 0.16, section 4, C6c, step 3): an IR
-- statement as a C statement (Anamorph.C.Stmt), its values by the formal
-- printer (Anamorph.C.PrintE). Print.hs's choices that only refuse (the
-- target's types, the variables a value reads) stay there; what this
-- prints is proved in Anamorph.C.PrintS.Sound and .Assign. First, the
-- assignments.
module Anamorph.C.PrintS where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.Prim using (eqI; ltI)
open import Anamorph.IR.Expr
open import Anamorph.C.Syntax
open import Anamorph.C.Stmt
open import Anamorph.C.PrintE using (P; PCfg; prE; prP; pe; exactP; pib; wB; wBits)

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

-- v = p; of a variable declared a pointer: PrintE's pointer form.
prSetP : PCfg → String → Expr → Maybe CS
prSetP c r e = prP c r e >>= λ p → Just (SSetP r p)
{-# COMPILE AGDA2HS prSetP #-}

-- set(v); a control register of vw bits set by its setter f.
prSetter : PCfg → Integer → String → String → Expr → Maybe CS
prSetter c vw r f e = prE c e >>= λ p → setVal (pib c) vw (wB e) p >>= λ ce → Just (SSetter r f ce)
{-# COMPILE AGDA2HS prSetter #-}

-- (what a load prints that is a place: a store's lvalue)
isPlace : CE → Bool
isPlace (ELoad _ _)           = True
isPlace (EGlob _ _)           = True
isPlace (EPAt _ _ _ _ _)      = True
isPlace (EIx _ _ _ _ _ _ _)   = True
isPlace (EPIx _ _ _ _ _)      = True
isPlace (ELit _ _)            = False
isPlace (EVar _ _)            = False
isPlace (EPVar _ _)           = False
isPlace (EUnk _ _)            = False
isPlace (ECast _ _)           = False
isPlace (EBin _ _ _)          = False
isPlace (EUn _ _)             = False
isPlace (ESel _ _ _)          = False
{-# COMPILE AGDA2HS isPlace #-}

-- *a = v; a store of w bits at a: to the place PrintE prints for a load
-- of w bits from a, the value as setVal gives it to a place of w bits.
prStore : PCfg → W → Expr → Expr → Maybe CS
prStore c w a e =
  prE c (MemE w a) >>= λ pl →
    if isPlace (pe pl)
    then (prE c e >>= λ p → setVal (pib c) (wBits w) (wB e) p >>= λ ce → Just (SStore (pe pl) ce))
    else Nothing
{-# COMPILE AGDA2HS prStore #-}
