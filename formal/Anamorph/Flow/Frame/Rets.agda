-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's first step (plan 0.16, section 3, "framePass into the
-- chain"): each return given the function's results, each its own
-- register (`ret [r0=r0]`), before what it gives already (the results it
-- leaves in stack slots). The passes after it read a return's arguments
-- (dse keeps what a return gives: Pipeline's `kept`). Written with its
-- own value, a register is as it was, where the register is the
-- configuration's of its name (it fits) and nothing written after it, at
-- the same return, overlaps it (`annOk`); Rets/Link.agda proves it.
module Anamorph.Flow.Frame.Rets where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcOverlaps)
open import Anamorph.Flow.FixCall using (sameReg)

-- A register given its own value.
selfArg : Reg → Arg
selfArg r = MkArg r (RegE r)
{-# COMPILE AGDA2HS selfArg #-}

retTerm : List Reg → Term → Term
retTerm rs (TRet xs)      = TRet (map selfArg rs ++ xs)
retTerm _  (TFall n)      = TFall n
retTerm _  (TGoto g)      = TGoto g
retTerm _  (TIf c g n)    = TIf c g n
retTerm _  (TSwitch e cs) = TSwitch e cs
retTerm _  TEnd           = TEnd
{-# COMPILE AGDA2HS retTerm #-}

retBlock : List Reg → Block → Block
retBlock rs b = MkBlock (bStart b) (bStmts b) (retTerm rs (bTerm b))
{-# COMPILE AGDA2HS retBlock #-}

-- The configuration's register of its name.
ownReg : LiveCfg → Reg → Bool
ownReg cfg r = maybe False (sameReg r) (lcRegAt cfg (regName r))
{-# COMPILE AGDA2HS ownReg #-}

-- No result overlapped by a register a return gives already.
apartFrom : LiveCfg → List Reg → Reg → Bool
apartFrom cfg rs g = all (λ r → not (elem (regName r) (lcOverlaps cfg (regName g)))) rs
{-# COMPILE AGDA2HS apartFrom #-}

termApart : LiveCfg → List Reg → Term → Bool
termApart cfg rs (TRet xs)      = all (apartFrom cfg rs) (map argReg xs)
termApart _   _  (TFall _)      = True
termApart _   _  (TGoto _)      = True
termApart _   _  (TIf _ _ _)    = True
termApart _   _  (TSwitch _ _)  = True
termApart _   _  TEnd           = True
{-# COMPILE AGDA2HS termApart #-}

annOk : LiveCfg → List Reg → List Block → Bool
annOk cfg rs bs = all (ownReg cfg) rs && all (λ b → termApart cfg rs (bTerm b)) bs
{-# COMPILE AGDA2HS annOk #-}

annWith : Bool → List Reg → List Block → List Block
annWith True  rs bs = map (retBlock rs) bs
annWith False _  bs = bs
{-# COMPILE AGDA2HS annWith #-}

-- The step: the returns given the results, where the check holds.
retsAnn : LiveCfg → List Reg → List Block → List Block
retsAnn cfg rs bs = annWith (annOk cfg rs bs) rs bs
{-# COMPILE AGDA2HS retsAnn #-}
