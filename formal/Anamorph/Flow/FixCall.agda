-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A call's arguments, by its target's signature.
-- A target that has a signature is given
-- each parameter, in the signature's order: the annotated argument's
-- value where the call has one of that register, else the register's at
-- the call; and the stack arguments (`stk.`, `@sp`) as annotated
-- (`callRegs`, `callVals`: the call rule, Flow.Sem). fixCall
-- (`fixStmt`) writes that into the annotation of a call whose target is
-- a constant, so its meaning is the same and the printed call passes
-- what the callee reads.
module Anamorph.Flow.FixCall where

open import Haskell.Prelude hiding (Eq)
open import Anamorph.IR.EvalI using (bitsI; mod2I)

open import Anamorph.Flow.Target using (Sigs; isSlot; params; sameReg; sigLookup)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- What the call gives a parameter: the annotated argument of its
-- register, else the register.
argFor : Reg → List Arg → Arg
argFor p []       = MkArg p (RegE p)
argFor p (a ∷ rest) = if sameReg (argReg a) p then MkArg p (argVal a) else argFor p rest
{-# COMPILE AGDA2HS argFor #-}

-- The annotation by the signature: each parameter, then the slots.
fixArgs : List Reg → List Arg → List Arg
fixArgs ps args = map (λ p → argFor p args) (params ps) ++ filter (λ a → isSlot (regName (argReg a))) args
{-# COMPILE AGDA2HS fixArgs #-}

-- An annotation that names only parameters, as many: left as it is.
needsFix : List Reg → List Arg → Bool
needsFix ps args =
  not (all (λ a → elem (regName (argReg a)) (map regName (params ps))) args && length (params ps) == length args)
{-# COMPILE AGDA2HS needsFix #-}

-- The signature of a constant target, at its value.
sigOfConst : Sigs → W → Integer → Maybe (List Reg)
sigOfConst sigs w g = sigLookup (mod2I (bitsI w) g) sigs
{-# COMPILE AGDA2HS sigOfConst #-}

-- The parameters a call gives that its annotation does not (each its
-- register at the call): of a constant target, those of its signature the
-- annotation lacks; of any other, every signature's.
missingRegs : List Reg → List Arg → List Reg
missingRegs ps args = filter (λ p → not (any (λ a → sameReg (argReg a) p) args)) (params ps)
{-# COMPILE AGDA2HS missingRegs #-}

paramRegsRd : Sigs → Expr → List Arg → List Reg
paramRegsRd sigs (Const w g) args = maybe [] (λ ps → missingRegs ps args) (sigOfConst sigs w g)
paramRegsRd sigs _           args = concatMap (λ kv → missingRegs (snd kv) args) sigs
{-# COMPILE AGDA2HS paramRegsRd #-}

fixStmt : Sigs → Stmt → Stmt
fixStmt sigs (Call (Const w g) c args rs) =
  maybe (Call (Const w g) c args rs)
           (λ ps → if needsFix ps args then Call (Const w g) c (fixArgs ps args) rs else Call (Const w g) c args rs)
           (sigOfConst sigs w g)
fixStmt _ s = s
{-# COMPILE AGDA2HS fixStmt #-}

fixBlocks : Sigs → List Block → List Block
fixBlocks sigs bs = map (λ b → MkBlock (bStart b) (map (fixStmt sigs) (bStmts b)) (bTerm b)) bs
{-# COMPILE AGDA2HS fixBlocks #-}
