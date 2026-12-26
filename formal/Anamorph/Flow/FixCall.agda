-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A call's arguments, by its target's signature (plan 0.16, section 3,
-- item 4, decided 2026-12-24). A target that has a signature is given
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

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- A stack argument, or the callee's depth: given as annotated.
isSlot : String → Bool
isSlot n = n == "@sp" || take 4 n == "stk."
{-# COMPILE AGDA2HS isSlot #-}

-- A slot argument's offset from the callee's entry stack pointer, from its
-- name (`stk.<hex>`, `stk.m<hex>` below it: Frame.hs's `stackArg` of
-- `slotName`, the convention's naming); the program's call rule reads it
-- (Sem.Prog's slotOffOf is this).
hexDigit : Char → Maybe Integer
hexDigit '0' = Just 0
hexDigit '1' = Just 1
hexDigit '2' = Just 2
hexDigit '3' = Just 3
hexDigit '4' = Just 4
hexDigit '5' = Just 5
hexDigit '6' = Just 6
hexDigit '7' = Just 7
hexDigit '8' = Just 8
hexDigit '9' = Just 9
hexDigit 'a' = Just 10
hexDigit 'b' = Just 11
hexDigit 'c' = Just 12
hexDigit 'd' = Just 13
hexDigit 'e' = Just 14
hexDigit 'f' = Just 15
hexDigit _   = Nothing
{-# COMPILE AGDA2HS hexDigit #-}

hexNum : Integer → List Char → Maybe Integer
hexNum acc []       = Just acc
hexNum acc (c ∷ cs) = maybe Nothing (λ d → hexNum (acc * 16 + d) cs) (hexDigit c)
{-# COMPILE AGDA2HS hexNum #-}

-- the offset after the prefix
offOf : List Char → Maybe Integer
offOf ('m' ∷ d ∷ ds) = maybe Nothing (λ n → Just (negate n)) (hexNum 0 (d ∷ ds))
offOf (d ∷ ds)       = hexNum 0 (d ∷ ds)
offOf []             = Nothing
{-# COMPILE AGDA2HS offOf #-}

-- (the prefix tested as isSlot tests it: a name with an offset is a slot's)
nameOff : String → Maybe Integer
nameOff n = if take 4 n == "stk." then offOf (drop 4 n) else Nothing
{-# COMPILE AGDA2HS nameOff #-}

-- The same register: the name and the width.
sameReg : Reg → Reg → Bool
sameReg r s = regName r == regName s && eqW (regW r) (regW s)
{-# COMPILE AGDA2HS sameReg #-}

-- A signature's parameters: its registers (no slot).
params : List Reg → List Reg
params ps = filter (λ p → not (isSlot (regName p))) ps
{-# COMPILE AGDA2HS params #-}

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

-- Each target's parameters, where it has a signature (a list of pairs:
-- the first of a key is its).
Sigs : Set
Sigs = List (Integer × List Reg)
{-# COMPILE AGDA2HS Sigs #-}

sigLookup : Integer → Sigs → Maybe (List Reg)
sigLookup _ []             = Nothing
sigLookup k ((j , v) ∷ rest) = if k == j then Just v else sigLookup k rest
{-# COMPILE AGDA2HS sigLookup #-}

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
