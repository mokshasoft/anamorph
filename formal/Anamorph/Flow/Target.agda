-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- What a run of a program depends on of its target and its program, as the
-- meaning (Flow.Sem) and the passes both read it: the registers and how
-- they overlap, the calling convention, the signatures, how a stack slot is
-- named, and a function's blocks by their address. No pass's code.
module Anamorph.Flow.Target where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (mapMaybe)

open import Anamorph.IR.EvalI using (MachineI; bitsI)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (addI)
open import Anamorph.Prim.Names

-- ---------------------------------------------------------------------------
-- The stack's slots, by name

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

-- ---------------------------------------------------------------------------
-- Signatures

-- The same register: the name and the width.
sameReg : Reg → Reg → Bool
sameReg r s = regName r == regName s && eqW (regW r) (regW s)
{-# COMPILE AGDA2HS sameReg #-}

-- A signature's parameters: its registers (no slot).
params : List Reg → List Reg
params ps = filter (λ p → not (isSlot (regName p))) ps
{-# COMPILE AGDA2HS params #-}

-- Each target's parameters, where it has a signature (a list of pairs:
-- the first of a key is its).
Sigs : Set
Sigs = List (Integer × List Reg)
{-# COMPILE AGDA2HS Sigs #-}

sigLookup : Integer → Sigs → Maybe (List Reg)
sigLookup _ []             = Nothing
sigLookup k ((j , v) ∷ rest) = if k == j then Just v else sigLookup k rest
{-# COMPILE AGDA2HS sigLookup #-}

-- ---------------------------------------------------------------------------
-- The registers and the convention (a pass's own choices among them:
-- lcDrop, lcMachine)

record LiveCfg : Set where
  no-eta-equality
  constructor MkLiveCfg
  field
    lcOverlaps : String → List String   -- ^ rmOverlaps
    lcParts    : String → List String   -- ^ rmParts: what writing it wholly overwrites
    lcSplit    : String → List String   -- ^ rmSplit: the parts that exactly make it up
    lcRows     : List String            -- ^ the wholes of the views, in order
    lcRegAt    : String → Maybe Reg     -- ^ rmRegs
    lcIO       : String → Bool          -- ^ rmIO: a control register
    lcIoRead   : Expr → Bool            -- ^ ioRead of the expression lowered
    lcDrop     : Reg → Expr → Bool      -- ^ a dead write the pass may drop (framePass: frame addresses only)
    lcClobbers : Conv → List String     -- ^ callClobbers
    lcAll      : NameSet                -- ^ "everything": unknown code reads this
    lcAtRet    : List Arg → NameSet     -- ^ live at a return
    lcCallRd   : Expr → NameSet         -- ^ more a call to this target reads
    lcSigs     : Sigs     -- ^ each target's parameters, where it has a signature
    lcResults  : Expr → NameSet → List Reg  -- ^ results of a call used afterwards
    lcMachine  : MachineI               -- ^ the simplifier's
open LiveCfg public
{-# COMPILE AGDA2HS LiveCfg #-}

-- The parts that make up a register, each with its lowest bit.
partRegs : LiveCfg → Reg → List Reg
partRegs cfg r = mapMaybe (lcRegAt cfg) (lcSplit cfg (regName r))
{-# COMPILE AGDA2HS partRegs #-}

partsAt : LiveCfg → Reg → List (Integer × Reg)
partsAt cfg r = zip (scanl addI 0 (map (λ p → bitsI (regW p)) (partRegs cfg r))) (partRegs cfg r)
{-# COMPILE AGDA2HS partsAt #-}

-- ---------------------------------------------------------------------------
-- A function's blocks by their address

byAddr : List Block → AddrMap Block
byAddr bs = fromListM (map (λ b → (bStart b , b)) bs)
{-# COMPILE AGDA2HS byAddr #-}
