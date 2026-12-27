-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's step 3a's types (plan 0.16; core/Disasm/Decompile/Frame.hs):
-- a region of the frame, and Frame.hs's lists, of no memory cell. Apart
-- from Anamorph.Flow.Frame.Slots, which is of the cell (its module
-- parameter), as agda2hs compiles a type of no module's parameters only.
module Anamorph.Flow.Frame.Slots.Types where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- A region of the frame that is a variable: sp0 + rgOff (in cells), rgW
-- wide.
record Region : Set where
  no-eta-equality
  constructor MkRegion
  field
    rgOff  : Integer
    rgW    : W
    rgName : String
open Region public
{-# COMPILE AGDA2HS Region #-}

rgVar : Region → Reg
rgVar g = MkReg (rgName g) (rgW g)
{-# COMPILE AGDA2HS rgVar #-}

-- The slots a call's callee reads, by its target, convention and depth:
-- each at sp0 plus an offset of the caller's, and the argument register
-- it is given as (step 3c; Frame.hs's, Link checks them against the
-- callee's reads).
StkOf : Set
StkOf = Expr → Conv → Integer → List (Integer × Reg)
{-# COMPILE AGDA2HS StkOf #-}

-- Frame.hs's three lists (step 3c): a call's slot arguments; the slots a
-- call's callee leaves results in, at the caller's offsets, and the
-- result register each is (a hand written helper's, the C28x's); the
-- slots this function leaves results in, each a return's value.
record FrameIO : Set where
  no-eta-equality
  constructor MkFrameIO
  field
    fiStk    : StkOf
    fiGot    : StkOf
    fiLeaves : List (Integer × Reg)
    -- the regions dead at each block's start (named): a call's slots
    -- overlap them, and nothing reads them till a store of the whole
    fiDead   : List (Integer × List String)
    -- its own slots, its callers': the stack arguments it reads and the
    -- results it leaves there (offsets from sp0, widths)
    fiOwn    : List (Integer × W)
open FrameIO public
{-# COMPILE AGDA2HS FrameIO #-}

-- A function of the program (step 3's link): its entry, its blocks, and
-- its regions and lists if it is of (1), none if of (2) (Slots' progSlotsOk).
ProgFn : Set
ProgFn = Integer × (List Block × Maybe (List Region × FrameIO))
{-# COMPILE AGDA2HS ProgFn #-}
