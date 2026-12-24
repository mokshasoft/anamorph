-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes of one function in the order Decompile.hs runs them (plan
-- 0.16, section 3, item 4: the pipeline theorem is of the code that runs).
-- The analyses' choices are inputs (each configuration, separation's):
-- untrusted, as each pass is proved for any. A pass that reads a return
-- through what is live runs where its input passes check (1) and the
-- register model's rows are well formed, else the blocks stay as they are
-- (`kept`). Each stage gives every version, as the width check reads them
-- all (Decompile.hs's oneWidth).
module Anamorph.Flow.Pipeline where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; dse)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Sep using (SepCfg; separate)
open import Anamorph.Flow.Fold using (FoldCfg; foldTemps)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds)

-- A pass, or the blocks as they are.
choose : Bool → (List Block → List Block) → List Block → List Block
choose True  pass bs = pass bs
choose False _    bs = bs
{-# COMPILE AGDA2HS choose #-}

-- A pass that reads a return through what is live: where the rows are
-- well formed (rowsOk) and its input passes check (1).
kept : Bool → LiveCfg → List String → (List Block → List Block) → List Block → List Block
kept rowsOk cfg rets pass bs = choose (rowsOk && retsKept cfg rets bs) pass bs
{-# COMPILE AGDA2HS kept #-}

-- The versions from dse in the machine's file to foldConds
-- (Decompile.hs's bsR, bsC, bsD1 to bsD5): dse with the machine's
-- configuration, separation, then in the variables' (flat) configuration
-- dse and foldTemps, and the passes on the control flow.
record MidCfg : Set where
  no-eta-equality
  constructor MkMidCfg
  field
    mcRowsOkR : Bool        -- ^ the machine's rows well formed
    mcRowsOkF : Bool        -- ^ the variables'
    mcLiveR   : LiveCfg     -- ^ the machine's configuration
    mcSep     : SepCfg      -- ^ separation's
    mcLiveF   : List Block → LiveCfg  -- ^ the variables', of separation's blocks
    mcFold    : List Block → FoldCfg  -- ^ foldTemps's (its liveness the variables')
    mcRets    : List String -- ^ the function's results
    mcEntry   : Integer
open MidCfg public
{-# COMPILE AGDA2HS MidCfg #-}

midFrom : MidCfg → List Block → List (List Block)
midFrom m bsR =
  let bsC  = separate (mcSep m) bsR
      lf   = mcLiveF m bsC
      bsD1 = kept (mcRowsOkF m) lf (mcRets m) (dse lf) bsC
      bsD2 = kept (mcRowsOkF m) lf (mcRets m) (foldTemps (mcFold m bsC)) bsD1
      bsD3 = constBranches (mcEntry m) bsD2
      bsD4 = threadJumps (mcEntry m) bsD3
      bsD5 = foldConds (mcEntry m) bsD4
  in bsR ∷ bsC ∷ bsD1 ∷ bsD2 ∷ bsD3 ∷ bsD4 ∷ bsD5 ∷ []
{-# COMPILE AGDA2HS midFrom #-}

midVersions : MidCfg → List Block → List (List Block)
midVersions m bs2 = midFrom m (kept (mcRowsOkR m) (mcLiveR m) (mcRets m) (dse (mcLiveR m)) bs2)
{-# COMPILE AGDA2HS midVersions #-}
