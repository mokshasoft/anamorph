-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes of one function in the order Decompile.hs runs them (the
-- pipeline theorem is of the code that runs).
-- The analyses' choices are inputs (each configuration, separation's):
-- untrusted, as each pass is proved for any. A pass that reads a return
-- through what is live runs where its input passes check (1) and the
-- register model's rows are well formed, else the blocks stay as they are
-- (`kept`). Each stage gives every version, as the width check reads them
-- all (Decompile.hs's oneWidth).
module Anamorph.Flow.Pipeline where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Stmt
open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Sep using (SepCfg; separate)
open import Anamorph.Flow.Fold using (FoldCfg; foldTemps)
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds; pruneUnreachable)
open import Anamorph.IR.Expr using (Expr)
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim using (eqI)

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
-- (Decompile.hs's bsR, bsC, bsT, bsD1 to bsD5): dse with the machine's
-- configuration, separation, then in the variables' (flat) configuration
-- what is needed of no bit taken out (trimBits: before dse, which drops what
-- that leaves unread and says which results of a call are used, and before
-- foldTemps puts one expression in another), dse and foldTemps, and the
-- passes on the control flow.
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
open MidCfg public
{-# COMPILE AGDA2HS MidCfg #-}

-- The passes the pipeline runs: the code's (`realPasses`), or any, as the
-- pipeline theorem has them, which is of the real ones by their equality
-- to them (so a proof of it never unfolds a pass of symbolic blocks).
record Passes : Set where
  no-eta-equality
  constructor MkPasses
  field
    psDse    : LiveCfg → List Block → List Block
    psSep    : SepCfg → List Block → List Block
    psFold   : FoldCfg → List Block → List Block
    psConst  : Integer → List Block → List Block
    psThread : Integer → List Block → List Block
    psConds  : Integer → List Block → List Block
    psCases  : LiveCfg → List Block → Integer → Expr → Cases → Maybe (List Block)
    psPrune  : Integer → List Block → List Block
    psWebs   : WebCfg → List Block → Maybe (List Block)
    psBound  : LiveCfg → Integer → AddrMap (List Integer) → List Block → List Block
    psTrim   : LiveCfg → List Block → List Block
open Passes public
{-# COMPILE AGDA2HS Passes #-}

realPasses : Passes
realPasses = MkPasses dse separate foldTemps constBranches threadJumps foldConds casesStep pruneUnreachable webs boundStep trimBits
{-# COMPILE AGDA2HS realPasses #-}

-- (Each version is an argument of the function that makes the next: agda2hs
-- writes a `let` out at each of its uses, and each version would be made
-- again for every later one.)
fromD4 : Passes → Integer → List Block → List (List Block)
fromD4 ps entry bsD4 = bsD4 ∷ psConds ps entry bsD4 ∷ []
{-# COMPILE AGDA2HS fromD4 #-}

fromD3 : Passes → Integer → List Block → List (List Block)
fromD3 ps entry bsD3 = bsD3 ∷ fromD4 ps entry (psThread ps entry bsD3)
{-# COMPILE AGDA2HS fromD3 #-}

fromD2 : Passes → Integer → List Block → List (List Block)
fromD2 ps entry bsD2 = bsD2 ∷ fromD3 ps entry (psConst ps entry bsD2)
{-# COMPILE AGDA2HS fromD2 #-}

fromD1 : Passes → MidCfg → List String → Integer → List Block → LiveCfg → List Block → List (List Block)
fromD1 ps m rets entry bsC lf bsD1 = bsD1 ∷ fromD2 ps entry (kept (mcRowsOkF m) lf rets (psFold ps (mcFold m bsC)) bsD1)
{-# COMPILE AGDA2HS fromD1 #-}

fromT : Passes → MidCfg → List String → Integer → List Block → LiveCfg → List Block → List (List Block)
fromT ps m rets entry bsC lf bsT = bsT ∷ fromD1 ps m rets entry bsC lf (kept (mcRowsOkF m) lf rets (psDse ps lf) bsT)
{-# COMPILE AGDA2HS fromT #-}

fromLf : Passes → MidCfg → List String → Integer → List Block → LiveCfg → List (List Block)
fromLf ps m rets entry bsC lf = fromT ps m rets entry bsC lf (kept (mcRowsOkF m) lf rets (psTrim ps lf) bsC)
{-# COMPILE AGDA2HS fromLf #-}

fromC : Passes → MidCfg → List String → Integer → List Block → List (List Block)
fromC ps m rets entry bsC = bsC ∷ fromLf ps m rets entry bsC (mcLiveF m bsC)
{-# COMPILE AGDA2HS fromC #-}

midFromWith : Passes → MidCfg → List String → Integer → List Block → List (List Block)
midFromWith ps m rets entry bsR = bsR ∷ fromC ps m rets entry (psSep ps (mcSep m) bsR)
{-# COMPILE AGDA2HS midFromWith #-}

midVersionsWith : Passes → MidCfg → List String → Integer → List Block → List (List Block)
midVersionsWith ps m rets entry bs2 = midFromWith ps m rets entry (kept (mcRowsOkR m) (mcLiveR m) rets (psDse ps (mcLiveR m)) bs2)
{-# COMPILE AGDA2HS midVersionsWith #-}

midVersions : MidCfg → List String → Integer → List Block → List (List Block)
midVersions = midVersionsWith realPasses
{-# COMPILE AGDA2HS midVersions #-}

-- ---------------------------------------------------------------------------
-- casesFromTests's driver (Cases.hs's loop): at each
-- block, in order, where the analysis finds a switch to look for (`pick`,
-- of what it knows of the blocks, `look`: an input, untrusted), the
-- step, where its input passes the guard (the rows well formed and check
-- (1)) and casesStep finds the switch, then the blocks the entry no longer
-- reaches dropped. What the analysis knows is made again only of new blocks.

guardM : Bool → Maybe (List Block) → Maybe (List Block)
guardM True  m = m
guardM False _ = Nothing
{-# COMPILE AGDA2HS guardM #-}

pruneM : Passes → Integer → Maybe (List Block) → Maybe (List Block)
pruneM _  _     Nothing   = Nothing
pruneM ps entry (Just us) = Just (psPrune ps entry us)
{-# COMPILE AGDA2HS pruneM #-}

-- Every target of the switch the analysis picks is one the blocks name,
-- or the entry: the step names none of its own (a tail call's, Sem.Tails).
anyB : {a : Set} → (a → Bool) → List a → Bool
anyB _ []       = False
anyB p (x ∷ xs) = p x || anyB p xs
{-# COMPILE AGDA2HS anyB #-}

allB : {a : Set} → (a → Bool) → List a → Bool
allB _ []       = True
allB p (x ∷ xs) = p x && allB p xs
{-# COMPILE AGDA2HS allB #-}

knownT : Integer → List Block → Cases → Bool
knownT entry bs cs = allB (λ t → eqI t entry || anyB (λ b → anyB (eqI t) (succsOf (bTerm b))) bs) (caseTargets cs)
{-# COMPILE AGDA2HS knownT #-}

stepAt : Passes → Bool → LiveCfg → List String → Integer → Integer → Maybe (Expr × Cases) → List Block → Maybe (List Block)
stepAt _  _  _   _    _     _ Nothing         _  = Nothing
stepAt ps ok cfg rets entry a (Just (x , cs)) bs =
  guardM (ok && retsKept cfg rets bs && knownT entry bs cs) (pruneM ps entry (psCases ps cfg bs a x cs))
{-# COMPILE AGDA2HS stepAt #-}

mutual
  casesLoop : {l : Set} → Passes → (List Block → l) → (l → Integer → Maybe (Expr × Cases)) → Bool → LiveCfg → List String → Integer
            → List Integer → List Block → l → List Block
  casesLoop _  _    _    _  _   _    _     []         bs _  = bs
  casesLoop ps look pick ok cfg rets entry (a ∷ rest) bs st =
    casesNext ps look pick ok cfg rets entry rest bs st (stepAt ps ok cfg rets entry a (pick st a) bs)

  casesNext : {l : Set} → Passes → (List Block → l) → (l → Integer → Maybe (Expr × Cases)) → Bool → LiveCfg → List String → Integer
            → List Integer → List Block → l → Maybe (List Block) → List Block
  casesNext ps look pick ok cfg rets entry rest bs st Nothing    = casesLoop ps look pick ok cfg rets entry rest bs st
  casesNext ps look pick ok cfg rets entry rest _  _  (Just bs') = casesLoop ps look pick ok cfg rets entry rest bs' (look bs')
{-# COMPILE AGDA2HS casesLoop #-}
{-# COMPILE AGDA2HS casesNext #-}

casesFrom : {l : Set} → Passes → (List Block → l) → (l → Integer → Maybe (Expr × Cases)) → Bool → LiveCfg → List String → Integer
          → List Block → List Block
casesFrom ps look pick ok cfg rets entry bs = casesLoop ps look pick ok cfg rets entry (map bStart bs) bs (look bs)
{-# COMPILE AGDA2HS casesFrom #-}

-- The versions after foldConds: casesFromTests's, then dse's, in the
-- variables' configuration of separation's blocks (Decompile.hs's bsD6, bsD).
fromD6 : Passes → Bool → LiveCfg → List String → List Block → List (List Block)
fromD6 ps ok lf rets bsD6 = bsD6 ∷ kept ok lf rets (psDse ps lf) bsD6 ∷ []
{-# COMPILE AGDA2HS fromD6 #-}

tailVersionsWith : {l : Set} → Passes → (List Block → l) → (l → Integer → Maybe (Expr × Cases)) → Bool → LiveCfg → List String → Integer
                 → List Block → List (List Block)
tailVersionsWith ps look pick ok lf rets entry bsD5 = fromD6 ps ok lf rets (casesFrom ps look pick ok lf rets entry bsD5)
{-# COMPILE AGDA2HS tailVersionsWith #-}

tailVersions : {l : Set} → (List Block → l) → (l → Integer → Maybe (Expr × Cases)) → Bool → LiveCfg → List String → Integer
             → List Block → List (List Block)
tailVersions = tailVersionsWith realPasses
{-# COMPILE AGDA2HS tailVersions #-}

-- ---------------------------------------------------------------------------
-- splitPointers (Webs.hs): its webs, by the analysis's configuration (an
-- input, untrusted), where its input passes the guard; whether it did is
-- seen (the analysis's pointers are of its webs only then).

websTryWith : Passes → Bool → LiveCfg → List String → WebCfg → List Block → Maybe (List Block)
websTryWith ps ok lf rets wc bs = guardM (ok && retsKept lf rets bs) (psWebs ps wc bs)
{-# COMPILE AGDA2HS websTryWith #-}

websTry : Bool → LiveCfg → List String → WebCfg → List Block → Maybe (List Block)
websTry = websTryWith realPasses
{-# COMPILE AGDA2HS websTry #-}

-- The blocks a step gave, or the blocks as they were.
orKeep : List Block → Maybe (List Block) → List Block
orKeep bs Nothing   = bs
orKeep _  (Just us) = us
{-# COMPILE AGDA2HS orKeep #-}

-- ---------------------------------------------------------------------------
-- Before dse: the cases of a jump table no path takes dropped (Tables.hs's
-- boundSwitches, what each switch keeps the analysis's, an input), then
-- the blocks no longer reached.

preWith : Passes → LiveCfg → Integer → AddrMap (List Integer) → List Block → List Block
preWith ps lf entry keep bs = psPrune ps entry (psBound ps lf entry keep bs)
{-# COMPILE AGDA2HS preWith #-}

preVersion : LiveCfg → Integer → AddrMap (List Integer) → List Block → List Block
preVersion = preWith realPasses
{-# COMPILE AGDA2HS preVersion #-}
