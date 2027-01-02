-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The versions of a function that the pipeline makes (Pipeline.Sound's
-- theorem, Pipeline.Tails's targets), by the configurations of its entry.
module Anamorph.Flow.Pipeline.Versions where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Fold using (FoldCfg)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Pipeline
open import Anamorph.Flow.Webs using (WebCfg)
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Flow.Sem.Prog using (Func; MkFunc; fEntry; fBlocks; fRets)

-- ---------------------------------------------------------------------------
-- The versions of a function, as midVersions makes them, by the
-- configurations of its entry.

module Versions (ps : Passes) (mcAt : Integer → MidCfg)
  -- casesFromTests's analysis, of each function: what it knows, what it picks
  (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  -- splitPointers's configuration, of each function's blocks
  (wcAt : Integer → List Block → WebCfg)
  -- bound's configuration and what each switch keeps, of each function's blocks
  (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) where
  mOf : Func → MidCfg
  mOf f = mcAt (fEntry f)

  bcOf : Func → LiveCfg
  bcOf f = bcAt (fEntry f) (fBlocks f)

  kOf : Func → AddrMap (List Integer)
  kOf f = kAt (fEntry f) (fBlocks f)

  vB : Func → Func
  vB f = MkFunc (fEntry f) (preWith ps (bcOf f) (fEntry f) (kOf f) (fBlocks f)) (fRets f)

  vR : Func → Func
  vR f = MkFunc (fEntry f) (kept (mcRowsOkR (mOf f)) (mcLiveR (mOf f)) (fRets f) (psDse ps (mcLiveR (mOf f))) (fBlocks (vB f))) (fRets f)

  vC : Func → Func
  vC f = MkFunc (fEntry f) (psSep ps (mcSep (mOf f)) (fBlocks (vR f))) (fRets f)

  -- the variables' configuration and foldTemps's, of separation's blocks
  lfOf : Func → LiveCfg
  lfOf f = mcLiveF (mOf f) (fBlocks (vC f))

  fcOf : Func → FoldCfg
  fcOf f = mcFold (mOf f) (fBlocks (vC f))

  vD1 : Func → Func
  vD1 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psDse ps (lfOf f)) (fBlocks (vC f))) (fRets f)

  vD2 : Func → Func
  vD2 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psFold ps (fcOf f)) (fBlocks (vD1 f))) (fRets f)

  vD3 : Func → Func
  vD3 f = MkFunc (fEntry f) (psConst ps (fEntry f) (fBlocks (vD2 f))) (fRets f)

  vD4 : Func → Func
  vD4 f = MkFunc (fEntry f) (psThread ps (fEntry f) (fBlocks (vD3 f))) (fRets f)

  vD5 : Func → Func
  vD5 f = MkFunc (fEntry f) (psConds ps (fEntry f) (fBlocks (vD4 f))) (fRets f)

  vD6 : Func → Func
  vD6 f = MkFunc (fEntry f) (casesFrom ps (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (fEntry f)
                              (fBlocks (vD5 f))) (fRets f)

  -- what is needed of no bit taken out
  vT : Func → Func
  vT f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psTrim ps (lfOf f)) (fBlocks (vD6 f))) (fRets f)

  vD7 : Func → Func
  vD7 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psDse ps (lfOf f)) (fBlocks (vT f))) (fRets f)

  wcOf : Func → WebCfg
  wcOf f = wcAt (fEntry f) (fBlocks (vD7 f))

  vD8 : Func → Func
  vD8 f = MkFunc (fEntry f) (orKeep (fBlocks (vD7 f)) (websTryWith ps (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (wcOf f) (fBlocks (vD7 f)))) (fRets f)

  -- the code that runs: its versions these
  versions-eq : ∀ f → midVersionsWith ps (mOf f) (fRets f) (fEntry f) (fBlocks (vB f))
              ≡ fBlocks (vR f) ∷ fBlocks (vC f) ∷ fBlocks (vD1 f) ∷ fBlocks (vD2 f) ∷ fBlocks (vD3 f) ∷ fBlocks (vD4 f) ∷ fBlocks (vD5 f) ∷ []
  versions-eq f = refl

  tail-eq : ∀ f → tailVersionsWith ps (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (fEntry f) (fBlocks (vD5 f))
          ≡ fBlocks (vD6 f) ∷ fBlocks (vT f) ∷ fBlocks (vD7 f) ∷ []
  tail-eq f = refl

