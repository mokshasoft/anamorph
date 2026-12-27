-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's premises of the model (plan 0.16, section 3): what
-- Pipeline/FrameWhole.agda asks of the register files, from what they
-- are (Pipeline/Model.agda's Files: each function's file the model's
-- rows with the widths of its table, the table its versions', checked
-- by Decompile.hs: Model/Widths's CodeFits).
--
-- fitsV (step 3's link): each region's variable fits its function's
-- file, the versions holding one of its own that names every region
-- (Frame/Slots/Widths.agda's regionsVersion). ovSelf, selfPart (Sp/Link,
-- the files): each name among its own overlaps and parts, the rows'.
-- spKept, sp0Kept (Sp/Link): no call's writes reach the stack pointer or
-- sp0, where the clobbers are the model's clobbersOf and its caller-save
-- registers meet neither (keptOk, Model/Conv). framePassA-model: the
-- code of Frame.hs's configuration is the semantics' (one model).
module Anamorph.Flow.Pipeline.FrameModel where

open import Haskell.Prelude hiding (Eq; _,_; _×_; _,_,_; _×_×_; ⊥; Maybe; Just; Nothing; maybe)
open import Haskell.Prelude as HP using (Maybe; Just; Nothing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Frame.Same using (module FrameSame)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Sem.Params using (in-++ˡ)
open import Anamorph.Flow.Control.Targets using (in-map)
open import Anamorph.Flow.Model using (Rows; rowsOk; splitOf; partsOf; overlapsOf; allRegs; regsOfB; regsOfS; regsOfT; widthsOne; clobbersOf; keptOk; convOwn; convKeeps)
open import Anamorph.Flow.Model.Conv using (module Kept; module Selves)
open import Anamorph.Flow.Sem.Prog using (module Clob; SelfPart)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Model.Widths using (in-cm; widthsOf; module CodeFits)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; lcOverlaps; lcClobbers)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Frame.Slots.Types using (Region; rgVar)
open import Anamorph.Flow.Frame.Slots.Widths using (regionsVersion)

-- Each region's variable is a register of the versions, regionsVersion
-- among them.
region-in : ∀ gs g vs → In g gs → In (rgVar g) (allRegs (regionsVersion gs ∷ vs))
region-in gs g vs i =
  in-cm (concatMap regsOfB) (rgVar g) (regionsVersion gs) (regionsVersion gs ∷ vs) in-here
    (in-cm regsOfB (rgVar g) (MkBlock 0 (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs) TEnd) (regionsVersion gs) in-here
       (in-++ˡ (rgVar g) (concatMap regsOfS (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs)) (regsOfT TEnd)
          (in-cm regsOfS (rgVar g) (Assign (rgVar g) (RegE (rgVar g))) (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs)
             (in-map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) g gs i) in-here)))

-- Each function's file (Files' RFo: the model's rows, the widths of its
-- table) where each function's versions pass the check and hold step
-- 3's regions' version: every region's variable fits (fitsV).
module RegionFits (cfg : LiveCfg) (rows : Rows) (machs : List Reg)
  (rok   : rowsOk (lcRegAt cfg) rows ≡ True)
  (split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (machs-all : ∀ n q → lcRegAt cfg n ≡ Just q → In q machs)
  (mach-named : ∀ n q → lcRegAt cfg n ≡ Just q → regName q ≡ n)
  -- each function's step-3 regions and its other versions, checked
  (regsOf : ℕ → List Region) (vsOf : ℕ → List (List Block))
  (ok : ∀ tv → widthsOne (lcRegAt cfg) machs (regionsVersion (regsOf tv) ∷ vsOf tv) ≡ True) where

  RF : ℕ → RegFile cfg
  RF tv = ModelRF.Proved.regFile cfg rows (widthsOf machs (regionsVersion (regsOf tv) ∷ vsOf tv)) rok split parts ov

  fitsV : ∀ tv g → In g (regsOf tv) → RegFile.Fits (RF tv) (rgVar g)
  fitsV tv g i = CodeFits.code-fits cfg rows machs (regionsVersion (regsOf tv) ∷ vsOf tv) machs-all mach-named (ok tv)
                   (rgVar g) (region-in (regsOf tv) g (vsOf tv) i)

-- The configuration's names and calls, of the model's rows and clobbers.
module ConvFacts (cfg : LiveCfg) (rows : Rows) (kept save regs : List String)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (clob  : ∀ c → lcClobbers cfg c ≡ clobbersOf rows kept save regs (convOwn c) (convKeeps c))
  (kok   : keptOk rows kept save ≡ True) where

  ovSelf : ∀ n → n ∈N lcOverlaps cfg n
  ovSelf = Selves.ov-self cfg rows ov

  selfPart : SelfPart cfg
  selfPart = Selves.self-part cfg rows parts

  -- a name among the kept: no call's writes reach it (the stack pointer's
  -- and sp0's, spKept and sp0Kept)
  keptNot : ∀ n → elem n kept ≡ True → ∀ c → Clob.touchB cfg c n ≡ False
  keptNot n e c = Kept.Touch.kept-touch rows kept cfg save regs ov clob kok c n e

-- framePass's code of two configurations of one model (Frame.hs's,
-- liveCfgA of no signatures and no names, and the semantics', the
-- program's: propagation's) is the same: it reads the model's fields
-- alone (Frame/Same.agda).
framePassA-model : ∀ (u : Integer) (dn : Bool) (md : ModelCfg) (p q : FnCfg) cfgD cfgS sc entry offs rs fr bs
                 → FP.framePassA u dn (liveCfgOf md p) cfgD cfgS sc entry offs rs fr bs
                   ≡ FP.framePassA u dn (liveCfgOf md q) cfgD cfgS sc entry offs rs fr bs
framePassA-model u dn md p q = FrameSame.framePassA-same u dn (liveCfgOf md p) (liveCfgOf md q) refl refl refl
