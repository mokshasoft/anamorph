-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A liveness configuration made from the register model (plan 0.16,
-- section 3, item 6): what is of the model (its rows, machine registers,
-- clobbers, the simplifier's machine) and what is of one function (what
-- unknown code reads, what a return and a call read, the signatures, a
-- call's results), put together by `liveCfgOf`, which is the code's
-- (core: Disasm.Decompile.Flow.liveCfgA). Two configurations of one model
-- name the registers alike (`names-of`, Sem.CfgTr's Names), so each pass's
-- configuration is the semantics' as its theorem asks, given only that
-- the pass's unknown code reads at least the semantics'.
module Anamorph.Flow.Model.Cfg where

open import Haskell.Prelude hiding (Eq)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.Prim.Names using (NameSet)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.FixCall using (Sigs)
open import Anamorph.Flow.Model using (Rows; overlapsOf; partsOf; splitOf; clobbersOf; convOwn; convKeeps)
open import Anamorph.Flow.Live using (LiveCfg; MkLiveCfg; lcClobbers; lcAll; lcSigs)
open import Anamorph.Flow.Sem.CfgTr using (Names)

-- Of the register model: the rows the configuration sees (none, after
-- storage: flatModel), the machine's rows (what a call clobbers is of
-- them), the machine registers and what a call keeps and may change.
record ModelCfg : Set where
  no-eta-equality
  constructor MkModelCfg
  field
    mdRows   : Rows
    mdMach   : Rows
    mdRegAt  : String → Maybe Reg
    mdIO     : String → Bool
    mdIoRead : Expr → Bool
    mdKept   : List String
    mdSave   : List String
    mdRegs   : List String
    mdMachine : MachineI
open ModelCfg public
{-# COMPILE AGDA2HS ModelCfg #-}

-- Of one function.
record FnCfg : Set where
  no-eta-equality
  constructor MkFnCfg
  field
    fnAll     : NameSet
    fnAtRet   : List Arg → NameSet
    fnCallRd  : Expr → NameSet
    fnSigs    : Sigs
    fnResults : Expr → NameSet → List Reg
open FnCfg public
{-# COMPILE AGDA2HS FnCfg #-}

liveCfgOf : ModelCfg → FnCfg → LiveCfg
liveCfgOf m p = MkLiveCfg
  (overlapsOf (mdRows m)) (partsOf (mdRows m)) (splitOf (mdRows m) (mdRegAt m)) (map fst (mdRows m))
  (mdRegAt m) (mdIO m) (mdIoRead m) (λ _ _ → True)
  (λ c → clobbersOf (mdMach m) (mdKept m) (mdSave m) (mdRegs m) (convOwn c) (convKeeps c))
  (fnAll p) (fnAtRet p) (fnCallRd p) (fnSigs p) (fnResults p) (mdMachine m)
{-# COMPILE AGDA2HS liveCfgOf #-}

-- ---------------------------------------------------------------------------
-- Of one model: named alike

names-of : ∀ m p q → fnSigs q ≡ fnSigs p → (∀ n → n ∈N fnAll p → n ∈N fnAll q) → Names (liveCfgOf m p) (liveCfgOf m q)
names-of m p q s a = record
  { ovA = λ _ → refl ; partsA = λ _ → refl ; splitA = λ _ → refl ; regAtA = λ _ → refl
  ; miA = refl ; clobA = λ _ → refl ; allA = a ; sigsA = s }

-- What a call clobbers: of the machine's rows, whatever rows it sees.
clob-of : ∀ m p c → lcClobbers (liveCfgOf m p) c ≡ clobbersOf (mdMach m) (mdKept m) (mdSave m) (mdRegs m) (convOwn c) (convKeeps c)
clob-of m p c = refl

-- The model with no rows: after storage a name is a variable, no two
-- overlap (core: flatModel, which keeps the machine's rows).
flatOf : ModelCfg → ModelCfg
flatOf m = MkModelCfg [] (mdMach m) (mdRegAt m) (mdIO m) (mdIoRead m) (mdKept m) (mdSave m) (mdRegs m) (mdMachine m)
