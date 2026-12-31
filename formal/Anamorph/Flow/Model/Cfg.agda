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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.Prim.Names using (NameSet; unionN)
open import Anamorph.Prim.Table using (tabulate)
open import Anamorph.Prim.Names.Laws using (_∈N_; eqS; ∈-unionˡ)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.FixCall using (Sigs)
open import Anamorph.Flow.Model using (Rows; rowNames; overlapsOf; partsOf; splitOf; clobbersOf; convOwn; convKeeps; rowsOk)
open import Anamorph.Flow.Pipeline using (MidCfg; MkMidCfg; mcLiveR; mcLiveF; mcFold)
open import Anamorph.Flow.Sep using (SepCfg)
open import Anamorph.Flow.Fold using (FoldCfg; MkFoldCfg; fcLive)
open import Anamorph.Flow.Live using (LiveCfg; MkLiveCfg; lcClobbers; lcAll; lcSigs; lcResults; lcRegAt)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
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

-- ---------------------------------------------------------------------------
-- A call's results: the machine's registers, by the model (each result
-- the model's register of its name, or none)

pickR : Bool → Reg → Maybe Reg
pickR True  q = Just q
pickR False _ = Nothing
{-# COMPILE AGDA2HS pickR #-}

machRes : Reg → Maybe Reg → Maybe Reg
machRes _ Nothing  = Nothing
machRes r (Just q) = pickR (regName q == regName r) q
{-# COMPILE AGDA2HS machRes #-}

consM : Maybe Reg → List Reg → List Reg
consM Nothing  ys = ys
consM (Just q) ys = q ∷ ys
{-# COMPILE AGDA2HS consM #-}

machResults : (String → Maybe Reg) → List Reg → List Reg
machResults _  []       = []
machResults at (r ∷ rs) = consM (machRes r (at (regName r))) (machResults at rs)
{-# COMPILE AGDA2HS machResults #-}

-- the model's names: its rows', and the caller-save and machine registers
-- (a call's clobbers among the last two: clobbersOf)
modelNames : ModelCfg → List String
modelNames m = rowNames (mdRows m) ++ (mdSave m ++ mdRegs m)
{-# COMPILE AGDA2HS modelNames #-}

-- The names the model's functions are asked at most: their values are kept.
tableNames : ModelCfg → List String
tableNames m = rowNames (mdRows m) ++ mdRegs m
{-# COMPILE AGDA2HS tableNames #-}

liveCfgOf : ModelCfg → FnCfg → LiveCfg
liveCfgOf m p = MkLiveCfg
  (tabulate (tableNames m) (overlapsOf (mdRows m))) (tabulate (tableNames m) (partsOf (mdRows m)))
  (tabulate (tableNames m) (splitOf (mdRows m) (mdRegAt m))) (map fst (mdRows m))
  (mdRegAt m) (mdIO m) (mdIoRead m) (λ _ _ → True)
  (λ c → clobbersOf (mdMach m) (mdKept m) (mdSave m) (mdRegs m) (convOwn c) (convKeeps c))
  (fnAll p) (fnAtRet p) (fnCallRd p) (fnSigs p) (λ t live → machResults (mdRegAt m) (fnResults p t live)) (mdMachine m)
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
{-# COMPILE AGDA2HS flatOf #-}

-- ---------------------------------------------------------------------------
-- A call's results are the machine's registers (Live.Back's ResRegsOf)

ok-pick : ∀ (at : String → Maybe Reg) r q′ (b : Bool) → (regName q′ == regName r) ≡ b → at (regName r) ≡ Just q′
        → ∀ q → pickR b q′ ≡ Just q → at (regName q) ≡ Just q
ok-pick at r q′ True  e h .q′ refl = trans (cong at (eqS (regName q′) (regName r) e)) h

ok-mr : ∀ (at : String → Maybe Reg) r (mq : Maybe Reg) → at (regName r) ≡ mq → ∀ q → machRes r mq ≡ Just q → at (regName q) ≡ Just q
ok-mr at r (Just q′) e q h = ok-pick at r q′ (regName q′ == regName r) refl e q h

in-consM : ∀ (q : Reg) (mq : Maybe Reg) ys → In q (consM mq ys) → (mq ≡ Just q) ⊎ In q ys
in-consM q Nothing   ys i            = inj₂ i
in-consM q (Just .q) ys in-here      = inj₁ refl
in-consM q (Just q′) ys (in-there i) = inj₂ i

ok-or : ∀ (at : String → Maybe Reg) r rs q → ((machRes r (at (regName r)) ≡ Just q) ⊎ In q (machResults at rs))
      → (In q (machResults at rs) → at (regName q) ≡ Just q) → at (regName q) ≡ Just q
ok-or at r rs q (inj₁ h) k = ok-mr at r (at (regName r)) refl q h
ok-or at r rs q (inj₂ i) k = k i

mach-results : ∀ (at : String → Maybe Reg) rs q → In q (machResults at rs) → at (regName q) ≡ Just q
mach-results at (r ∷ rs) q i = ok-or at r rs q (in-consM q (machRes r (at (regName r))) (machResults at rs) i) (mach-results at rs q)

res-regs : ∀ m p → ResRegsOf (liveCfgOf m p)
res-regs m p t L q i = mach-results (mdRegAt m) (fnResults p t L) q i

-- ---------------------------------------------------------------------------
-- The pipeline's configurations (Pipeline.MidCfg), of the model: the
-- machine's before storage, flatOf's after it, each reading at unknown
-- code at least the model's names (`base`: the machine's registers, the
-- stack pointer and sp0) and with the program's signatures. So each is
-- named as the semantics' (`names-R`, `names-F`). (Core:
-- Disasm.Decompile, midCfg; its configurations read all that already.)
-- foldTemps's liveness is the variables' (`fold-live`).

progFn : NameSet → Sigs → FnCfg → FnCfg
progFn base sg p = MkFnCfg (unionN base (fnAll p)) (fnAtRet p) (fnCallRd p) sg (fnResults p)
{-# COMPILE AGDA2HS progFn #-}

-- A semantics' configuration of the model (the program's signatures,
-- unknown code reading no more than the model's names) is named as any
-- configuration of the model with them.
names-prog : ∀ md base sg p q → fnSigs p ≡ sg → (∀ n → n ∈N fnAll p → n ∈N base) → Names (liveCfgOf md p) (liveCfgOf md (progFn base sg q))
names-prog md base sg p q s a = names-of md p (progFn base sg q) (sym s) (λ n h → ∈-unionˡ n base (fnAll q) (a n h))

midCfgOf : ModelCfg → NameSet → Sigs → FnCfg → SepCfg → (List Block → FnCfg) → (String → Bool) → (Expr → List (List Expr) → Bool) → MidCfg
midCfgOf md base sg pR sep pF virt inOrd = MkMidCfg
  (rowsOk (mdRegAt md) (mdRows md)) (rowsOk (mdRegAt md) [])
  (liveCfgOf md (progFn base sg pR)) sep
  (λ bs → liveCfgOf (flatOf md) (progFn base sg (pF bs)))
  (λ bs → MkFoldCfg (liveCfgOf (flatOf md) (progFn base sg (pF bs))) virt inOrd)
{-# COMPILE AGDA2HS midCfgOf #-}

module MidOf (md : ModelCfg) (base : NameSet) (sg : Sigs) (pR : FnCfg) (sep : SepCfg)
             (pF : List Block → FnCfg) (virt : String → Bool) (inOrd : Expr → List (List Expr) → Bool) where

  mc : MidCfg
  mc = midCfgOf md base sg pR sep pF virt inOrd

  -- a semantics' configuration of the model: the program's signatures,
  -- unknown code reading no more than the model's names
  names-R : ∀ p → fnSigs p ≡ sg → (∀ n → n ∈N fnAll p → n ∈N base) → Names (liveCfgOf md p) (mcLiveR mc)
  names-R p s a = names-prog md base sg p pR s a

  names-F : ∀ p bs → fnSigs p ≡ sg → (∀ n → n ∈N fnAll p → n ∈N base) → Names (liveCfgOf (flatOf md) p) (mcLiveF mc bs)
  names-F p bs s a = names-prog (flatOf md) base sg p (pF bs) s a

  -- foldTemps's liveness: the variables'
  fold-live : ∀ bs → fcLive (mcFold mc bs) ≡ mcLiveF mc bs
  fold-live bs = refl

  names-fold : ∀ p bs → fnSigs p ≡ sg → (∀ n → n ∈N fnAll p → n ∈N base) → Names (liveCfgOf (flatOf md) p) (fcLive (mcFold mc bs))
  names-fold = names-F
