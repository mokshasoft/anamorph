-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's premises of the passes after propagation, each from a check
-- that runs on the function's code. The configuration is the one the passes
-- are given (`cA`: the program's names, `base`, sp0 among them).
module Anamorph.Example.Stages where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
import Haskell.Prim.Maybe as HM
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.Example.Dse using (fitsB; fits-ok)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid using (base)
open import Anamorph.Flow.Fold using (FoldCfg; MkFoldCfg)
open import Anamorph.Flow.Fold.FnOk using (module FoldChecks; foldB-ok)
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Sets using (Killed; killedBy)
open import Anamorph.Flow.Model.Cfg using (liveCfgOf; names-prog; progFn)
open import Anamorph.Flow.Pipeline.Cases using (module CasesStage)
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Pipeline.Fold using (module FoldStage)
open import Anamorph.Flow.Sem.CfgTr using (Names)
open import Anamorph.Flow.Sem.FactsB
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Prim.Names.Laws using (∈-here; ∈-there; ∈-unionˡ)
open import Anamorph.Prim.Names.Member using (_∈N_)

cA : LiveCfg
cA = liveCfgOf model (progFn base [] fnCfg)

fcA : FoldCfg
fcA = MkFoldCfg cA (λ n → n == "sp0") (λ _ _ → True)

all-base : ∀ n → n ∈N lcAll cfg → n ∈N base
all-base n h = go (n == "r0") (n == "r1") (n == "sp") h
  where
    go : ∀ a b c → (a || (b || (c || False))) ≡ True → (a || (b || (c || ((n == "sp0") || False)))) ≡ True
    go True  b     c     h = refl
    go False True  c     h = refl
    go False False True  h = refl
    go False False False ()

namesA : Names cfg cA
namesA = names-prog model base [] fnCfg fnCfg refl all-base

raA : ResRegsOf cA
raA = ra

module CkA = Checks cfg cA "sp" fitsB

dseA : ∀ progP progQ tv f → CkA.blocksB (fBlocks f) ≡ True → DseStage.DsePrem cfg F RFof Pr E FO progP progQ refl refl ra selfPart tv f cA
dseA progP progQ tv f ok = record
  { dp-names = namesA
  ; dp-ra    = raA
  ; dp-RN    = λ xs n h → ∈-unionˡ n (concatMap namesE (map argVal xs)) _ h
  ; dp-facts = λ n b j s k →
      blocksB-ok cfg F RFof Pr E progQ selfPart cA tv (DseStage.rfOf cfg F RFof Pr E FO progP progQ refl refl ra selfPart cA namesA tv)
        (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) fitsB fits-ok n (fBlocks f) ok b j s k }

casesA : ∀ progP progQ tv f → CasesStage.CasesPrem cfg F RFof Pr E FO progP progQ refl refl selfPart tv f cA
casesA progP progQ tv f = record
  { cp-names = namesA
  ; cp-ra    = raA
  ; cp-RN    = λ xs n h → ∈-unionˡ n (concatMap namesE (map argVal xs)) _ h }

-- A call gives r0, and keeps neither r0 nor r1.
givB : Expr → List Reg → Bool
givB _ ks = null ks

module CkF = FoldChecks cfg cA "sp" fitsB givB

foldA : ∀ progP progQ tv f → CkF.foldB (fBlocks f) ≡ True → FoldStage.FoldPrem cfg F RFof Pr E FO progP progQ refl refl selfPart tv f fcA
foldA progP progQ tv f ok = record
  { fp-names  = namesA
  ; fp-spRd   = λ _ → refl
  ; fp-sp0Rd  = λ _ → refl
  ; fp-spAll  = refl
  ; fp-sp0All = refl
  ; fp-prog   = λ n →
      foldB-ok cfg F RFof Pr E progQ selfPart fcA tv (St.rfOf fcA namesA tv) (St.foOf fcA namesA)
        (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) fitsB fits-ok n givB (giv-ok n) (fBlocks f) ok
  ; fp-res    = λ n → record
      { rs-own = λ t L m h → r0-in m h
      ; rs-ov  = λ m → ∈-here m []
      ; rs-pt  = λ m → ∈-here m []
      ; rs-reg = raA }
  ; fp-ret    = λ n → record
      { ret-sub   = λ xs m h → ret-sub xs m h
      ; ret-names = λ xs m h → ∈-unionˡ m (concatMap namesE (map argVal xs)) _ h } }
  where
    module St = FoldStage cfg F RFof Pr E FO progP progQ refl refl selfPart using (rfOf; foOf)
    r0-in : ∀ m → m ∈N ("r0" ∷ []) → m ∈N lcAll cA
    r0-in m h = go (m == "r0") _ h
      where
        go : ∀ a b → (a || False) ≡ True → (a || b) ≡ True
        go True  b h = refl
        go False b ()
    giv-ok : ∀ n t ks → givB t ks ≡ True → _
    giv-ok n t []       h t′ L m q i = killedBy "r0" refl i
    giv-ok n t (_ ∷ _) ()
    ret-sub : ∀ xs m → _ → _
    ret-sub xs m h = Anamorph.Prim.Names.Laws.∈-unionʳ m (concatMap namesE (map argVal xs)) _ h
