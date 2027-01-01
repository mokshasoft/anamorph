-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What dse's theorem asks (Pipeline.Dse's DsePrem), of any function of
-- Anamorph.Example.Machine whose statements pass the check
-- (Sem.FactsB): framePass runs dse three times.
module Anamorph.Example.Dse where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Maybe.Base using (just)
import Haskell.Prim.Maybe as HM

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Sem.CfgTr using (names-refl)
open import Anamorph.Flow.Sem.FactsB
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Laws using (∈-unionˡ)

fitsB : Reg → Bool
fitsB r = eqW (regW r) W32

-- each of the machine's registers is 32 bits wide, and every other name
wide : ∀ (a b c : Bool)
     → ModelRF.wOf cfg [] (λ _ → just 32) (if a then HM.Just r0 else (if b then HM.Just (r32 "r1") else (if c then HM.Just sp else HM.Nothing))) (just 32) ≡ just 32
wide True  b     c     = refl
wide False True  c     = refl
wide False False True  = refl
wide False False False = refl

fits-ok : ∀ r → fitsB r ≡ True → RegFile.Fits RF r
fits-ok (MkReg n W32) h = wide (n == "r0") (n == "r1") (n == "sp")

module Ck = Checks cfg cfg "sp" fitsB

dsePrem : ∀ progP progQ tv f → Ck.blocksB (fBlocks f) ≡ True → DseStage.DsePrem cfg F RFof Pr E FO progP progQ refl refl ra selfPart tv f cfg
dsePrem progP progQ tv f ok = record
  { dp-names = names-refl cfg
  ; dp-ra    = ra
  ; dp-RN    = λ xs n h → ∈-unionˡ n (concatMap namesE (map argVal xs)) _ h
  ; dp-facts = λ n b j s k →
      blocksB-ok cfg F RFof Pr E progQ selfPart cfg tv (DseStage.rfOf cfg F RFof Pr E FO progP progQ refl refl ra selfPart cfg (names-refl cfg) tv)
        (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) fitsB fits-ok n (fBlocks f) ok b j s k }
