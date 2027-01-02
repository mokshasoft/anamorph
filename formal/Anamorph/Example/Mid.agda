-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What the passes after framePass are given (Pipeline.FrameMid's MidIn),
-- of Anamorph.Example.Lifted's program: the passes that run, and the
-- register model's configurations, as the code makes them
-- (Model.Cfg's midCfgOf).
module Anamorph.Example.Mid where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Unit.Base using (⊤; tt)
import Haskell.Prim.Maybe as HM

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds; pruneUnreachable)
open import Anamorph.Flow.Fold using (foldTemps)
open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Target using (lcClobbers; LiveCfg)
open import Anamorph.Flow.Model.Cfg using (liveCfgOf; midCfgOf; progFn)
open import Anamorph.Flow.Pipeline using (MidCfg; Passes; MkPasses)
open import Anamorph.Flow.Pipeline.FrameMid using (MidIn; Runs)
open import Anamorph.Flow.Prop using (PropCfg; MkPropCfg)
open import Anamorph.Flow.Sep using (SepCfg; MkSepCfg; separate)
open import Anamorph.Flow.Webs using (WebCfg; MkWebCfg; webs)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- what unknown code may read
base : List String
base = "r0" ∷ "r1" ∷ "sp" ∷ "sp0" ∷ []

-- (opaque: two versions are compared as what the passes give, without
-- running them; what runs them says so, `unfolding passes`)
opaque
  passes : Passes
  passes = MkPasses dse separate foldTemps constBranches threadJumps foldConds casesStep pruneUnreachable webs boundStep trimBits

opaque
  unfolding passes
  passes-run : Runs passes
  passes-run = record { eDse = refl ; eSep = refl ; eFold = refl ; eConst = refl ; eThread = refl ; eConds = refl ; eCases = refl ; ePrune = refl ; eWebs = refl ; eBound = refl ; eTrim = refl }

-- no register has parts: no views
sepAt : Integer → SepCfg
sepAt e = MkSepCfg [] (λ n → n ∷ []) regAt (lcClobbers cfg) [] e mi []

mcAt : Integer → MidCfg
mcAt e = midCfgOf model base [] fnCfg (sepAt e) (λ _ → fnCfg) (λ n → n == "sp0") (λ _ _ → True)

sp0 : Reg
sp0 = r32 "sp0"

-- each definition under its register's name
wcAt : Integer → List Block → WebCfg
wcAt e _ = MkWebCfg (λ _ _ n → n) (lcClobbers cfg) (r0 ∷ r1 ∷ sp ∷ sp0 ∷ []) (λ _ → sp ∷ sp0 ∷ []) e []

-- no flags, no modes
pc : PropCfg
pc = MkPropCfg (λ _ → False) (λ _ → False) [] [] (λ n → n ∷ []) (λ n → n ∷ []) (λ _ → []) (lcClobbers cfg) regAt mi

mid : MidIn F Pr
mid = record
  { ps = passes
  ; runs = passes-run
  ; cfgF = cfg ; RFf = RFof ; FOf = FO
  ; mcAt = mcAt ; L = λ _ → ⊤ ; lookAt = λ _ _ → tt ; pickAt = λ _ _ _ → HM.Nothing
  ; wcAt = wcAt ; bcAt = λ _ _ → liveCfgOf model (progFn base [] fnCfg) ; kAt = λ _ _ → []
  ; pc = pc ; seedsOf = λ _ → [] ; sigs = []
  ; spMachF = refl ; raF = ra ; selfPartF = selfPart }
