-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The machine of Anamorph.Example: three registers of 32 bits, none a part
-- of another, memory of bytes, a stack growing down; outside the program,
-- a call changes nothing.
module Anamorph.Example.Machine where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Product.Base using (_,_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Model.Cfg using (FnCfg; ModelCfg; MkModelCfg; MkFnCfg; liveCfgOf)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog using (Proto; Env)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Expr
open import Anamorph.Flow.FixCall using (isSlot)
open import Anamorph.IR.Stmt using (argVal; namesE)
open import Anamorph.Prim.Names using (unionN)

r32 : String → Reg
r32 n = MkReg n W32

r0 sp : Reg
r0 = r32 "r0"
sp = r32 "sp"

regAt : String → HM.Maybe Reg
regAt n = if n == "r0" then HM.Just r0 else (if n == "r1" then HM.Just (r32 "r1") else (if n == "sp" then HM.Just sp else HM.Nothing))

mi : MachineI
mi = record { regI = λ _ → 0 ; byteI = λ _ → 0 ; fpArithI = λ _ _ _ _ → HM.Nothing ; fpRelI = λ _ _ _ _ → HM.Just False ; fpFunI = λ _ _ → HM.Nothing }

model : ModelCfg
model = MkModelCfg [] [] regAt (λ _ → False) (λ _ → False) ("sp" ∷ "sp0" ∷ []) ("r0" ∷ "r1" ∷ []) ("r0" ∷ "r1" ∷ "sp" ∷ []) mi

fnCfg : FnCfg
fnCfg = MkFnCfg ("r0" ∷ "r1" ∷ "sp" ∷ []) (λ xs → unionN (concatMap namesE (map argVal xs)) ("r0" ∷ "sp" ∷ [])) (λ _ → "sp" ∷ "sp0" ∷ []) [] (λ _ _ → r0 ∷ [])

cfg : LiveCfg
cfg = liveCfgOf model fnCfg

F : Floats 7
F = record { fpArith = λ _ _ _ _ → nothing ; fpRel = λ _ _ _ _ → just False ; fpFun = λ _ _ → nothing ; fpArith-< = λ () ; fpFun-< = λ () }

-- every name 32 bits wide, in every function
RF : RegFile cfg
RF = ModelRF.Proved.regFile cfg [] (λ _ → just 32) refl (λ _ → refl) (λ _ → refl) (λ _ → refl)

RFof : ℕ → RegFile cfg
RFof _ = RF

Pr : Proto
Pr = record { pSp = sp ; pPush = λ _ → 0 ; pLink = HM.Nothing ; pDown = True ; pModes = [] ; pVirtual = λ n → n == "sp0" || isSlot n ; pStack = λ s → (1024 <ᵇ s) && (s <ᵇ 1048576) }

-- outside the program: a call changes nothing
E : Env 7
E = record { raOf = λ _ → 0 ; ext = λ _ _ _ μ → [] HT., μ ; ext-cong = λ _ _ _ _ _ h → refl , h ; ext-bytes = λ _ _ _ _ h → h }
