-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Propagation, the theorem as it is used (plan 0.16, section 3): the
-- graph's simulation (GraphSim) with what withSplits adds proved to hold
-- (Splits), so that only the premises about the machine, the configuration
-- and the calls are left. Fn.propagate-checked-sim is the statement.
module Anamorph.Flow.Prop.Theorem where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude using (_≡_)
import Haskell.Prim.Maybe as HM
import Haskell.Prelude as HP
open import Anamorph.IR.Expr using (Reg; regName)
open import Anamorph.Flow.Live using (LiveCfg; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile; World)
open import Anamorph.Flow.Prop using (PropCfg; pcRegAt; pcMachine)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Copy using (module Copy)
open import Anamorph.Flow.Prop.Assign using (Links)
open import Anamorph.Flow.Prop.Splits using (module Splits)
open import Anamorph.Flow.Prop.GraphSim using (module GraphSim)

module Theorem (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
               (FK : Copy.FreshOK cfg pc F RF Wd′) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
               (LK : Links cfg pc)
               (n-reg : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n)
               (n-rnf : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.Fresh cfg pc F RF n → HP.⊥)
               (n-rnr : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg pc F RF n) where
  open Splits cfg pc F RF LK n-reg n-rnf n-rnr (Copy.reg-fit FK) using (splits-ok)
  open GraphSim cfg pc F RF Wd Wd′ FK FO pm splits-ok LK public
