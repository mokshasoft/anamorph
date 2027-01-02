-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's conclusion of the passes: each run of a call of `main` in
-- the lifted program, its frames in memory, is one of the last version,
-- its sum and count in variables: the same events, and the same memory
-- after. And a run cut inside the call is one of the last's. Of any
-- argument a, from a state of bytes and of registers of their widths
-- whose stack pointer is 65536.
module Anamorph.Example.Versioned where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; last; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst; trans)

open import Anamorph.Example.Last using (last-is)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid using (mid; pc)
open import Anamorph.Example.Passed using (passed)
open import Anamorph.Example.Prem3b using (module FSL)
open import Anamorph.Example.Programs using (last)
open import Anamorph.Example.Step3 using (step3)
open import Anamorph.Example.Versions using (framed-is)
open import Anamorph.Flow.Pipeline.Frame using (module Joins)
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid)
open import Anamorph.Flow.Prop.Env using (module Rels)
open import Anamorph.Flow.Sem using (RegFile; St; cut; done; regs)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
import Anamorph.Prim.Names.NameMaps as NM

Calls : List Func → ℕ → ℕ → _
Calls = Prog.callsAt cfg F RFof Pr E

-- the last version, of framePass's output
last6 : FrameMid.progLast F Pr E cfg RFof FO refl refl ra selfPart mid FSL.prog6 ≡ last
last6 = trans (cong (FrameMid.progLast F Pr E cfg RFof FO refl refl ra selfPart mid) framed-is) last-is

-- a call's state: bytes in memory, registers of their widths, the stack
-- pointer at 65536
record At (σ : St) : Set where
  field
    isBytes : Prog.HoldsBytes cfg F RFof Pr E last σ
    isRegs  : RegFile.Ok RF (regs σ)
    isSp    : regs σ "sp" ≡ + 65536
