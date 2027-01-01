-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's output, of Anamorph.Example.Lifted's program: computed.
module Anamorph.Example.Versions where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; last; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Haskell.Data.Maybe using (isJust)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Prem3b
open import Anamorph.Example.Programs
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- a function after framePass, of what step 3 makes of it
slotted : Func → HM.Maybe SD.C1 → Func
slotted f m = HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m

out : Func → HM.Maybe SD.C1 → Func
out f m = MkFunc (fEntry (slotted f m)) (kept (isJust m) cfg (fRets f) (dse cfg) (in6 f m)) (fRets (slotted f m))

out-is : ∀ f → FSL.dse6F f ≡ out f (made f)
out-is f = cong (out f) (made-def f)

opaque
  unfolding made
  out-main : out (FS.dseF main) (made (FS.dseF main)) ≡ mainF
  out-main = refl
  out-inc : out (FS.dseF inc) (made (FS.dseF inc)) ≡ incF
  out-inc = refl

-- (of any two maps, so that no program is compared)
two-map : ∀ (g h : Func → Func) x y {x′ y′} → g (h x) ≡ x′ → g (h y) ≡ y′ → map g (map h (x ∷ y ∷ [])) ≡ x′ ∷ y′ ∷ []
two-map g h x y p q = cong₂ _∷_ p (cong (_∷ []) q)

after-main : FSL.dse6F (FS.dseF main) ≡ mainF
after-main = trans (out-is (FS.dseF main)) out-main

after-inc : FSL.dse6F (FS.dseF inc) ≡ incF
after-inc = trans (out-is (FS.dseF inc)) out-inc

-- framePass's output
framed-is : FSL.prog6 ≡ framed
framed-is = two-map FSL.dse6F FS.dseF main inc after-main after-inc
