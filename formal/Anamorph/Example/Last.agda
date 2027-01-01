-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The last version, of framePass's output: computed.
module Anamorph.Example.Last where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; last; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid
open import Anamorph.Example.Programs
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid)
open import Anamorph.Flow.Sem.Prog

opaque
  unfolding passes
  last-is : FrameMid.progLast F Pr E cfg RFof FO refl refl ra selfPart mid framed ≡ last
  last-is = refl
