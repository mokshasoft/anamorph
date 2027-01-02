-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A register's name that is none of the stack's slots': not the depth
-- argument's, and no slot argument's (Anamorph.Flow.FixCall's isSlot).
module Anamorph.Isa.Slots where

open import Haskell.Prelude hiding (Maybe; Just; Nothing)
open import Data.Maybe.Base using (nothing; just)
open import Relation.Binary.PropositionalEquality using (cong)
import Haskell.Prim.Maybe as HM

open import Anamorph.Flow.FixCall using (isSlot; nameOff)
open import Anamorph.Flow.Sem.Prog using (slotOffOf)

private
  or-l : ∀ a b → (a || b) ≡ False → a ≡ False
  or-l False b e = refl
  or-r : ∀ a b → (a || b) ≡ False → b ≡ False
  or-r False b e = e

  off : ∀ b {x : HM.Maybe Integer} → b ≡ False → (if b then x else HM.Nothing) ≡ HM.Nothing
  off False _ = refl

not-depth : ∀ n → isSlot n ≡ False → (n == "@sp") ≡ False
not-depth n s = or-l (n == "@sp") (take 4 n == "stk.") s

no-slot : ∀ n → isSlot n ≡ False → slotOffOf n ≡ nothing
no-slot n s = cong (HM.maybe nothing just) (off (take 4 n == "stk.") (or-r (n == "@sp") (take 4 n == "stk.") s))
