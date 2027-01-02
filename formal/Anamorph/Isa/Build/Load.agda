-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- A load's value: the cells of the machine's memory from its address, lowest
-- first, where the IR's memory holds the machine's. Of any cell width and
-- any number of cells, if the access does not run over 2^64.
open import Anamorph.Flow.Sem using (St; bytes; Floats; mach)

module Anamorph.Isa.Build.Load {cp : _} (F : Floats cp) (σ : St) where

open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Simplify.Value.Base (mach F σ) using (map≡)
open import Anamorph.Isa.Build.Has (mach F σ)
open import Anamorph.Isa.Memory using (SameCells; load-ok)
open import Anamorph.Isa.Op.Memory using (Mem; readLE)
open import Anamorph.Word using (mod2)

h-load : ∀ {m a u x} w n → SameCells m (bytes σ) → bits w ≡ suc n * suc cp → x + suc n ≤ 2 ^ 64 → Has a u x
       → Has (MemE w a) w (mod2 (bits w) (+ readLE (suc cp) (suc n) m x))
h-load {m} {x = x} w n h e le ha = has (tMem (typed ha)) (trans (map≡ (value ha) _)
  (cong (λ z → just (mod2 (bits w) z)) (trans (cong (λ k → load′ k x) e) (load-ok F σ m h n x le))))
  where open import Anamorph.IR.Eval using (module Meaning)
        open Meaning (mach F σ) using () renaming (load to load′)
