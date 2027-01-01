-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: see Anamorph.IR.Eval.)
--
-- Widths in bits, and the typing relation of Anamorph.IR.Expr: what the
-- GADT's index said, carried by the proofs and erased from the code.
module Anamorph.IR.Typing where

open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; _^_; _<_)

open import Anamorph.IR.Expr

bits : W → ℕ
bits W1  = 1
bits W8  = 8
bits W16 = 16
bits W32 = 32
bits W64 = 64

-- | e has width w: the GADT's index, as a relation. A load's address and
-- a shift's count may have any width, as in the GADT. A constant is a word
-- (the GADT lets it be any integer, and `cnst` reduces it).
data _∶_ : Expr → W → Set where
  tConst : ∀ {w n} → n < 2 ^ bits w → Const w (+ n) ∶ w
  tReg   : ∀ {r} → RegE r ∶ regW r
  tMem   : ∀ {w a u} → a ∶ u → MemE w a ∶ w
  tBin   : ∀ {o a b w} → a ∶ w → b ∶ w → Bin o a b ∶ w
  tShift : ∀ {o a c w u} → a ∶ w → c ∶ u → Shift o a c ∶ w
  tRel   : ∀ {o a b w} → a ∶ w → b ∶ w → Rel o a b ∶ W1
  tLogic : ∀ {o a b} → a ∶ W1 → b ∶ W1 → Logic o a b ∶ W1
  tNot   : ∀ {a} → a ∶ W1 → Not a ∶ W1
  tUn    : ∀ {o a w} → a ∶ w → Un o a ∶ w
  tZExt  : ∀ {w v a} → v <W w → a ∶ v → ZExt w a ∶ w
  tSExt  : ∀ {w v a} → v <W w → a ∶ v → SExt w a ∶ w
  tTrunc : ∀ {w v a} → w <W v → a ∶ v → Trunc w a ∶ w
  tSel   : ∀ {c a b w} → c ∶ W1 → a ∶ w → b ∶ w → Sel c a b ∶ w
  tUnk   : ∀ {w s} → Unk w s ∶ w
