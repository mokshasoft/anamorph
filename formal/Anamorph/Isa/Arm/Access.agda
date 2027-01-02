-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- What ARM's loads give and its stores write, where the IR's memory holds
-- the machine's.
open import Anamorph.Flow.Sem using (St; bytes; Floats; mach)
open import Anamorph.Isa.Memory using (SameCells)
open import Anamorph.Isa.Op.Memory using (Mem; readLE)

module Anamorph.Isa.Arm.Access (F : Floats 7) (σ : St) {m : Mem} (same : SameCells m (bytes σ)) where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Arm.Insn using (Size; SByte; SHalf; SWord)
open import Anamorph.Isa.Arm.Lift using (loadE; storeE)
open import Anamorph.Isa.Arm.Spec using (bytesIn; loaded)
open import Anamorph.Isa.Build.Has (mach F σ)
open import Anamorph.Isa.Build.Load F σ using (h-load)
import Anamorph.Isa.Op.Laws as L
open import Anamorph.Word using (mod2; signed)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)

sizeW : Size → W
sizeW SByte = W8
sizeW SHalf = W16
sizeW SWord = W32

private
  far : ∀ {x} n → x < 2 ^ 32 → suc n ≤ 4 → x + suc n ≤ 2 ^ 64
  far n lt le = NP.≤-trans (NP.+-mono-≤ (NP.<⇒≤ lt) le) (NP.≤ᵇ⇒≤ (2 ^ 32 + 4) (2 ^ 64) _)

  -- A number of w bits, signed and back. (Said of any w: at 32 Agda would
  -- compute with 2^32.)
  signed-in : ∀ w z → mod2 w z ≡ mod2 w (signed w (mod2 w z))
  signed-in w z = trans (sym (mod2-id w (mod2-< w z))) (L.same w (mod2 w z))

-- | A word's.
word-room : ∀ {x} → x < 2 ^ 32 → x + 4 ≤ 2 ^ 64
word-room lt = far 3 lt NP.≤-refl

-- | An access's cells: as many as the width has bytes, none past 2^64.
cells : ∀ k {x} → x < 2 ^ 32 → ∃ λ n → (bits (sizeW k) ≡ suc n * 8) × (x + suc n ≤ 2 ^ 64) × (suc n ≡ bytesIn k)
cells SByte lt = 0 , refl , far 0 lt (s≤s z≤n) , refl
cells SHalf lt = 1 , refl , far 1 lt (s≤s (s≤s z≤n)) , refl
cells SWord lt = 3 , refl , far 3 lt NP.≤-refl , refl

private
  -- Of b bits, whatever the width says they are (again not to compute).
  cell : ∀ w n b {a x} → bits w ≡ b → b ≡ suc n * 8 → suc n ≤ 4 → Has a W32 x → Has (MemE w a) w (mod2 b (+ readLE 8 (suc n) m x))
  cell w n b refl e le ha = h-load w n same e (far n (below ha) le) ha

  cell8 : ∀ {a x} → Has a W32 x → Has (MemE W8 a) W8 (mod2 8 (+ readLE 8 1 m x))
  cell8 = cell W8 0 8 refl refl (s≤s z≤n)

  cell16 : ∀ {a x} → Has a W32 x → Has (MemE W16 a) W16 (mod2 16 (+ readLE 8 2 m x))
  cell16 = cell W16 1 16 refl refl (s≤s (s≤s z≤n))

  cell32 : ∀ {a x} → Has a W32 x → Has (MemE W32 a) W32 (mod2 32 (+ readLE 8 4 m x))
  cell32 = cell W32 3 32 refl refl NP.≤-refl

  signed32 : ∀ {a x} → Has a W32 x → Has (MemE W32 a) W32 (mod2 32 (signed 32 (mod2 32 (+ readLE 8 4 m x))))
  signed32 {x = x} ha = to (signed-in 32 (+ readLE 8 4 m x)) (cell32 ha)

load-has : ∀ sz sg {a x} → Has a W32 x → Has (loadE sz sg a) W32 (loaded sz sg m x)
load-has SByte false ha = h-zext 8<32 (cell8 ha)
load-has SByte true  ha = h-sext 8<32 (cell8 ha)
load-has SHalf false ha = h-zext 16<32 (cell16 ha)
load-has SHalf true  ha = h-sext 16<32 (cell16 ha)
load-has SWord false ha = cell32 ha
load-has SWord true  ha = signed32 ha

store-has : ∀ sz {e v} → Has e W32 v → Has (storeE sz e) (sizeW sz) (mod2 (8 * bytesIn sz) (+ v))
store-has SByte h = h-trunc 8<32 h
store-has SHalf h = h-trunc 16<32 h
store-has SWord h = to (sym (mod2-id 32 (below h))) h
