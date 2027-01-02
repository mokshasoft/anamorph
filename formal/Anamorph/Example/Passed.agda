-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes' theorem (Pipeline.FrameWhole's `whole-mid`) applied to the
-- example, every premise met: from the lifted program, its frames in
-- memory, to the last version, the loop's sum and count in variables. What
-- is left is asked of the call: that step 3 holds at it (`Step3At`).
-- (The theorem is named with its arguments, not its module applied: that
-- copies the whole telescope, 2.3 GB.)
module Anamorph.Example.Passed where

-- (the whole Prelude: with its fromNat in scope a literal is `fromNat 7`,
-- without it `7`, and FrameWhole's types at the one and the other are
-- compared by running the passes)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid using (mid)
open import Anamorph.Example.Prem1 using (prem1)
open import Anamorph.Example.Prem3b using (module FSL; prem3b)
open import Anamorph.Example.Programs using (framed)
open import Anamorph.Example.Run using (G; midPrem)
open import Anamorph.Example.Versions using (framed-is)
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid)
open import Anamorph.Flow.Pipeline.FrameWhole 7 True using (module FrameWhole)

midPrem6 : FrameMid.MidPrem F Pr E cfg RFof FO refl refl ra selfPart mid FSL.prog6 G
midPrem6 = subst (λ pr → FrameMid.MidPrem F Pr E cfg RFof FO refl refl ra selfPart mid pr G) (sym framed-is) midPrem

passed : _
passed = FrameWhole.WithOk.whole-mid {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
  frOf push names model fnCfg refl [] refl taken G (prem1 G (λ _ _ _ _ → proj₁)) prem3b mid midPrem6
