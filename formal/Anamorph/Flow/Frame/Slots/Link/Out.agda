-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's link, where a function's run may jump out to (plan
-- 0.16 §3, D8): the link's premise `closed` of each function, of the
-- program's check (closedTo of outOk, Slots.agda). A function's frame is
-- taken where Frame.hs gives one and step 3's rewrite of it succeeds
-- (rwFrOf, Program.hs's and Link.Comp's rwFr).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Out (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; List; Integer; if_then_else_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM; AddrMap)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn

-- the frame step 3 takes of a function, of Frame.hs's choice
rwFrOf : {Fn : Set} → SpCfg → (Fn → HM.Maybe (List Region HT.× FrameIO)) → (Fn → List Block) → Fn → HM.Maybe (List Region HT.× FrameIO)
rwFrOf sc frOf blocks f =
  HM.maybe HM.Nothing (λ (gso : List Region HT.× FrameIO) → HM.maybe HM.Nothing (λ _ → HM.Just gso) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (blocks f))) (frOf f)

-- some `ok` the function's terminators keep to (closedTo), and a target
-- it lets a run jump out to: only of a function that takes no frame,
-- and the entry of none that takes one
ClosedOut : {Fn : Set} → (Fn → HM.Maybe (List Region HT.× FrameIO)) → AddrMap Fn → (Fn → Integer) → (Fn → List Block) → Fn → Set
ClosedOut rw byE entry blocks f =
  Σ (Integer → Bool) (λ ok → (closedTo ok (entry f) (blocks f) ≡ True)
     × (∀ a → ok a ≡ True → (rw f ≡ HM.Nothing) × (∀ g → lookupM a byE ≡ HM.Just g → rw g ≡ HM.Nothing)))
