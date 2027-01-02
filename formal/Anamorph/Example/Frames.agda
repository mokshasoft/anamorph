-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What step 3 finds and makes of the example's two functions: the frame
-- of each and its rewrite (apart, as the rewrite is run here).
module Anamorph.Example.Frames where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt; abs)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Stack using (gs16; gs256; incS; mainS)
open import Anamorph.Flow.Frame.Slots 8 True using (slotsRewrite)
open import Anamorph.Flow.Frame.Slots.Link.Defs 7 True using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Types
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)

module D3 = SlotsDefs cfg F RFof Pr refl E FS.prog3 sc SC.frC (SC.Ok.closedC taken) push SC.pointedC SC.ownC SC.isC2C
  using (C1; case1; mb-just; rwOf; rwOf-def; ArgsFresh; NegC; module PP)
open D3 using (C1; case1; module PP)

-- ---------------------------------------------------------------------------
-- What step 3 makes of each function

lk16 : lookupM (+ 16) PP.byEntry ≡ HM.Just mainS
lk16 = refl

lk256 : lookupM (+ 256) PP.byEntry ≡ HM.Just incS
lk256 = refl

fromJ : HM.Maybe (List Block) → List Block
fromJ = HM.maybe [] (λ x → x)

-- (opaque: read through `c16` and `c256` alone)
opaque
  us16 us256 : List Block
  us16  = fromJ (slotsRewrite sc gs16 io (fBlocks mainS))
  us256 = fromJ (slotsRewrite sc gs256 io (fBlocks incS))

-- its choice and its rewrite, each run once
rw-of : ∀ f {m : HM.Maybe (List Region HT.× FrameIO)} {gs} → SC.frC f ≡ m → m ≡ HM.Just (gs HT., io)
      → slotsRewrite sc gs io (fBlocks f) ≡ HM.Just (fromJ (slotsRewrite sc gs io (fBlocks f)))
      → D3.rwOf f ≡ HM.Just (gs HT., (io HT., fromJ (slotsRewrite sc gs io (fBlocks f))))
rw-of f {gs = gs} e refl r =
  trans (D3.rwOf-def f)
    (trans (cong (HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)))) e)
           (cong (HM.maybe HM.Nothing (λ us → HM.Just (gs HT., (io HT., us)))) r))

c0 : case1 0 ≡ HM.Nothing
c0 = refl

opaque
  unfolding us16
  c16 : case1 16 ≡ HM.Just (gs16 HT., (io HT., us16))
  c16 = trans (cong (HM.maybe HM.Nothing D3.rwOf) lk16) (rw-of mainS (SC.Ok.frC-eq taken mainS) refl refl)

  c256 : case1 256 ≡ HM.Just (gs256 HT., (io HT., us256))
  c256 = trans (cong (HM.maybe HM.Nothing D3.rwOf) lk256) (rw-of incS (SC.Ok.frC-eq taken incS) refl refl)
