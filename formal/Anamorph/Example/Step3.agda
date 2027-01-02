-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Step 3 at a call of the example's `main` from outside (`Step3At`): of
-- any argument and any number of turns, from a stack pointer of 65536, a
-- memory of bytes and registers of their widths. Every premise is met, the
-- trusted one of the runs by Example.Stack.
module Anamorph.Example.Step3 where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt; abs)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Frames
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Stack using (gs16; gs256; incS; mainS)
open import Anamorph.Example.StackCalls using (module Calls)
open import Anamorph.Flow.Target using (isSlot)
open import Anamorph.Flow.Frame.Slots 8 True using (bytesOf; localAt; slotsRewrite)
open import Anamorph.Flow.Frame.Slots.Types
open import Anamorph.Flow.Pipeline.FrameModel using (elem→In)
open import Anamorph.Flow.Pipeline.FrameWhole 7 True using (module FrameWhole)
open import Anamorph.Flow.Sem using (RegFile; St; regs)
open import Anamorph.Flow.Sem.FactsB using (all-in; all-name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Tails using (module TailsOf)
open import Anamorph.Flow.Sem.TailsB using (tailsB-ok)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

open D3 using (C1; case1; module PP)

-- What is asked of every function's frame: no slots passed, its regions
-- of a fitting width, below its entry stack pointer, none named `r0`.
regB : Region → Bool
regB g = fitsB (rgVar g) && (localAt (rgOff g) (bytesOf (rgW g)) && not ("r0" == rgName g))

Plain : List Region HT.× FrameIO → Set
Plain (gs HT., so) = (so ≡ io) × (all regB gs ≡ True)

plain-of : ∀ f gso → frOf f ≡ HM.Just gso → Plain gso
plain-of f gso = go (fEntry f == 16)
  where
    go : ∀ b → (if b then HM.Just (gs16 HT., io) else HM.Just (gs256 HT., io)) ≡ HM.Just gso → Plain gso
    go True  refl = refl , refl
    go False refl = refl , refl

plain-by2 : ∀ x gso (m : HM.Maybe (List Block)) → Plain gso → HM.maybe HM.Nothing (λ _ → HM.Just gso) m ≡ HM.Just x → Plain x
plain-by2 ._ gso (HM.Just us) p refl = p
plain-by2 x  gso HM.Nothing   p ()

plain-by : ∀ f x (m : HM.Maybe (List Region HT.× FrameIO)) → frOf f ≡ m
         → HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ _ → HM.Just gso) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) m ≡ HM.Just x → Plain x
plain-by f x (HM.Just gso) q h = plain-by2 x gso (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)) (plain-of f gso q) h
plain-by f x HM.Nothing    q ()

plain : ∀ tv r → case1 tv ≡ HM.Just r → Plain (HT.fst r HT., HT.fst (HT.snd r))
plain tv r e = let (f , _ , w) = D3.mb-just (lookupM (+ tv) PP.byEntry) r e in
  plain-by f (HT.fst r HT., HT.fst (HT.snd r)) (frOf f) refl (SC.Ok.rwFrJ taken f r w)

region : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → regB g ≡ True
region tv r e g i = all-in regB (HT.fst r) (proj₂ (plain tv r e)) i

-- ---------------------------------------------------------------------------
-- The results, among the model's names

retsB : Func → Bool
retsB f = all (λ n → elem n names) (fRets f)

rets3 : all retsB FS.prog3 ≡ True
rets3 = refl

ret-in : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → isSlot n ≡ False → In n names
ret-in tv f h n i _ = elem→In n names (all-name (λ m → elem m names) (fRets f) n (all-in retsB FS.prog3 rets3 (lookup-in fEntry (+ tv) FS.prog3 f h)) i)

tails3 : TailsOf.Of.TailsOK cfg F RFof Pr E FS.prog3
tails3 = tailsB-ok cfg FS.prog3 F RFof Pr E refl

slot-virt : ∀ a {b : Bool} → (a || b) ≡ False → b ≡ False
slot-virt False e = e

no-r0 : ∀ g → not ("r0" == rgName g) ≡ True → "r0" ≡ rgName g → ⊥
no-r0 g h q = go (subst (λ z → not ("r0" == z) ≡ True) (sym q) h)
  where
    go : not ("r0" == "r0") ≡ True → ⊥
    go ()

-- ---------------------------------------------------------------------------
-- The call: `r0` its one argument, the stack pointer 65536

args : List Arg
args = MkArg r0 (RegE r0) ∷ []

proto-in : ∀ n → (n ≡ "sp") ⊎ (⊥ ⊎ Σ Reg (λ m → Σ ℕ (λ w → In (m HT., w) [] × (n ≡ regName m)))) → In n names
proto-in ._ (inj₁ refl)                       = elem→In "sp" names refl
proto-in n  (inj₂ (inj₁ ()))
proto-in n  (inj₂ (inj₂ (_ , (_ , (() , _)))))

fresh : D3.ArgsFresh args
fresh ._ in-here tv r e g i q = no-r0 g (&&-r (localAt (rgOff g) (bytesOf (rgW g))) _ (&&-r (fitsB (rgVar g)) _ (region tv r e g i))) q
fresh _  (in-there ())

own-side : D3.NegC 16
own-side r e g i = &&-l (localAt (rgOff g) (bytesOf (rgW g))) _ (&&-r (fitsB (rgVar g)) _ (region 16 r e g i))

none-passed : ∀ {A : Set} tv r → case1 tv ≡ HM.Just r → ∀ t c kd cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd) → A
none-passed tv r e t c kd cr i = no (subst (λ so → In cr (fiStk so t c kd)) (proj₁ (plain tv r e)) i)
  where
    no : ∀ {A : Set} → In cr [] → A
    no ()

step3 : ∀ n {a σ} → PP.HoldsBytes σ → RegFile.Ok RF (regs σ) → regs σ "sp" ≡ + 65536
      → FrameWhole.WithOk.S3.Step3At {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
          frOf push names model fnCfg refl [] refl taken (suc n) 0 16 (r0 ∷ []) (a ∷ []) (Std []) σ
step3 n {a} {σ} hb ok hs =
  FrameWhole.WithOk.S3.step3At {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
    frOf push names model fnCfg refl [] refl taken
    (λ tv r e g i → fits-ok (rgVar g) (&&-l (fitsB (rgVar g)) _ (region tv r e g i)))
    refl (λ _ → refl) (≤ᵇ⇒≤ 21 32 tt)
    (λ tv r f e _ _ _ t c _ _ _ _ _ kd _ cr i → none-passed tv r e t c kd cr i)
    (λ _ _ _ ()) proto-in ret-in (λ m → slot-virt (m == "sp0")) tails3
    n 0 c0 (λ _ → False) 65536 65536 16 (r0 ∷ []) (a ∷ []) (Std []) σ (Const W32 16) (Std []) args
    hb ok fresh own-side (a ∷ [] , refl)
    (λ {σ′} {ev} d → Calls.Link.Outside.done16 FS.prog3 SC.frC (SC.Ok.closedC taken) push SC.pointedC SC.ownC SC.isC2C us16 us256
                       lk16 lk256 c0 c16 c256 _ _ _ _ _ _ _ _ (λ _ → False) 65536 65536 (Const W32 16 , (Std [] , args)) {σ} hs n {a} {σ′} {ev} d)
    (λ {ev} x → Calls.Link.Outside.cut16 FS.prog3 SC.frC (SC.Ok.closedC taken) push SC.pointedC SC.ownC SC.isC2C us16 us256
                       lk16 lk256 c0 c16 c256 _ _ _ _ _ _ _ _ (λ _ → False) 65536 65536 (Const W32 16 , (Std [] , args)) {σ} hs n {a} {ev} x)
