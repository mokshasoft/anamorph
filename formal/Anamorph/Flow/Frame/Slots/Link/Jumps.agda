-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's link, the jumps out: a run that
-- leaves its function jumps to a target its terminators name (or to its
-- entry, where that is no block). Where each such target passes ok
-- (Slots.closedTo), so does the one a run jumps to.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Jumps (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; List; []; _∷_; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)
open import Data.Empty using (⊥)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In)
open import Anamorph.Flow.Target using (byAddr; LiveCfg)
open import Anamorph.Flow.Sem using (St; Floats; RegFile; World)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fOut; fRet; fEnd; fCut; goTo)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (&&-l; &&-r; all-in)

module Jumps (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wd : World) (ok : Integer → Bool) where
  open Graph cfg F RF Wd

  -- the target a run that ends jumping out jumps to
  OutOk : Final → Set
  OutOk (fOut a _) = ok a ≡ True
  OutOk (fRet _ _) = HP.⊤
  OutOk (fEnd _)   = HP.⊤
  OutOk fCut       = HP.⊤

  mutual
    arm-to : ∀ bs (arms : List (List Integer HT.× Integer)) v a → armFor arms v ≡ HM.Just a
           → all (λ x → blockAt bs (HT.snd x) || ok (HT.snd x)) arms ≡ True → (blockAt bs a || ok a) ≡ True
    arm-to bs ((ks HT., t) ∷ arms) v a e h =
      arm-to2 bs (HP.elem v ks) t arms v a e (&&-l (blockAt bs t || ok t) _ h) (&&-r (blockAt bs t || ok t) _ h)

    arm-to2 : ∀ bs (b : Bool) t (arms : List (List Integer HT.× Integer)) v a → (HP.if b then HM.Just t else armFor arms v) ≡ HM.Just a
            → (blockAt bs t || ok t) ≡ True → all (λ x → blockAt bs (HT.snd x) || ok (HT.snd x)) arms ≡ True → (blockAt bs a || ok a) ≡ True
    arm-to2 bs True  t arms v .t refl ht _  = ht
    arm-to2 bs False t arms v a  e    _  ha = arm-to bs arms v a e ha

  else-to : ∀ bs (m : HM.Maybe Integer) other a → orElse m other ≡ HM.Just a
          → (m ≡ HM.Just a → (blockAt bs a || ok a) ≡ True) → HM.maybe True (λ o → blockAt bs o || ok o) other ≡ True → (blockAt bs a || ok a) ≡ True
  else-to bs (HM.Just t) other .t refl k _ = k refl
  else-to bs HM.Nothing (HM.Just o) .o refl k h = h

  go-to : ∀ bs {σ t a} → Go σ t (goTo a) → termTo ok bs t ≡ True → (blockAt bs a || ok a) ≡ True
  go-to bs gFall h = h
  go-to bs gGoto h = h
  go-to bs (gIfT {g = g} _) h = &&-l (blockAt bs g || ok g) _ h
  go-to bs (gIfF {g = g} _) h = &&-r (blockAt bs g || ok g) _ h
  go-to bs (gSw {cs = MkCases arms other} {v = v} {a = a} _ k) h =
    else-to bs (armFor arms (+ v)) other a k (λ e → arm-to bs arms (+ v) a e (&&-l _ _ h))
      (&&-r (all (λ x → blockAt bs (HT.snd x) || ok (HT.snd x)) arms) _ h)

  -- no block there: ok
  nb : ∀ bs a → lookupM a (byAddr bs) ≡ HM.Nothing → (blockAt bs a || ok a) ≡ True → ok a ≡ True
  nb bs a h m = subst (λ z → (isJust z || ok a) ≡ True) h m

  mutual
    out-ok : ∀ bs {a σ e fin} → Runs bs a σ e fin → (blockAt bs a || ok a) ≡ True → all (λ b → termTo ok bs (bTerm b)) bs ≡ True → OutOk fin
    out-ok bs rCut          _ _ = HP.tt
    out-ok bs (rStop h x)   _ _ = HP.tt
    out-ok bs (rStopIn h c) _ _ = HP.tt
    out-ok bs {a} (rOut h)  m _ = nb bs a h m
    out-ok bs {a} (rBlock {b = b} h x go th) m al = out-th bs go th (all-in (λ b → termTo ok bs (bTerm b)) bs al (lookup-in bStart a bs b h)) al

    out-th : ∀ bs {σ t nx e fin} → Go σ t nx → Then bs nx σ e fin → termTo ok bs t ≡ True → all (λ b → termTo ok bs (bTerm b)) bs ≡ True → OutOk fin
    out-th bs go (tTo r) ti al = out-ok bs r (go-to bs go ti) al
    out-th bs go tRet    _  _  = HP.tt
    out-th bs go tEnd    _  _  = HP.tt
