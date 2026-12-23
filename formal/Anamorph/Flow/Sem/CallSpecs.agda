-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Liveness's premise on a call (`CallSpec`), proved of the program's calls
-- (plan 0.16, section 3, the whole program, item 2): from states that agree
-- on what the call reads and on memory, a call gives states that agree
-- where it was so before, and on what it changes all of and its results.
-- What is left of the premise is of the configuration, for each call: the
-- call reads the stack pointer and sp0 (`callReadsOf`), sees what it
-- reads, and its results are registers it clobbers.
module Anamorph.Flow.Sem.CallSpecs where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
open import Anamorph.Word using (mod2)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcOverlaps; lcParts)
open import Anamorph.Flow.Live.Sets using (Killed; killedBy)
open import Anamorph.Flow.Sem using (World; done; cut; St; regs; Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.CallDep
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.IR.Typing using (_∶_)
open import Data.Unit.Base using (⊤)
open import Anamorph.Prim.Names.Laws using (_∈N_; bool; eqS)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

-- `||`, and two booleans.
or-l : ∀ {a b : Bool} → a ≡ True → (a || b) ≡ True
or-l refl = refl

or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
or-r True  _ = refl
or-r False h = h

or-cases : ∀ (a : Bool) {b : Bool} → (a || b) ≡ True → b ≡ True ⊎ a ≡ True
or-cases True  _ = inj₂ refl
or-cases False q = inj₁ q

tf : True ≡ False → ∀ {A : Set} → A
tf ()

module _ (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (prog : List Func) where
  open Prog cfg F RFof P E prog using (partOfAny; clobB)

  -- A part of a register among rs is a part of one of them.
  part-any2 : ∀ n r x xs → (r == x) ≡ True ⊎ (r == x) ≡ False → elem r xs ≡ True ⊎ (r == x) ≡ True
            → elem n (lcParts cfg r) ≡ True → (elem n (lcParts cfg x) || partOfAny n xs) ≡ True
  part-any : ∀ n r xs → elem r xs ≡ True → elem n (lcParts cfg r) ≡ True → partOfAny n xs ≡ True
  part-any n r []       () p
  part-any n r (x ∷ xs) h  p = part-any2 n r x xs (bool (r == x)) (or-cases (r == x) h) p
  part-any2 n r x xs (inj₁ e) _         p = or-l (subst (λ z → elem n (lcParts cfg z) ≡ True) (eqS r x e) p)
  part-any2 n r x xs (inj₂ e) (inj₁ q)  p = or-r (elem n (lcParts cfg x)) (part-any n r xs q p)
  part-any2 n r x xs (inj₂ e) (inj₂ e′) p = tf (trans (sym e′) e)

  killed-clob : ∀ ks n → Killed cfg n (lcClobbers cfg (Std ks)) → clobB (Std ks) n ≡ True
  killed-clob ks n (killedBy r hr hp) = or-r (elem n (lcClobbers cfg (Std ks))) (part-any n r (lcClobbers cfg (Std ks)) hr hp)

module CallSpecOf (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (prog : List Func)
  (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
         → RegFile.Ok (RFof k) ρ₁ → RegFile.Ok (RFof k) ρ₂ → RegFile.Ok (RFof k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → Prog.clobB cfg F RFof P E prog c n ≡ Prog.clobB cfg F RFof P E prog c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
              → (elem n (fRets f) || Prog.clobB cfg F RFof P E prog c n) ≡ (elem m (fRets f) || Prog.clobB cfg F RFof P E prog c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB cfg F RFof P E prog c (regName r) ≡ True)
  -- the liveness's own configuration (the program's, or framePass's
  -- second step's), naming what calls clobber as the program's does, and
  -- its file of the function at k (whose calls these are)
  (cfgA : LiveCfg) (k : ℕ) (rfA : RegFile cfgA)
  (okTo : ∀ ρ → RegFile.Ok rfA ρ → RegFile.Ok (RFof k) ρ) (okFrom : ∀ ρ → RegFile.Ok (RFof k) ρ → RegFile.Ok rfA ρ)
  (clobA : ∀ c → lcClobbers cfgA c ≡ lcClobbers cfg c) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x)
  (n : ℕ) where
  open Prog cfg F RFof P E prog
  open CallDep cfg F RFof P E prog okMix clobClosed retsClosed modesClob
  open Steps cfgA F rfA (callsAt n k) (callsAt n k) using (CallSpec; CallGives; gives-ok; callReads; argNames; resNames; resRegs; ResFacts; CallKills; kills-std; CallsOK; AllCalls; calls-[]; calls-∷)

  kills-clob : ∀ c m → CallKills c m → clobB c m ≡ True
  kills-clob (Std ks) m (kills-std (killedBy r hr hp)) =
    killed-clob cfg F RFof P E prog ks m (killedBy r (subst (λ l → r ∈N l) (clobA (Std ks)) hr) (subst (λ l → m ∈N l) (partsA r) hp))

  gives-reg : ∀ {c was σ₁ σ₂} m → (∀ m → m ∈N resRegs was → clobB c m ≡ True)
            → m ∈N resRegs was ⊎ CallKills c m ⊎ regs σ₁ m ≡ regs σ₂ m → clobB c m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
  gives-reg m rc (inj₁ r)        = inj₁ (rc m r)
  gives-reg {c} m rc (inj₂ (inj₁ k)) = inj₁ (kills-clob c m k)
  gives-reg m rc (inj₂ (inj₂ e)) = inj₂ e

  gives-of : ∀ {c was σ₁ σ₂ σ₁′ σ₂′} → (∀ m → m ∈N resRegs was → clobB c m ≡ True) → Dep k c σ₁ σ₂ σ₁′ σ₂′
           → CallGives c was σ₁ σ₂ σ₁′ σ₂′
  gives-of {c} {was} {σ₁} {σ₂} rc D = gives-ok (d-mem D) (okFrom _ (d-ok₁ D)) (okFrom _ (d-ok₂ D)) (λ m h → d-regs D m (gives-reg {c} {was} {σ₁} {σ₂} m rc h))

  step-of : ∀ {tv gs avs c was σ₁ σ₂ σ₁′ ev} → (∀ m → m ∈N resRegs was → clobB c m ≡ True)
          → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
          → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ ev HT.× CallGives c was σ₁ σ₂ σ₁′ σ₂′)
  step-of {c = c} {was} rc (σ₂′ , d , D) = σ₂′ , (d HT., gives-of {c} {was} rc D)

  -- Liveness's premise, of one call of the program.
  callSpec : ∀ t c args was → (∀ m → m ∈N argNames t args → m ∈N callReads t c args)
           → regName (pSp P) ∈N callReads t c args → sp0Name ∈N callReads t c args
           → (∀ m → m ∈N resRegs was → clobB c m ≡ True) → ResFacts was → CallSpec t c args was
  callSpec t c args was se sp sp0 rc rf = record
    { sees  = se
    ; resFacts = rf
    ; stepC = λ {tv} {avs} {σ₁} {σ₂} {σ₁′} {ev} et so sm o₁ o₂ d →
        step-of {tv} {map argReg args} {avs} {c} {was} {σ₁} {σ₂} {σ₁′} {ev} rc
          (call-dep n {k} {tv} {map argReg args} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} (agree (cong (mod2 spW) (so _ sp)) (cong (mod2 spW) (so _ sp0)) sm) (okTo _ o₂) d)
    ; cutC  = λ {tv} {avs} {σ₁} {σ₂} {ev} et so sm o₁ o₂ x →
        cut-dep n {k} {tv} {map argReg args} {avs} {c} {σ₁} {σ₂} {ev} (agree (cong (mod2 spW) (so _ sp)) (cong (mod2 spW) (so _ sp0)) sm) x }

  -- What the configuration says of each statement of a block, for
  -- liveness's premise of all of them: an assignment's types; a call's
  -- facts, as callSpec takes them.
  CallFacts : Stmt → Set
  CallFacts (Call t c args was) = (∀ m → m ∈N argNames t args → m ∈N callReads t c args)
                                × (regName (pSp P) ∈N callReads t c args) × (sp0Name ∈N callReads t c args)
                                × (∀ m → m ∈N resRegs was → clobB c m ≡ True) × ResFacts was
  CallFacts (Assign r e)        = e ∶ regW r
  CallFacts (Store _ _)         = ⊤
  CallFacts Ret                 = ⊤
  CallFacts (Goto _)            = ⊤
  CallFacts (IfGoto _ _)        = ⊤
  CallFacts (Switch _ _)        = ⊤
  CallFacts (Intrinsic _)       = ⊤
  CallFacts (Comment _)         = ⊤
  CallFacts (Todo _ _)          = ⊤

  call-ok : ∀ s → CallFacts s → CallsOK s
  call-ok (Call t c args was) (se , sp , sp0 , rc , rf) = callSpec t c args was se sp sp0 rc rf
  call-ok (Assign r e)        h = h
  call-ok (Store _ _)         h = h
  call-ok Ret                 h = h
  call-ok (Goto _)            h = h
  call-ok (IfGoto _ _)        h = h
  call-ok (Switch _ _)        h = h
  call-ok (Intrinsic _)       h = h
  call-ok (Comment _)         h = h
  call-ok (Todo _ _)          h = h

  all-calls : ∀ ss → (∀ s → In s ss → CallFacts s) → AllCalls ss
  all-calls []       h = calls-[]
  all-calls (s ∷ ss) h = calls-∷ (call-ok s (h s in-here)) (all-calls ss (λ s′ i → h s′ (in-there i)))
