-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes' premises of the world, proved of the program's calls (plan
-- 0.16, section 3, the whole program, item 2): foldTemps's (`FoldWorld`,
-- `OwnWorld`), from what a call depends on (Sem.CallDep). What is left is
-- of the configuration: a call reads the stack pointer and sp0
-- (`callReadsOf`), and they are among the machine's registers (`lcAll`).
module Anamorph.Flow.Sem.Worlds where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcCallRd; lcClobbers; lcOverlaps)
open import Anamorph.Flow.Live.Sets using (Killed)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (done; cut; St; regs; Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.Eval using (SameOn; SameMem)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.CallDep
open import Anamorph.Flow.Sem.CallSpecs using (killed-clob; or-l; tf)
open import Anamorph.Flow.Webs using (WebCfg; wcClob; wcCallRd)
open import Anamorph.Flow.Webs.Sim using (module WebsSim)
open import Anamorph.Prim.Names.Maps using (In)
open import Data.Empty using (⊥)
open import Anamorph.Flow.Fold using (FoldCfg; fcLive)
open import Anamorph.Flow.Fold.Steps using (module FoldSteps)
open import Anamorph.Flow.Fold.Graph using (module FoldGraph)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)
open import Anamorph.Word using (mod2)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

module ProgWorlds (fc : FoldCfg) (F : Floats) (RFof : ℕ → RegFile (fcLive fc)) (FO : FloatsOK (fcLive fc) F)
  (P : Proto) (E : Env) (prog : List Func)
  (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps (fcLive fc) n → S n ≡ S m)
         → RegFile.Ok (RFof k) ρ₁ → RegFile.Ok (RFof k) ρ₂ → RegFile.Ok (RFof k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps (fcLive fc) n
              → Prog.clobB (fcLive fc) F RFof P E prog c n ≡ Prog.clobB (fcLive fc) F RFof P E prog c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry (fcLive fc) F RFof P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps (fcLive fc) n
              → (elem n (fRets f) || Prog.clobB (fcLive fc) F RFof P E prog c n) ≡ (elem m (fRets f) || Prog.clobB (fcLive fc) F RFof P E prog c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB (fcLive fc) F RFof P E prog c (regName r) ≡ True)
  (spRd  : ∀ t → regName (pSp P) ∈N lcCallRd (fcLive fc) t)
  (sp0Rd : ∀ t → sp0Name ∈N lcCallRd (fcLive fc) t)
  (spAll  : regName (pSp P) ∈N lcAll (fcLive fc))
  (sp0All : sp0Name ∈N lcAll (fcLive fc))
  -- (the calls of the function at k)
  (n k : ℕ) where
  open Prog (fcLive fc) F RFof P E prog
  open ProgOk (fcLive fc) F RFof P E prog using (done-ok)
  open CallDep (fcLive fc) F RFof P E prog okMix clobClosed retsClosed modesClob
  open FoldSteps fc F (RFof k) (callsAt n k) (callsAt n k) FO using (FoldWorld; StdGives; std-gives)
  open FoldGraph fc F (RFof k) (callsAt n k) FO using (OwnWorld)

  std-reg : ∀ ks {σ₁ σ₂} m → Killed (fcLive fc) m (lcClobbers (fcLive fc) (Std ks)) ⊎ regs σ₁ m ≡ regs σ₂ m
          → clobB (Std ks) m ≡ True ⊎ regs σ₁ m ≡ regs σ₂ m
  std-reg ks m (inj₁ k) = inj₁ (killed-clob (fcLive fc) F RFof P E prog ks m k)
  std-reg ks m (inj₂ e) = inj₂ e

  std-of : ∀ {tv gs avs ks σ₁ σ₂ σ₁′ e}
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs (Std ks) σ₂ σ₂′ e × Dep k (Std ks) σ₁ σ₂ σ₁′ σ₂′)
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs (Std ks) σ₂ σ₂′ e × StdGives ks σ₁ σ₂ σ₁′ σ₂′)
  std-of {ks = ks} {σ₁} {σ₂} (σ₂′ , d , D) = σ₂′ , d , std-gives (d-mem D) (λ m h → d-regs D m (std-reg ks {σ₁} {σ₂} m h))

  all-of : ∀ {tv gs avs c σ₁ σ₂ σ₁′ e} → (∀ m → regs σ₁ m ≡ regs σ₂ m)
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × Dep k c σ₁ σ₂ σ₁′ σ₂′)
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × ((∀ m → regs σ₁′ m ≡ regs σ₂′ m) × SameMem σ₁′ σ₂′))
  all-of hr (σ₂′ , d , D) = σ₂′ , d , (λ m → d-regs D m (inj₂ (hr m))) , d-mem D

  own-of : ∀ {tv gs avs c σ₁ σ₂ σ₁′ e}
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × Dep k c σ₁ σ₂ σ₁′ σ₂′)
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × ((∀ m → regs σ₁ m ≡ regs σ₂ m → regs σ₁′ m ≡ regs σ₂′ m) × SameMem σ₁′ σ₂′))
  own-of (σ₂′ , d , D) = σ₂′ , d , (λ m h → d-regs D m (inj₂ h)) , d-mem D

  foldWorld : FoldWorld
  foldWorld = record
    { fw-ok₁ = λ d _ → done-ok n d
    ; fw-ok₂ = λ d _ → done-ok n d
    ; fw-std = λ {t} {ks} {tv} {gs} {avs} {σ₁} {σ₂} {σ₁′} {e} _ sr sm o₂ d →
        std-of {tv} {gs} {avs} {ks} {σ₁} {σ₂} {σ₁′} {e}
          (call-dep n {k} {tv} {gs} {avs} {Std ks} {σ₁} {σ₂} {σ₁′} {e} (agree (cong (mod2 spW) (sr _ (spRd t))) (cong (mod2 spW) (sr _ (sp0Rd t))) sm) o₂ d)
    ; fw-std-cut = λ {t} {ks} {tv} {gs} {avs} {σ₁} {σ₂} {e} _ sr sm o₂ x →
        cut-dep n {k} {tv} {gs} {avs} {Std ks} {σ₁} {σ₂} {e} (agree (cong (mod2 spW) (sr _ (spRd t))) (cong (mod2 spW) (sr _ (sp0Rd t))) sm) x
    ; fw-ext = λ {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {e} hr sm o₂ d →
        all-of {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {e} hr
          (call-dep n {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {e} (agree (cong (mod2 spW) (hr _)) (cong (mod2 spW) (hr _)) sm) o₂ d)
    ; fw-ext-cut = λ {tv} {gs} {avs} {c} {σ₁} {σ₂} {e} hr sm o₂ x →
        cut-dep n {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {e} (agree (cong (mod2 spW) (hr _)) (cong (mod2 spW) (hr _)) sm) x
    }

  ownWorld : OwnWorld
  ownWorld = record
    { ow-call = λ {tv} {gs} {avs} {ks} {σ₁} {σ₂} {σ₁′} {e} sr sm o₂ d →
        own-of {tv} {gs} {avs} {Own ks} {σ₁} {σ₂} {σ₁′} {e}
          (call-dep n {k} {tv} {gs} {avs} {Own ks} {σ₁} {σ₂} {σ₁′} {e} (agree (cong (mod2 spW) (sr _ spAll)) (cong (mod2 spW) (sr _ sp0All)) sm) o₂ d)
    ; ow-cut = λ {tv} {gs} {avs} {ks} {σ₁} {σ₂} {e} sr sm o₂ x →
        cut-dep n {k} {tv} {gs} {avs} {Own ks} {σ₁} {σ₂} {e} (agree (cong (mod2 spW) (sr _ spAll)) (cong (mod2 spW) (sr _ sp0All)) sm) x
    }

-- ---------------------------------------------------------------------------
-- splitPointers's premise of the world (`WebWorld`), of the program's calls.
-- Besides the models' laws CallDep takes: the variables' file writes its
-- own name alone; the webs' clobbers are liveness's (both callClobbers in
-- the Haskell); what a call clobbers is listed, parts too; a function's
-- results are among what a call to it clobbers; and a call reads the stack
-- pointer and sp0 (`websCallRd`).

-- A call leaves what its convention does not clobber, at any depth, of
-- any program whose functions return only what they clobber.
module ProgKeep (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (prog : List Func)
  (retsClob : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True
            → Prog.clobB cfg F RFof P E prog c n ≡ True) where
  open Prog cfg F RFof P E prog

  keep-b : ∀ (b1 b2 : Bool) {σc σe σ′ m} → b2 ≡ False → (b1 ≡ True → b2 ≡ True) → LeaveB b1 b2 σc σe σ′ m → regs σ′ m ≡ regs σc m
  keep-b False False _  _ l = l
  keep-b True  False _  h l = tf (sym (h refl))
  keep-b b1    True  () h l

  keep-done : ∀ d {k tv gs avs c σ σ′ e} m → done (callsAt d k) tv gs avs c σ σ′ e → clobB c m ≡ False → regs σ′ m ≡ regs σ m
  keep-done zero    m (_ , (_ , _ , _ , ot , _) , _) h = ot m h
  keep-done (suc d) m (inj₁ (_ , (_ , _ , _ , ot , _) , _)) h = ot m h
  keep-done (suc d) {c = c} m (inj₂ (f , lk , _ , _ , _ , _ , (_ , _ , la , _))) h =
    keep-b (elem m (fRets f)) (clobB c m) h (retsClob _ f c lk m) (la m)

module ProgWebWorld (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (prog : List Func)
  (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
         → RegFile.Ok (RFof k) ρ₁ → RegFile.Ok (RFof k) ρ₂ → RegFile.Ok (RFof k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → Prog.clobB cfg F RFof P E prog c n ≡ Prog.clobB cfg F RFof P E prog c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
              → (elem n (fRets f) || Prog.clobB cfg F RFof P E prog c n) ≡ (elem m (fRets f) || Prog.clobB cfg F RFof P E prog c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB cfg F RFof P E prog c (regName r) ≡ True)
  (wc : WebCfg)
  (wFrame : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFof k) r v ρ n ≡ ρ n)
  (clobEq : ∀ c → wcClob wc c ≡ lcClobbers cfg c)
  (listed : ∀ c n → Prog.clobB cfg F RFof P E prog c n ≡ True → elem n (lcClobbers cfg c) ≡ True)
  (retsClob : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True
            → Prog.clobB cfg F RFof P E prog c n ≡ True)
  (spRdW  : ∀ t → In (pSp P) (wcCallRd wc t))
  (sp0RdW : ∀ t → In (MkReg sp0Name (regW (pSp P))) (wcCallRd wc t))
  -- (the calls of the function at k)
  (n k : ℕ) where
  open Prog cfg F RFof P E prog
  open ProgOk cfg F RFof P E prog using (done-ok)
  open CallDep cfg F RFof P E prog okMix clobClosed retsClosed modesClob
  open WebsSim cfg F (RFof k) (callsAt n k) wc using (WebWorld; WebGives; web-gives)
  open ProgKeep cfg F RFof P E prog retsClob using (keep-done)

  clob-of : ∀ c m → elem m (wcClob wc c) ≡ True → clobB c m ≡ True
  clob-of c m h = or-l {elem m (lcClobbers cfg c)} {partOfAny m (lcClobbers cfg c)} (subst (λ (l : List Name) → elem m l ≡ True) (clobEq c) h)

  not-clob2 : ∀ c m → (b : Bool) → clobB c m ≡ b → elem m (wcClob wc c) ≡ False → clobB c m ≡ False
  not-clob2 c m True  e h = tf (trans (sym (listed c m e)) (trans (cong (λ (l : List Name) → elem m l) (sym (clobEq c))) h))
  not-clob2 c m False e h = e

  not-clob : ∀ c m → elem m (wcClob wc c) ≡ False → clobB c m ≡ False
  not-clob c m h = not-clob2 c m (clobB c m) refl h

  -- A return leaves what the call does not clobber.
  web-of : ∀ {tv gs avs c σ₁ σ₂ σ₁′ e}
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × Dep k c σ₁ σ₂ σ₁′ σ₂′)
         → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ e × WebGives c σ₁′ σ₂′)
  web-of {c = c} (σ₂′ , d , D) = σ₂′ , d , web-gives (λ m h → d-regs D m (inj₁ (clob-of c m h))) (d-mem D)

  webWorld : WebWorld
  webWorld = record
    { w-frame = wFrame k
    ; w-ok    = λ d _ → done-ok n d
    ; w-keep  = λ {tv} {gs} {avs} {c} d m h → keep-done n m d (not-clob c m h)
    ; w-step  = λ {t} {tv} {gs} {avs} {c} {σ} {τ} {σ′} {e} q o₂ d →
        web-of {tv} {gs} {avs} {c} {σ} {τ} {σ′} {e}
          (call-dep n {k} {tv} {gs} {avs} {c} {σ} {τ} {σ′} {e} (agree (proj₁ (proj₂ q) _ (spRdW t)) (proj₁ (proj₂ q) _ (sp0RdW t)) (proj₁ q)) o₂ d)
    ; w-cut   = λ {t} {tv} {gs} {avs} {c} {σ} {τ} {e} q o₂ x →
        cut-dep n {k} {tv} {gs} {avs} {c} {σ} {τ} {e} (agree (proj₁ (proj₂ q) _ (spRdW t)) (proj₁ (proj₂ q) _ (sp0RdW t)) (proj₁ q)) x
    }
