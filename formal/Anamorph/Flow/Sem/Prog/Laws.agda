-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Facts of Flow.Sem.Prog's calls, of every register file: what a call's
-- writes give from two callers, what one return gives, and that a call
-- leaves a state that can be.
module Anamorph.Flow.Sem.Prog.Laws where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; filter; map; ⊥)
open import Haskell.Prim.List using (map; filter)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Anamorph.IR.Eval using (module Meaning)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (trans; subst; sym; cong; refl)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_; _^_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Bool.Base as DB
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
open import Anamorph.Flow.Target using (isSlot; lcAll; lcClobbers; lcOverlaps; lcParts; lcRegAt; LiveCfg; nameOff)
open import Anamorph.Prim.Names.Laws using (eqS)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there; keyed)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Flow.Sem using (World; done; cut; St; st; regs; bytes; Floats; RegFile; module RegFile; Event; ECall; storeAt; Name; module RunCore; mach)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Anamorph.Flow.Sem.Laws using (storeAt-same)
open import Anamorph.Flow.Sem.Prog

ps-m : ∀ cp w s (g : Reg) v (m : Maybe ℤ) {ν ν′ : ℕ → ℤ} → (∀ a → ν a ≡ ν′ a)
     → ∀ a → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
           ≡ maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν′) ν′ m a
ps-m cp w s g v nothing  h a = h a
ps-m cp w s g v (just o) h a = storeAt-same cp _ _ h (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v a

-- of memory's contents
putSlots-cong : ∀ cp w {s s′} (gs : List Reg) (vs : List ℕ) {μ μ′ : ℕ → ℤ} → s ≡ s′ → (∀ a → μ a ≡ μ′ a)
              → ∀ a → putSlotsW cp w s gs vs μ a ≡ putSlotsW cp w s′ gs vs μ′ a
putSlots-cong cp w {s} (g ∷ gs) (v ∷ vs) refl h a = ps-m cp w s g v (slotOffOf (regName g)) (putSlots-cong cp w gs vs refl h) a
putSlots-cong cp w (g ∷ gs) []       refl h a = h a
putSlots-cong cp w []       _        refl h a = h a

-- What the clobbered registers' writes give, of every file's laws: a name
-- no write reaches is as it was, each name from that name alone, and a
-- name a clobbered register wholly covers from nothing. So from a
-- caller's state after a call, another caller's is the same writes from
-- its own (`after`): alike where the call clobbers a name wholly or the
-- callers were alike, its own where no write reaches.
module ProgWrites (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog

  wb-local : ∀ k f ms ρ ρ′ n → ρ n ≡ ρ′ n → writesBy k f ms ρ n ≡ writesBy k f ms ρ′ n
  wb-local k f []       ρ ρ′ n h = h
  wb-local k f (m ∷ ms) ρ ρ′ n h =
    RegFile.local (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n (wb-local k f ms ρ ρ′ n h)

  wb-ok : ∀ k f ms ρ → OkAt k ρ → OkAt k (writesBy k f ms ρ)
  wb-ok k f []       ρ ok = ok
  wb-ok k f (m ∷ ms) ρ ok = RegFile.write-ok (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (wb-ok k f ms ρ ok)

  mutual
    wb-frame : ∀ k f ms ρ n → anyOv n ms ≡ False → writesBy k f ms ρ n ≡ ρ n
    wb-frame k f []       ρ n h = refl
    wb-frame k f (m ∷ ms) ρ n h = wbf k f m ms ρ n (memberN n (lcOverlaps cfg m)) refl h

    wbf : ∀ k f m ms ρ n (b : Bool) → memberN n (lcOverlaps cfg m) ≡ b → (b || anyOv n ms) ≡ False
        → writesBy k f (m ∷ ms) ρ n ≡ ρ n
    wbf k f m ms ρ n False e h = trans (RegFile.frame (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) n e) (wb-frame k f ms ρ n h)
    wbf k f m ms ρ n True  e ()

  mutual
    wb-covers : ∀ k f ms ρ ρ′ n → partOfAny n ms ≡ True → writesBy k f ms ρ n ≡ writesBy k f ms ρ′ n
    wb-covers k f []       ρ ρ′ n ()
    wb-covers k f (m ∷ ms) ρ ρ′ n h = wbc k f m ms ρ ρ′ n (elem n (lcParts cfg m)) refl h

    wbc : ∀ k f m ms ρ ρ′ n (b : Bool) → elem n (lcParts cfg m) ≡ b → (b || partOfAny n ms) ≡ True
        → writesBy k f (m ∷ ms) ρ n ≡ writesBy k f (m ∷ ms) ρ′ n
    wbc k f m ms ρ ρ′ n True  e h = RegFile.covers (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n e
    wbc k f m ms ρ ρ′ n False e h =
      RegFile.local (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n (wb-covers k f ms ρ ρ′ n h)

  -- Written what they read, the registers change nothing.
  wb-self : ∀ k f ms ρ → OkAt k ρ
          → (∀ m → In m ms → RegFile.Fits (RFof k) (clobReg m) × (mod2 (bits (regW (clobReg m))) (ρ m) ≡ f m))
          → ∀ n → writesBy k f ms ρ n ≡ ρ n
  wb-self k f []       ρ ok h n = refl
  wb-self k f (m ∷ ms) ρ ok h n =
    trans (RegFile.write-self (RFof k) (clobReg m) (writesBy k f ms ρ) (f m) n (wb-ok k f ms ρ ok) (proj₁ (h m in-here))
             (trans (cong (mod2 (bits (regW (clobReg m)))) (wb-self k f ms ρ ok (λ x i → h x (in-there i)) m)) (proj₂ (h m in-here))))
          (wb-self k f ms ρ ok (λ x i → h x (in-there i)) n)

  -- A register listed is among its own parts (the configuration's: each
  -- name's parts list it first), so what is listed is covered.
  mutual
    listed-part : (∀ n → n ∈N lcParts cfg n) → ∀ n ms → elem n ms ≡ True → partOfAny n ms ≡ True
    listed-part sp n []       ()
    listed-part sp n (m ∷ ms) h = lp2 sp n m ms (n == m) refl h

    lp2 : (∀ n → n ∈N lcParts cfg n) → ∀ n m ms (b : Bool) → (n == m) ≡ b → (b || elem n ms) ≡ True → partOfAny n (m ∷ ms) ≡ True
    lp2 sp n m ms True  e h = subst (λ x → (x || partOfAny n ms) ≡ True) (sym (subst (λ z → elem n (lcParts cfg z) ≡ True) (eqS n m e) (sp n))) refl
    lp2 sp n m ms False e h = pa-r (elem n (lcParts cfg m)) (listed-part sp n ms h)

    pa-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
    pa-r True  h = refl
    pa-r False h = h

  clob-b : (∀ n → n ∈N lcParts cfg n) → ∀ n ms (b : Bool) → elem n ms ≡ b → (b || partOfAny n ms) ≡ True → partOfAny n ms ≡ True
  clob-b sp n ms True  e h = listed-part sp n ms e
  clob-b sp n ms False e h = h

  clob-covers : (∀ n → n ∈N lcParts cfg n) → ∀ c n → clobB c n ≡ True → partOfAny n (lcClobbers cfg c) ≡ True
  clob-covers sp c n h = clob-b sp n (lcClobbers cfg c) (elem n (lcClobbers cfg c)) refl h

  -- Another caller's state after the call: the same writes from its own.
  after : ℕ → Conv → (Name → ℕ) → St → St → St
  after k c f τc σ′ = st (clobWrites k c f (regs τc)) (bytes σ′)

  after-regs : ∀ k c f τc σ′ → CallRegs k c τc (after k c f τc σ′)
  after-regs k c f τc σ′ = f , λ n → refl

  after-ok : ∀ k c f τc σ′ → OkAt k (regs τc) → OkAt k (regs (after k c f τc σ′))
  after-ok k c f τc σ′ ok = wb-ok k f (lcClobbers cfg c) (regs τc) ok

  after-keep : ∀ k c f τc σ′ n → touchB c n ≡ False → regs (after k c f τc σ′) n ≡ regs τc n
  after-keep k c f τc σ′ n h = wb-frame k f (lcClobbers cfg c) (regs τc) n h

  -- what no write reaches, a call leaves
  regs-keep : ∀ {k c σc σ′} → CallRegs k c σc σ′ → ∀ n → touchB c n ≡ False → regs σ′ n ≡ regs σc n
  regs-keep {k} {c} {σc} (f , eq) n h = trans (eq n) (wb-frame k f (lcClobbers cfg c) (regs σc) n h)

  module Same (sp : ∀ n → n ∈N lcParts cfg n) {k c σc σ′} (R : CallRegs k c σc σ′) (τc : St) where
    τ′ : St
    τ′ = after k c (proj₁ R) τc σ′

    -- a name the call wholly clobbers, alike
    same-clob : ∀ n → clobB c n ≡ True → regs σ′ n ≡ regs τ′ n
    same-clob n h = trans (proj₂ R n) (wb-covers k (proj₁ R) (lcClobbers cfg c) (regs σc) (regs τc) n (clob-covers sp c n h))

    -- a name the callers had alike, alike
    same-agree : ∀ n → regs σc n ≡ regs τc n → regs σ′ n ≡ regs τ′ n
    same-agree n h = trans (proj₂ R n) (wb-local k (proj₁ R) (lcClobbers cfg c) (regs σc) (regs τc) n h)

    same-or : ∀ n → clobB c n ≡ True ⊎ regs σc n ≡ regs τc n → regs σ′ n ≡ regs τ′ n
    same-or n (inj₁ h) = same-clob n h
    same-or n (inj₂ h) = same-agree n h

    -- the modes it clobbers, as they were set
    same-modes : ModesAfter c σ′ → ModesAfter c τ′
    same-modes mi r v i cl = trans (cong (mod2 (bits (regW r))) (sym (same-clob (regName r) cl))) (mi r v i cl)

    -- what an external call sets, read alike
    ss-b : ∀ r v (b : Bool) → clobB c (regName r) ≡ b → (DB.if b then ReadsAs r v σ′ else ⊤) → (DB.if b then ReadsAs r v τ′ else ⊤)
    ss-b r v True  e q = trans (cong (mod2 (bits (regW r))) (sym (same-clob (regName r) e))) q
    ss-b r v False e q = tt

    same-sets : ∀ xs → SetsIn c xs σ′ → SetsIn c xs τ′
    same-sets []                  h       = tt
    same-sets ((r HT., v) ∷ rest) (h , t) = ss-b r v (clobB c (regName r)) refl h , same-sets rest t

-- From callers the same and callees that agree on what they return, and
-- memory: what one return gives, the other can give, the same.
module LeaveSame (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog using (Leave; Above; spW; clobB; CallRegs; clobWrites)
  open ProgWrites cfg F RFof P E prog using (wb-local)

  above-same : ∀ {b b′} a → mod2 spW b ≡ mod2 spW b′ → Above b′ a → Above b a
  above-same {b} {b′} a hb h =
    subst (λ x → DB.if pDown P then x ℕ.≤ a else a ℕ.< x) (sym hb) h

  leave-same : ∀ {k c rs b b′ σ τ σe τe σ′} → mod2 spW b ≡ mod2 spW b′ → (∀ n → regs σ n ≡ regs τ n) → (∀ n → elem n rs ≡ True → regs σe n ≡ regs τe n)
             → (∀ a → bytes σe a ≡ bytes τe a) → Leave k c rs b σ σe σ′ → Leave k c rs b′ τ τe σ′
  leave-same {k} {c} {rs} {b} {b′} {σ} {τ} hb hc hr hm (m , ok , at , mi) =
    (λ a h → trans (m a (above-same {b} {b′} a hb h)) (hm a)) , ok ,
    ((proj₁ (proj₁ at) , λ n → trans (proj₂ (proj₁ at) n) (wb-local k (proj₁ (proj₁ at)) (lcClobbers cfg c) (regs σ) (regs τ) n (hc n))) ,
     (λ n e cl → trans (proj₂ at n e cl) (hr n e))) , mi

-- A call of the program leaves a state that can be.
module ProgOk (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog

  done-ok : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → OkAt k (regs σ′)
  done-ok zero    (_ , (_ , ok , _) , _)             = ok
  done-ok (suc n) (inj₁ (_ , (_ , ok , _) , _))      = ok
  done-ok (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , ok , _))) = ok

  -- After a call the convention's mode registers it clobbers hold its modes.
  done-modes : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → ModesAfter c σ′
  done-modes zero    (_ , (_ , _ , _ , _ , mi , _) , _)        = mi
  done-modes (suc n) (inj₁ (_ , (_ , _ , _ , _ , mi , _) , _)) = mi
  done-modes (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , _ , _ , mi , _))) = mi

  -- After a call memory holds bytes.
  done-bytes : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → HoldsBytes σ′
  done-bytes zero    (_ , (_ , _ , _ , _ , _ , hb) , _)        = hb
  done-bytes (suc n) (inj₁ (_ , (_ , _ , _ , _ , _ , hb) , _)) = hb
  done-bytes (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , _ , _ , _ , hb))) = hb
