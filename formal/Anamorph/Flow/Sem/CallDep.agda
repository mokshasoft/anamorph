-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a call of the program depends on (plan 0.16, section 3, the whole
-- program, item 2): its arguments' values, the stack pointer and sp0 where
-- the callee's frame starts, and memory. From two callers that agree on
-- the stack pointer, sp0 and memory, what a call gives the one it gives
-- the other: the same memory, and every register the same where the
-- callers were, or where the call clobbers it. The callee is started from
-- the same state (`Enter` reads nothing else of the caller), runs the same
-- body, and the return keeps each caller's own registers.
--
-- The premises are laws of the register model and of the convention,
-- for section 3's item 6 and check (1): a state that can be stays one
-- mixed from two along a set the overlaps do not cross (`okMix`); what a
-- convention clobbers (`clobClosed`) and what a function returns with it
-- (`retsClosed`) are such sets.
module Anamorph.Flow.Sem.CallDep where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2--ˡ)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcOverlaps)
open import Anamorph.Flow.Sem using (World; done; cut; St; st; regs; bytes; Floats; RegFile; module RegFile; Name; Event; storeAt; storeAt-same)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

module CallDep (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (prog : List Func)
  (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
         → RegFile.Ok (RFof k) ρ₁ → RegFile.Ok (RFof k) ρ₂ → RegFile.Ok (RFof k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → Prog.clobB cfg F RFof P E prog c n ≡ Prog.clobB cfg F RFof P E prog c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
              → (elem n (fRets f) || Prog.clobB cfg F RFof P E prog c n) ≡ (elem m (fRets f) || Prog.clobB cfg F RFof P E prog c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB cfg F RFof P E prog c (regName r) ≡ True) where
  open Prog cfg F RFof P E prog

  -- Two callers alike where a call reads them.
  record Agree (σ₁ σ₂ : St) : Set where
    constructor agree
    field
      a-sp  : mod2 spW (regs σ₁ (regName (pSp P))) ≡ mod2 spW (regs σ₂ (regName (pSp P)))
      a-sp0 : mod2 spW (regs σ₁ sp0Name) ≡ mod2 spW (regs σ₂ sp0Name)
      a-mem : SameMem σ₁ σ₂
  open Agree public

  -- What the call gives them (callers of the function at k).
  record Dep (k : ℕ) (c : Conv) (σ₁ σ₂ σ₁′ σ₂′ : St) : Set where
    constructor dep
    field
      d-mem  : SameMem σ₁′ σ₂′
      d-ok₁  : OkAt k (regs σ₁′)
      d-ok₂  : OkAt k (regs σ₂′)
      d-regs : ∀ n → clobB c n ≡ True ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
  open Dep public

  -- The second caller's state after the call: the first's where S holds,
  -- else its own; memory the first's.
  mix : (Name → Bool) → St → St → St
  mix S σ₁′ σ₂ = st (λ m → DB.if S m then regs σ₁′ m else regs σ₂ m) (bytes σ₁′)

  -- -------------------------------------------------------------------------
  -- The entry

  -- (the stack pointer and sp0 are read at the stack pointer's width)
  mod2-add-cong : ∀ w {a a′} b → mod2 w a ≡ mod2 w a′ → mod2 w (a ℤ.+ b) ≡ mod2 w (a′ ℤ.+ b)
  mod2-add-cong w {a} {a′} b h = trans (sym (mod2-+ˡ w a b)) (trans (cong (λ z → mod2 w (+ z ℤ.+ b)) h) (mod2-+ˡ w a′ b))

  mod2-sub-cong : ∀ w {a a′} b → mod2 w a ≡ mod2 w a′ → mod2 w (a ℤ.- b) ≡ mod2 w (a′ ℤ.- b)
  mod2-sub-cong w {a} {a′} b h = trans (sym (mod2--ˡ w a b)) (trans (cong (λ z → mod2 w (+ z ℤ.- b)) h) (mod2--ˡ w a′ b))

  cb-m : ∀ (m : HM.Maybe ℕ) {x x′ y y′} → mod2 spW x ≡ mod2 spW x′ → mod2 spW y ≡ mod2 spW y′
       → mod2 spW (HM.maybe x (λ d → y ℤ.+ s64 d) m) ≡ mod2 spW (HM.maybe x′ (λ d → y′ ℤ.+ s64 d) m)
  cb-m HM.Nothing  hx hy = hx
  cb-m (HM.Just d) {y = y} {y′} hx hy = mod2-add-cong spW {y} {y′} (s64 d) hy

  es-b : ∀ (b : Bool) {x x′} k → mod2 spW x ≡ mod2 spW x′
       → mod2 spW (DB.if b then x ℤ.- k else x ℤ.+ k) ≡ mod2 spW (DB.if b then x′ ℤ.- k else x′ ℤ.+ k)
  es-b True  {x} {x′} k h = mod2-sub-cong spW {x} {x′} k h
  es-b False {x} {x′} k h = mod2-add-cong spW {x} {x′} k h

  entrySp-agree : ∀ {σ₁ σ₂} args avs c → Agree σ₁ σ₂ → entrySp σ₁ args avs c ≡ entrySp σ₂ args avs c
  entrySp-agree {σ₁} {σ₂} args avs c A =
    es-b (pDown P) {callerBase σ₁ args avs} {callerBase σ₂ args avs} (+ pPush P c)
      (cb-m (depthOf args avs) {spOf σ₁} {spOf σ₂} {regs σ₁ sp0Name} {regs σ₂ sp0Name} (a-sp A) (a-sp0 A))

  base-agree : ∀ {σ₁ σ₂} args avs → Agree σ₁ σ₂ → mod2 spW (callerBase σ₁ args avs) ≡ mod2 spW (callerBase σ₂ args avs)
  base-agree {σ₁} {σ₂} args avs A =
    cb-m (depthOf args avs) {spOf σ₁} {spOf σ₂} {regs σ₁ sp0Name} {regs σ₂ sp0Name} (a-sp A) (a-sp0 A)

  store-b : ∀ (b : Bool) w {e e′} v {μ μ′ : ℕ → ℤ} → e ≡ e′ → (∀ a → μ a ≡ μ′ a)
          → ∀ a → (DB.if b then storeAt w e v μ else μ) a ≡ (DB.if b then storeAt w e′ v μ′ else μ′) a
  store-b True  w {e} v refl hm a = storeAt-same _ _ hm w e v a
  store-b False w v refl hm a = hm a

  enterMem-agree : ∀ tv args avs c {σ₁ σ₂} → Agree σ₁ σ₂ → ∀ a → enterMem tv σ₁ args avs c a ≡ enterMem tv σ₂ args avs c a
  enterMem-agree tv args avs c A a =
    store-b (0 <ᵇ pPush P c) (8 ℕ.* pPush P c) (raOf E tv) (entrySp-agree args avs c A) (a-mem A) a

  enter-agree : ∀ {tv args avs c σ₁ σ₂ σi} → Agree σ₁ σ₂ → Enter tv σ₁ args avs c σi → Enter tv σ₂ args avs c σi
  enter-agree {tv} {args} {avs} {c} {σi = σi} A (eb , ok , ai , rs , r0 , li , mi , ps) =
    (λ a → trans (eb a) (enterMem-agree tv args avs c A a)) , ok , ai ,
    subst (λ e → ReadsAs (pSp P) e σi) (entrySp-agree args avs c A) rs ,
    subst (λ e → ReadsAs sp0R e σi) (entrySp-agree args avs c A) r0 , li , mi ,
    subst (λ e → pStack P e ≡ True) (entrySp-agree args avs c A) ps

  -- (the mode registers, taken from the first state)
  or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
  or-r True  _ = refl
  or-r False h = h

  mb : ∀ (b : Bool) {σ₁′ σ₂ : St} r v → b ≡ True → ReadsAs r v σ₁′
     → mod2 (bits (regW r)) (DB.if b then regs σ₁′ (regName r) else regs σ₂ (regName r)) ≡ v
  mb True r v refl h = h

  modes-mix : ∀ (S : Name → Bool) {σ₁′ σ₂} → (∀ r v → In (r HT., v) (pModes P) → S (regName r) ≡ True)
            → ModesIn σ₁′ → ModesIn (mix S σ₁′ σ₂)
  modes-mix S {σ₁′} {σ₂} hs mi r v i = mb (S (regName r)) {σ₁′} {σ₂} r v (hs r v i) (mi r v i)

  above-agree : ∀ {b₁ b₂} a → mod2 spW b₁ ≡ mod2 spW b₂ → Above b₂ a → Above b₁ a
  above-agree a h q = subst (λ x → DB.if pDown P then x ℕ.≤ a else a ℕ.< x) (sym h) q

  -- -------------------------------------------------------------------------
  -- The return of a function of the program

  lb : ∀ (b1 b2 : Bool) {σ₁ σ₂ σe σ₁′ σ₂′} n → regs σ₂′ n ≡ (DB.if (b1 || b2) then regs σ₁′ n else regs σ₂ n)
     → LeaveB b1 b2 σ₁ σe σ₁′ n → LeaveB b1 b2 σ₂ σe σ₂′ n
  lb True  b2    n eq l = trans eq l
  lb False True  n eq l = tt
  lb False False n eq l = eq

  db : ∀ (b1 b2 : Bool) {σ₁ σ₂ σe σ₁′ σ₂′} n → regs σ₂′ n ≡ (DB.if (b1 || b2) then regs σ₁′ n else regs σ₂ n)
     → LeaveB b1 b2 σ₁ σe σ₁′ n → b2 ≡ True ⊎ regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
  db True  b2    n eq l h = sym eq
  db False True  n eq l h = sym eq
  db False False n eq l (inj₁ ())
  db False False n eq l (inj₂ e) = trans l (trans e (sym eq))

  leave-dep : ∀ {k tv f c b₁ b₂ σ₁ σ₂ σe σ₁′} → lookupM (+ tv) byEntry ≡ HM.Just f → mod2 spW b₁ ≡ mod2 spW b₂ → OkAt k (regs σ₂)
            → Leave k c (fRets f) b₁ σ₁ σe σ₁′
            → Leave k c (fRets f) b₂ σ₂ σe (mix (λ m → elem m (fRets f) || clobB c m) σ₁′ σ₂)
              × Dep k c σ₁ σ₂ σ₁′ (mix (λ m → elem m (fRets f) || clobB c m) σ₁′ σ₂)
  leave-dep {k} {tv} {f} {c} {b₁} {b₂} {σ₁} {σ₂} {σe} {σ₁′} h hb ok₂ (mem , ok₁ , at , mi) =
    ((λ a q → mem a (above-agree {b₁} {b₂} a hb q)) , okMix k (λ m → elem m (fRets f) || clobB c m) (regs σ₁′) (regs σ₂) (retsClosed tv f c h) ok₁ ok₂ ,
     (λ n → lb (elem n (fRets f)) (clobB c n) {σ₁} {σ₂} {σe} {σ₁′} {mix (λ m → elem m (fRets f) || clobB c m) σ₁′ σ₂} n refl (at n)) ,
     modes-mix (λ m → elem m (fRets f) || clobB c m) {σ₁′} {σ₂} (λ r v i → or-r (elem (regName r) (fRets f)) (modesClob c r v i)) mi) ,
    dep (λ a → refl) ok₁ (okMix k (λ m → elem m (fRets f) || clobB c m) (regs σ₁′) (regs σ₂) (retsClosed tv f c h) ok₁ ok₂)
        (λ n q → db (elem n (fRets f)) (clobB c n) {σ₁} {σ₂} {σe} {σ₁′} {mix (λ m → elem m (fRets f) || clobB c m) σ₁′ σ₂} n refl (at n) q)

  -- -------------------------------------------------------------------------
  -- An external call

  sm-b : ∀ (b : Bool) {σ₁′ σ₂′} r v (y : ℤ) → regs σ₂′ (regName r) ≡ (DB.if b then regs σ₁′ (regName r) else y)
       → (DB.if b then ReadsAs r v σ₁′ else ⊤) → (DB.if b then ReadsAs r v σ₂′ else ⊤)
  sm-b True  r v y eq h = trans (cong (mod2 (bits (regW r))) eq) h
  sm-b False r v y eq h = tt

  sets-mix : ∀ c xs {σ₁′ σ₂} → SetsIn c xs σ₁′ → SetsIn c xs (mix (clobB c) σ₁′ σ₂)
  sets-mix c []                  h       = tt
  sets-mix c ((r HT., v) ∷ rest) {σ₁′} {σ₂} (h , t) =
    sm-b (clobB c (regName r)) {σ₁′} {mix (clobB c) σ₁′ σ₂} r v (regs σ₂ (regName r)) refl h , sets-mix c rest {σ₁′} {σ₂} t

  ot-b : ∀ (b : Bool) (x y z : ℤ) → z ≡ (DB.if b then x else y) → b ≡ False → z ≡ y
  ot-b False x y z eq refl = eq

  od-b : ∀ (b : Bool) (x y z w u : ℤ) → z ≡ (DB.if b then x else y) → (b ≡ False → x ≡ w) → b ≡ True ⊎ w ≡ y → x ≡ z
  od-b True  x y z w u eq o h = sym eq
  od-b False x y z w u eq o (inj₁ ())
  od-b False x y z w u eq o (inj₂ e) = trans (o refl) (trans e (sym eq))

  ext-dep : ∀ {k c tv avs s s′ μ μ′ b₁ b₂ σ₁ σ₂ σ₁′} → s ≡ s′ → (∀ a → μ a ≡ μ′ a) → mod2 spW b₁ ≡ mod2 spW b₂ → OkAt k (regs σ₂)
          → ExtLeave k c (ext E tv avs s μ) b₁ σ₁ σ₁′
          → ExtLeave k c (ext E tv avs s′ μ′) b₂ σ₂ (mix (clobB c) σ₁′ σ₂) × Dep k c σ₁ σ₂ σ₁′ (mix (clobB c) σ₁′ σ₂)
  ext-dep {k} {c} {tv} {avs} {s} {μ = μ} {μ′} {b₁} {b₂} {σ₁} {σ₂} {σ₁′} refl hm hb ok₂ (mem , ok₁ , si , ot , mi) =
    ((λ a q → trans (mem a (above-agree {b₁} {b₂} a hb q)) (proj₂ (ext-cong E tv avs s μ μ′ hm) a)) ,
     okMix k (clobB c) (regs σ₁′) (regs σ₂) (clobClosed c) ok₁ ok₂ ,
     sets-mix c (HT.fst (ext E tv avs s μ′)) {σ₁′} {σ₂} (subst (λ xs → SetsIn c xs σ₁′) (proj₁ (ext-cong E tv avs s μ μ′ hm)) si) ,
     (λ n h → ot-b (clobB c n) (regs σ₁′ n) (regs σ₂ n) _ refl h) ,
     modes-mix (clobB c) {σ₁′} {σ₂} (λ r v i → modesClob c r v i) mi) ,
    dep (λ a → refl) ok₁ (okMix k (clobB c) (regs σ₁′) (regs σ₂) (clobClosed c) ok₁ ok₂)
        (λ n q → od-b (clobB c n) (regs σ₁′ n) (regs σ₂ n) _ (regs σ₁ n) (regs σ₂ n) refl (ot n) q)

  -- -------------------------------------------------------------------------
  -- Every call of the program, at every depth

  extDone-dep : ∀ {k tv gs avs c σ₁ σ₂ σ₁′ ev} → Agree σ₁ σ₂ → OkAt k (regs σ₂) → ExtDone k tv gs avs c σ₁ σ₁′ ev
              → Σ St (λ σ₂′ → ExtDone k tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
  extDone-dep {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} A ok₂ (hn , X , ev) =
    mix (clobB c) σ₁′ σ₂ ,
    (hn , proj₁ (ext-dep {k} {c} {tv} {realArgs gs avs} {entrySp σ₁ gs avs c} {entrySp σ₂ gs avs c}
                         {enterMem tv σ₁ gs avs c} {enterMem tv σ₂ gs avs c} {callerBase σ₁ gs avs} {callerBase σ₂ gs avs} {σ₁} {σ₂} {σ₁′}
                         (entrySp-agree gs avs c A) (enterMem-agree tv gs avs c A) (base-agree gs avs A) ok₂ X) , ev) ,
    proj₂ (ext-dep {k} {c} {tv} {realArgs gs avs} {entrySp σ₁ gs avs c} {entrySp σ₂ gs avs c}
                   {enterMem tv σ₁ gs avs c} {enterMem tv σ₂ gs avs c} {callerBase σ₁ gs avs} {callerBase σ₂ gs avs} {σ₁} {σ₂} {σ₁′}
                   (entrySp-agree gs avs c A) (enterMem-agree tv gs avs c A) (base-agree gs avs A) ok₂ X)

  int-dep : ∀ n {k tv gs avs c σ₁ σ₂ σ₁′ ev} → Agree σ₁ σ₂ → OkAt k (regs σ₂)
          → Σ Func (λ f → (lookupM (+ tv) byEntry ≡ HM.Just f)
              × Σ St (λ σi → Enter tv σ₁ gs avs c σi × Σ St (λ σe → Body.Body (callsAt n) tv σi ev (HM.Just σe) × Leave k c (fRets f) (callerBase σ₁ gs avs) σ₁ σe σ₁′)))
          → Σ St (λ σ₂′ → done (callsAt (suc n) k) tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
  int-dep n {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} A ok₂ (f , h , σi , Ei , σe , b , L) =
    mix (λ m → elem m (fRets f) || clobB c m) σ₁′ σ₂ ,
    inj₂ (f , h , σi , enter-agree {tv} {gs} {avs} {c} A Ei , σe , b , proj₁ (leave-dep {k} {b₁ = callerBase σ₁ gs avs} {callerBase σ₂ gs avs} h (base-agree gs avs A) ok₂ L)) , proj₂ (leave-dep {k} {b₁ = callerBase σ₁ gs avs} {callerBase σ₂ gs avs} h (base-agree gs avs A) ok₂ L)

  ext-up : ∀ n {k tv gs avs c σ₁ σ₂ σ₁′ ev} → Σ St (λ σ₂′ → ExtDone k tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
         → Σ St (λ σ₂′ → done (callsAt (suc n) k) tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
  ext-up n (σ₂′ , d₂ , D) = σ₂′ , inj₁ d₂ , D

  call-dep : ∀ n {k tv gs avs c σ₁ σ₂ σ₁′ ev} → Agree σ₁ σ₂ → OkAt k (regs σ₂) → done (callsAt n k) tv gs avs c σ₁ σ₁′ ev
           → Σ St (λ σ₂′ → done (callsAt n k) tv gs avs c σ₂ σ₂′ ev × Dep k c σ₁ σ₂ σ₁′ σ₂′)
  call-dep zero    {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ d        = extDone-dep {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ d
  call-dep (suc n) {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ (inj₁ d) =
    ext-up n {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} (extDone-dep {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ d)
  call-dep (suc n) {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ (inj₂ x) = int-dep n {k} {tv} {gs} {avs} {c} {σ₁} {σ₂} {σ₁′} {ev} A ok₂ x

  cut-dep : ∀ n {k tv gs avs c σ₁ σ₂ ev} → Agree σ₁ σ₂ → cut (callsAt n k) tv gs avs c σ₁ ev → cut (callsAt n k) tv gs avs c σ₂ ev
  cut-dep zero    A ()
  cut-dep (suc n) {k} {tv} {gs} {avs} {c} A (σi , Ei , b) = σi , enter-agree {tv} {gs} {avs} {c} A Ei , b
