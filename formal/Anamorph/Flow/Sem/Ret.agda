-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A return, in the program's semantics:
-- what it gives the caller at a name it wholly covers depends on
-- the values it returns alone; and a run that returns ends at one of the
-- blocks' returns.
module Anamorph.Flow.Sem.Ret where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (byAddr; lcParts; LiveCfg)
open import Anamorph.Flow.Sem using (World; St; regs; Floats; RegFile; module RegFile; Name; module RunCore; mach)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; Next; goRet; goTo; goEnd; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names.Laws using (bool)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In)

import Haskell.Prim.Maybe as HM

-- Two lists of one length.
data SameLen {A B : Set} : List A → List B → Set where
  sl-nil  : SameLen [] []
  sl-cons : ∀ {x y xs ys} → SameLen xs ys → SameLen (x ∷ xs) (y ∷ ys)

sl-trans : ∀ {A B C : Set} {xs : List A} {ys : List B} {zs : List C} → SameLen xs ys → SameLen ys zs → SameLen xs zs
sl-trans sl-nil      sl-nil      = sl-nil
sl-trans (sl-cons h) (sl-cons k) = sl-cons (sl-trans h k)

sl-args : ∀ (xs : List Arg) → SameLen (map argReg xs) (map argVal xs)
sl-args []       = sl-nil
sl-args (x ∷ xs) = sl-cons (sl-args xs)

-- (an unfolded evaluation of a list: its head, and its tail)
bind-cons : ∀ (m : Maybe ℕ) (ms : Maybe (List ℕ)) vs → (m >>= λ v → ms >>= λ ws → just (v ∷ ws)) ≡ just vs
          → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (vs ≡ v ∷ ws) × (ms ≡ just ws)))
bind-cons (just v) (just ws) .(v ∷ ws) refl = v , ws , refl , refl
bind-cons (just v) nothing   vs ()
bind-cons nothing  ms        vs ()

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open RunCore cfg F RF Wd using (evalAll; evalS)
  open Graph cfg F RF Wd using (Go; gRet; Runs; Then; rBlock; tTo; tRet)

  -- The values of a list are as many as it is long.
  eval-len  : ∀ σ es vs → evalAll σ es ≡ just vs → SameLen es vs
  eval-len2 : ∀ σ e es vs → Σ ℕ (λ v → Σ (List ℕ) (λ ws → (vs ≡ v ∷ ws) × (evalAll σ es ≡ just ws))) → SameLen (e ∷ es) vs
  eval-len σ []       .[] refl = sl-nil
  eval-len σ (e ∷ es) vs  h    = eval-len2 σ e es vs (bind-cons (evalS σ e) (evalAll σ es) vs h)
  eval-len2 σ e es .(v ∷ ws) (v , ws , refl , h) = sl-cons (eval-len σ es ws h)

  -- A return's registers and its values: as many.
  ret-len : ∀ σ (xs : List Arg) vs → evalAll σ (map argVal xs) ≡ just vs → SameLen (map argReg xs) vs
  ret-len σ xs vs h = sl-trans (sl-args xs) (eval-len σ (map argVal xs) vs h)

  go-ret : ∀ {σ t xs} → Go σ t (goRet xs) → t ≡ TRet xs
  go-ret gRet = refl

  -- A run that returns ends at a return of one of the blocks.
  runs-ret : ∀ {bs a σ e xs σ′} → Runs bs a σ e (fRet xs σ′) → Σ Block (λ b → In b bs × (bTerm b ≡ TRet xs))
  then-ret : ∀ {bs a b σ nx e xs σ′} → lookupM a (byAddr bs) ≡ HM.Just b → Go σ (bTerm b) nx → Then bs nx σ e (fRet xs σ′)
           → Σ Block (λ b → In b bs × (bTerm b ≡ TRet xs))
  runs-ret (rBlock lk x g th) = then-ret lk g th
  then-ret lk g (tTo r) = runs-ret r
  then-ret {bs} {a} {b} lk g tRet = b , lookup-in bStart a bs b lk , go-ret g

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) where
  open RegFile RF
  open ProgRet cfg F RF using (retWrites; coveredB)

  ws-cov : ∀ r gs n → elem n (lcParts cfg (regName r)) ≡ False → (elem n (lcParts cfg (regName r)) || coveredB gs n) ≡ True
         → coveredB gs n ≡ True
  ws-cov r gs n e c = subst (λ b → (b || coveredB gs n) ≡ True) e c

  -- At a name some returned register wholly covers, or one the two states
  -- agree on, a return gives alike.
  writes-or  : ∀ gs vs ρ ρ′ n → SameLen gs vs → coveredB gs n ≡ True ⊎ ρ n ≡ ρ′ n → retWrites gs vs ρ n ≡ retWrites gs vs ρ′ n
  writes-or2 : ∀ r gs v vs ρ ρ′ n → SameLen gs vs → (b : Bool) → elem n (lcParts cfg (regName r)) ≡ b
             → coveredB (r ∷ gs) n ≡ True ⊎ ρ n ≡ ρ′ n → retWrites (r ∷ gs) (v ∷ vs) ρ n ≡ retWrites (r ∷ gs) (v ∷ vs) ρ′ n
  writes-or []       []       ρ ρ′ n sl-nil      (inj₁ ())
  writes-or []       []       ρ ρ′ n sl-nil      (inj₂ e) = e
  writes-or (r ∷ gs) (v ∷ vs) ρ ρ′ n (sl-cons l) h = writes-or2 r gs v vs ρ ρ′ n l (elem n (lcParts cfg (regName r))) refl h
  writes-or2 r gs v vs ρ ρ′ n l True  e h = covers r v (retWrites gs vs ρ) (retWrites gs vs ρ′) n e
  writes-or2 r gs v vs ρ ρ′ n l False e (inj₁ c) =
    local r v (retWrites gs vs ρ) (retWrites gs vs ρ′) n (writes-or gs vs ρ ρ′ n l (inj₁ (ws-cov r gs n e c)))
  writes-or2 r gs v vs ρ ρ′ n l False e (inj₂ q) =
    local r v (retWrites gs vs ρ) (retWrites gs vs ρ′) n (writes-or gs vs ρ ρ′ n l (inj₂ q))

  open ProgRet cfg F RF using (evalR)

  -- Every world's evaluation is the program's.
  eval-world : ∀ (Wd : World) σ es → RunCore.evalAll cfg F RF Wd σ es ≡ evalR σ es
  eval-world Wd σ []       = refl
  eval-world Wd σ (e ∷ es) = cong (λ r → Meaning.eval (mach F σ) e >>= λ v → r >>= λ vs → just (v ∷ vs)) (eval-world Wd σ es)

  -- (a world with no calls)
  none : World
  none = record { done = λ _ _ _ _ _ _ _ → ⊥ ; cut = λ _ _ _ _ _ _ → ⊥ }

  -- The values of a list are as many as it is long.
  evalR-len : ∀ σ es vs → evalR σ es ≡ just vs → SameLen es vs
  evalR-len σ es vs h = eval-len cfg F RF none σ es vs (trans (eval-world none σ es) h)

  retR-len : ∀ σ (xs : List Arg) vs → evalR σ (map argVal xs) ≡ just vs → SameLen (map argReg xs) vs
  retR-len σ xs vs h = sl-trans (sl-args xs) (evalR-len σ (map argVal xs) vs h)
