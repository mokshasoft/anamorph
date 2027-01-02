-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- When two programs do the same, as a caller of both sees it: the events a
-- call makes, and the end it leaves, memory and the registers it gives
-- back. What the theorem of the passes claims; its proof is not here
-- (Sem.Compose, Pipeline.Frame).
module Anamorph.Flow.Sem.Ends where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.Flow.Sem using (bytes; cut; done; Name; regs; St; World)
open import Anamorph.Flow.Target using (isSlot; lcClobbers; LiveCfg)
open import Anamorph.IR.Expr using (Reg)
open import Anamorph.IR.Stmt using (Conv)

-- A program, as what its calls do: those that return and those cut inside
-- (Sem.Prog's `callsAt`, nested at most n deep, of the function at k). Two
-- programs are compared as this, and a pass is between two (Sem.Compose).
Program : Set₁
Program = ℕ → ℕ → World

-- The callers a claim is of.
Good : Set₁
Good = ℕ → St → List Reg → List ℕ → Set

SameMem : St → St → Set
SameMem σ₁ σ₂ = ∀ a → bytes σ₁ a ≡ bytes σ₂ a

-- the registers a call gives back, by its convention
Back : Set
Back = Conv → Name → Bool

-- a configuration's: each register the call clobbers, but no stack slot's
-- own variable (framePass's: no register of the machine)
backOf : LiveCfg → Back
backOf cfg c n = elem n (lcClobbers cfg c) && not (isSlot n)

record SameEnd (B : Back) (c : Conv) (σ τ : St) : Set where
  constructor same-end
  field
    e-mem  : SameMem σ τ
    e-regs : ∀ n → B c n ≡ True → regs σ n ≡ regs τ n

-- Each call of the first program that returns is one of the last that ends
-- the same with the same events (`j-done`), and one cut is one cut
-- (`j-cut`): of any caller of G where Q holds of the call.
record Joins (G : Good) (B : Back) (Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set) (M₁ : Program) (M₄ : Program) : Set where
  field
    j-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q n k tv args avs c σ → done (M₁ n k) tv args avs c σ σ′ ev
           → Σ St (λ ρ′ → done (M₄ n k) tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
    j-cut  : ∀ n k {tv args avs c σ ev} → G k σ args avs → Q n k tv args avs c σ → cut (M₁ n k) tv args avs c σ ev → cut (M₄ n k) tv args avs c σ ev
