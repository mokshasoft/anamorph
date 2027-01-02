-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What threadJumps and foldConds ask of a function's code, by checks that
-- run: every condition of one bit (`condsB`), and no two blocks at one
-- address (`nodupB`).
module Anamorph.Flow.Control.FnOk where

open import Haskell.Prelude using (Bool; False; Integer; List; True; all; _&&_; []; _∷_)
import Haskell.Prelude as HP
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base using (ℕ; suc; zero; _≡ᵇ_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Control.Sim using (CondsT; TermT)
open import Anamorph.Flow.Prop.Seeds using (NoDupK; nd-cons; nd-nil)
open import Anamorph.Flow.Sem.FactsB using (all-in)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Prim using (eqI)
open import Anamorph.Prim.Names.Member using (In)

condB : Term → Bool
condB (TIf c _ _) = typedE c && eqW (widthOf c) W1
condB _           = True

condBl : Block → Bool
condBl b = condB (bTerm b)

condsB : List Block → Bool
condsB = all condBl

cond-ok : ∀ t → condB t ≡ True → TermT t
cond-ok (TIf c _ _)   h = subst (c ∶_) (eqW-sound (widthOf c) W1 (&&-r (typedE c) _ h)) (typedE-ok c (&&-l (typedE c) _ h))
cond-ok (TRet _)      h = tt
cond-ok (TFall _)     h = tt
cond-ok (TGoto _)     h = tt
cond-ok (TSwitch _ _) h = tt
cond-ok TEnd          h = tt

condsB-ok : ∀ (bs : List Block) → condsB bs ≡ True → CondsT bs
condsB-ok bs h b i = cond-ok (bTerm b) (all-in condBl bs h i)

nq-refl : ∀ n → (n ≡ᵇ n) ≡ True
nq-refl zero    = refl
nq-refl (suc n) = nq-refl n

eqI-refl : ∀ a → eqI a a ≡ True
eqI-refl (+ n)    = nq-refl n
eqI-refl -[1+ n ] = nq-refl n

apartB : Integer → Block → Bool
apartB a b = HP.not (eqI (bStart b) a)

nodupB : List Block → Bool
nodupB []       = True
nodupB (b ∷ bs) = all (apartB (bStart b)) bs && nodupB bs

apart : ∀ a b → apartB a b ≡ True → bStart b ≡ a → HP.⊥
apart .(bStart b) b h refl = no (eqI-refl (bStart b)) h
  where
    no : ∀ {q} → q ≡ True → HP.not q ≡ True → HP.⊥
    no refl ()

nodupB-ok : ∀ (bs : List Block) → nodupB bs ≡ True → NoDupK bStart bs
nodupB-ok []       h = nd-nil
nodupB-ok (b ∷ bs) h =
  nd-cons (λ y i → apart (bStart b) y (all-in (apartB (bStart b)) bs (&&-l (all (apartB (bStart b)) bs) _ h) i)) (nodupB-ok bs (&&-r (all (apartB (bStart b)) bs) _ h))
