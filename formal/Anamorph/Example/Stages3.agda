-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's premise of the switch step, of every list of blocks it may
-- come to, from a check of the function's own (Cases.Facts).
module Anamorph.Example.Stages3 where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Lifted using (FO; ra; selfPart)
open import Anamorph.Example.Machine
open import Anamorph.Example.Prop using (one)
open import Anamorph.Example.Stages
open import Anamorph.Flow.Cases.Facts using (GivesS; reach-facts)
open import Anamorph.Flow.Target using (lcClobbers)
open import Anamorph.Flow.Pipeline.Cases using (module CasesStage)
open import Anamorph.Flow.Pipeline.Fold using (module FoldStage)
open import Anamorph.Flow.Sem.FactsB using (all-in; blocksB-ok)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Laws using (∈-here)
open import Anamorph.Prim.Names.Member using (_∈N_; In)

-- a call changes r0, which it gives
givesS : Stmt → Bool
givesS (Call t c args was) = elem "r0" (lcClobbers cfg c)
givesS _                   = True

givesB : List Block → Bool
givesB = all (λ b → all givesS (bStmts b))

module _ (progP progQ : List Func) (tv : ℕ) (f : Func) where
  module CF = CasesStage.Fn cfg F RFof Pr E FO progP progQ refl refl selfPart tv f cA (casesA progP progQ tv f) using (Facts; Reach)
  private
    rfA = CasesStage.rfOf cfg F RFof Pr E FO progP progQ refl refl selfPart cA namesA tv
    FOA = FoldStage.foOf cfg F RFof Pr E FO progP progQ refl refl selfPart fcA namesA

  gives-ok : ∀ n s → givesS s ≡ True → GivesS cfg F RFof Pr E progQ selfPart cA tv rfA FOA (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) (λ m → ∈-here m []) (λ m → ∈-here m []) raA n s
  gives-ok n (Call t c args was) h L m i = changed (one m "r0" i)
    where
      changed : m ≡ "r0" → Clob.clobB cfg c m ≡ True
      changed refl = first h
        where
          first : ∀ {a b : Bool} → a ≡ True → (a || b) ≡ True
          first refl = refl
  gives-ok n (Assign _ _)  h = tt
  gives-ok n (Store _ _)   h = tt
  gives-ok n Ret           h = tt
  gives-ok n (Goto _)      h = tt
  gives-ok n (IfGoto _ _)  h = tt
  gives-ok n (Switch _ _)  h = tt
  gives-ok n (Intrinsic _) h = tt
  gives-ok n (Comment _)   h = tt
  gives-ok n (Todo _ _)    h = tt

  casesFacts : CkA.blocksB (fBlocks f) ≡ True → givesB (fBlocks f) ≡ True
             → ∀ bs → CF.Reach bs → ∀ n b → In b bs → ∀ s → In s (bStmts b) → CF.Facts n s
  casesFacts ok gv bs r n b i s j =
    reach-facts cfg F RFof Pr E progQ selfPart cA tv rfA FOA (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) (λ m → ∈-here m []) (λ m → ∈-here m []) raA n
      (fEntry f) (fBlocks f)
      (λ b i s j → blocksB-ok cfg F RFof Pr E progQ selfPart cA tv rfA (λ _ o → o) (λ _ o → o) (λ _ → refl) (λ _ → refl) fitsB fits-ok n (fBlocks f) ok b i s j
                 , gives-ok n s (all-in givesS (bStmts b) (all-in (λ b → all givesS (bStmts b)) (fBlocks f) gv i) j))
      r b i s j
