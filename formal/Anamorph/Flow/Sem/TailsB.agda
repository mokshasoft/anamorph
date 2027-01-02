-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- That a program's tail calls return at least what their callers return
-- (Sem.Tails's TailsOK), by a check that runs (`tailsB`): of each function,
-- what each of its targets returns.
module Anamorph.Flow.Sem.TailsB where

open import Haskell.Prelude using (Bool; False; Integer; List; True; all; elem; _&&_; []; _∷_)
import Haskell.Prim.Maybe as HM
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Flow.Target using (lcClobbers; LiveCfg)
open import Anamorph.Flow.Sem using (Floats; Name; RegFile)
open import Anamorph.Flow.Sem.FactsB using (all-in; all-name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Tails using (TargetIn; module TailsOf)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In; keyed)

module _ (cfg : LiveCfg) (prog : List Func) where
  -- what the code at an address returns: a function's results, or, of code
  -- outside the program, what the convention may change
  retsAt : Integer → List Name
  retsAt a = HM.maybe (lcClobbers cfg (Std [])) fRets (lookupM a (keyed fEntry (λ f → f) prog))

  coverB : List Name → Integer → Bool
  coverB rs a = all (λ m → elem m (retsAt a)) rs

  tailF : Func → Bool
  tailF f = coverB (fRets f) (fEntry f) && all (λ b → all (coverB (fRets f)) (succsOf (bTerm b))) (fBlocks f)

  tailsB : Bool
  tailsB = all tailF prog

  module _ {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) where
    tailsB-ok : tailsB ≡ True → TailsOf.Of.TailsOK cfg F RFof P E prog
    tailsB-ok h tv f e a t m i = all-name (λ m → elem m (retsAt (+ a))) (fRets f) m (cover t) i
      where
        hf = all-in tailF prog h (lookup-in fEntry (+ tv) prog f e)
        cover : ((+ a ≡ fEntry f) ⊎ TargetIn (fBlocks f) (+ a)) → coverB (fRets f) (+ a) ≡ True
        cover (inj₁ q) = subst (λ x → coverB (fRets f) x ≡ True) (sym q) (&&-l (coverB (fRets f) (fEntry f)) _ hf)
        cover (inj₂ (b , j , k)) =
          all-in (coverB (fRets f)) (succsOf (bTerm b))
            (all-in (λ b → all (coverB (fRets f)) (succsOf (bTerm b))) (fBlocks f) (&&-r (coverB (fRets f) (fEntry f)) _ hf) j) k
