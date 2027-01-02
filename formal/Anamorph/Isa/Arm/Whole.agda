-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A program of A32 functions, from their words: what ARM does from a
-- function's entry until it returns, its calls of the program's functions
-- with it, the IR's program does that the decoder, the lifter and the cut
-- make of the words, with ARM's register model (`a32-program`). It is the
-- program the passes start from (Anamorph.Flow.Sem.Prog).
--
-- Assumed of the program: each function's words are in the order of their
-- addresses, in the lower 2^32, and all decoded; no two functions have one
-- entry. Of the machine: a call out of the program is none of its runs, nor
-- one whose callee does not keep what its convention says, nor a return
-- elsewhere than to what lr was.
open import Anamorph.Flow.Model using (Rows)
open import Anamorph.Flow.Model.Cfg using (FnCfg; fnSigs)
open import Anamorph.Flow.Sem hiding (cut)
open import Anamorph.Flow.Sem.Prog using (Env; fEntry)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Conv)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base as ℕ using (ℕ)
open import Haskell.Prelude using (String; Bool; True; False)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module Anamorph.Isa.Arm.Whole (mach : Rows) (io : String → Bool) (ioRead : Expr → Bool) (kept save regs : List String)
  (mi : MachineI) (fnc : FnCfg) (no-sigs : fnSigs fnc ≡ []) (F : Floats 7)
  (cv : ℤ → Conv) (Stack : ℕ → Bool) (virt : String → Bool) (E : Env 7) where

open import Data.Empty using (⊥; ⊥-elim)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prelude using (_==_; _||_)
import Haskell.Prim.Maybe as HM

open import Anamorph.Flow.FixCall using (sigLookup)
open import Anamorph.Flow.Live using (lcRegAt; lcOverlaps)
open import Anamorph.Flow.Prop.Seeds using (UniqK; lookup-uniq)
open import Anamorph.Isa.Arm.Insn using (LR)
open import Anamorph.Isa.Arm.Machine
import Anamorph.Isa.Arm.Model as AM
open import Anamorph.Isa.Arm.Regs mach io ioRead kept save regs mi fnc
open import Anamorph.Isa.Arm.Spec using (State; reg; fl; mem)
open import Anamorph.Isa.Arm.Table
open import Anamorph.Isa.Arm.Words
open import Anamorph.Isa.Place
open import Anamorph.Prim.Names.Laws using (_∉N_)
import Anamorph.Prim.Names.Maps as Ix

module InWorld (Wd : World) = AM mach io ioRead kept save regs mi fnc F Wd

open import Anamorph.Isa.Arm.Prog cfg F RF PW tmp InWorld.T cv Stack virt E

module _ (fs : List Fn) (hole : ℤ → List Stmt) where
  open Program fs hole public

  private
    Each : (Place State → Set) → List (Place State) → Set
    Each P []       = ⊤
    Each P (p ∷ ps) = P p × Each P ps

    each : ∀ {P} ps → Each P ps → ∀ p → In p ps → P p
    each (p ∷ ps) (x , xs) .p here      = x
    each (p ∷ ps) (x , xs) q  (there i) = each ps xs q i

  -- | ARM's register model is as the program's theorem asks.
  plain : Plain
  plain = record
    { flat     = InWorld.flat
    ; no-sigs  = λ t → cong (sigLookup (+ t)) no-sigs
    ; sp0-fits = refl
    ; sp0-own  = each {λ p → regName (place p) ∉N lcOverlaps cfg (regName sp0R)} rows
        (refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl
        , refl , refl , refl , refl , refl , refl , refl , tt)
    ; clob-own = λ t p i m j e → cong (_|| False) e
    ; row-reg  = each {λ p → lcRegAt cfg (regName (place p)) ≡ HM.Just (place p)} rows
        (refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl
        , refl , refl , refl , refl , refl , refl , refl , tt) }

  -- | The functions are what the decoder makes of their words.
  FromWords : Set
  FromWords = ∀ f → Ix.In f fs → ∃ λ lo → ∃ λ xs → Rising lo xs × decoded xs ≡ HM.Just (words f)

  -- | No two have one entry.
  Apart : Set
  Apart = ∀ f g → Ix.In f fs → Ix.In g fs → entry f ≡ entry g → f ≡ g

  private
    found : Apart → ∀ f → Ix.In f fs → _
    found ap f i = lookup-uniq fEntry prog (func f) uniq (in-prog fs i)
      where
      in-prog : ∀ gs → Ix.In f gs → Ix.In (func f) (map func gs)
      in-prog (g ∷ gs) Ix.in-here      = Ix.in-here
      in-prog (g ∷ gs) (Ix.in-there j) = Ix.in-there (in-prog gs j)
      un-prog : ∀ gs {y} → Ix.In y (map func gs) → ∃ λ g → Ix.In g gs × y ≡ func g
      un-prog (g ∷ gs) Ix.in-here      = g , Ix.in-here , refl
      un-prog (g ∷ gs) (Ix.in-there j) = up (un-prog gs j)
        where up : ∀ {y} → (∃ λ g → Ix.In g gs × y ≡ func g) → ∃ λ h → Ix.In h (g ∷ gs) × y ≡ func h
              up (h , k , e) = h , Ix.in-there k , e
      uniq : UniqK fEntry prog
      uniq y z iy iz e = two (un-prog fs iy) (un-prog fs iz) e
        where two : ∀ {y z} → (∃ λ g → Ix.In g fs × y ≡ func g) → (∃ λ g → Ix.In g fs × z ≡ func g) → fEntry y ≡ fEntry z → y ≡ z
              two (g , ig , refl) (h , ih , refl) e = cong func (ap g h ig ih (ℤP.+-injective e))

  -- | A function of the program, run from its entry until it returns, its
  -- calls nested at most n deep: from a state that agrees, the IR's program
  -- runs from it with the same events, and returns in one that does.
  a32-program : FromWords → Apart → ∀ n f → Ix.In f fs
              → ∀ {σ s e s′} → At.SW._≈_ (callsAt n (entry f)) σ s
              → Walk (callees n) (words f) (reg s LR) (Hd f) (+ entry f) s e (home s′)
              → ∃ λ τ → RunsAt n (entry f) σ e (HM.Just τ) × At.SW._≈_ (callsAt n (entry f)) τ s′
  a32-program fw ap = prog-returns plain (λ f i → good {f} (fw f i)) (found ap)
    where good : ∀ {f} → (∃ λ lo → ∃ λ xs → Rising lo xs × decoded xs ≡ HM.Just (words f)) → Listed (words f)
          good (_ , xs , r , d) = listed-of xs r d

private
  -- there are such runs, with a call in them: mov r4, lr; bl g; mov lr, r4;
  -- bx lr; and g: bx lr
  caller callee : List (ℕ × ℕ)
  caller = (4 , 0xE1A0400E) ∷ (5 , 0xEB000001) ∷ (6 , 0xE1A0E004) ∷ (7 , 0xE12FFF1E) ∷ []
  callee = (8 , 0xE12FFF1E) ∷ []

  calls-once : ∀ {ws vs} → decoded caller ≡ HM.Just ws → decoded callee ≡ HM.Just vs → (∀ n → Stack n ≡ True) → ∀ hole s
             → ∃ λ s′ → Walk (Program.callees (fn 16 ws ∷ fn 32 vs ∷ []) hole 1) ws (reg s LR) (Program.Hd (fn 16 ws ∷ fn 32 vs ∷ []) hole (fn 16 ws)) (+ 16) s [] (home s′)
  calls-once refl refl ok hole s = _ ,
    go (stepA Ix.in-here λ { (inj₁ ()) ; (inj₂ (_ , ())) })
      (call (Ix.in-there Ix.in-here) refl refl
        (_ , Ix.in-there Ix.in-here , refl , ok _ , left Ix.in-here refl refl refl , (λ p i e → refl))
        (go (stepA (Ix.in-there (Ix.in-there Ix.in-here)) λ { (inj₁ ()) ; (inj₂ (_ , ())) })
          (left (Ix.in-there (Ix.in-there (Ix.in-there Ix.in-here))) refl refl refl)))
