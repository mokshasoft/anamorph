-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- From instructions to a function: a machine that steps from address to
-- address, and blocks that are chains of what its instructions are lifted
-- to. If each piece of a chain is lifted right (`Falls`, `Ends`), a run of
-- the machine is a run of the blocks, with the same events and, at a
-- return, states that agree (`machine-ok`).
--
-- A piece is an instruction, or a part of one that branches in its middle
-- (x86's rep movs, a Hexagon packet with two jumps: core's CFG.hs gives
-- each part an address of its own). The machine's steps are those of the
-- code that is lifted; where it goes elsewhere its run is cut, as the
-- blocks' is (a hole).
--
-- A run may be cut where a block begins, and inside a call: the blocks'
-- runs are (Flow.Sem.Graph). So what a run that stops for good in the
-- middle of a block did since the block began is not claimed.
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem

module Anamorph.Isa.Block (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.Flow.Sem.Graph
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)

open Run cfg F RF Wd
open Graph cfg F RF Wd
open RunL cfg F RF

-- | Where a step goes.
data Out : Set where
  to  : ℤ → Out
  ret : Out

-- | A machine: its steps and the calls it is cut in, by the address, and
-- where its runs may be cut.
record Machine (S : Set) : Set₁ where
  field
    step : ℤ → S → List Event → Out → S → Set
    halt : ℤ → S → List Event → Set
    Head : ℤ → Set
open Machine public

-- | How its runs end.
data End (S : Set) : Set where
  back : S → End S
  cutE : End S

module _ {S : Set} (M : Machine S) where

  data MRuns : ℤ → S → List Event → End S → Set where
    mCut  : ∀ {a s} → Head M a → MRuns a s [] cutE
    mHalt : ∀ {a s e} → halt M a s e → MRuns a s e cutE
    mRet  : ∀ {a s e s′} → step M a s e ret s′ → MRuns a s e (back s′)
    mStep : ∀ {a s e a′ s′ e′ end} → step M a s e (to a′) s′ → MRuns a′ s′ e′ end → MRuns a s (e ++ e′) end

  module _ (A : St → S → Set) where

    -- | The block's end goes where the step does.
    data Meets : Next → Out → Set where
      mTo   : ∀ {a} → Meets (goTo a) (to a)
      -- (what it returns is for the passes to say)
      mBack : Meets (goRet []) ret

    -- | A piece that goes on to the next of its block.
    record Falls (a : ℤ) (ss : List Stmt) (a′ : ℤ) : Set where
      field
        runs : ∀ {σ s e o s′} → A σ s → step M a s e o s′ → (o ≡ to a′) × ∃ λ τ → Exec σ ss τ e × A τ s′
        cuts : ∀ {σ s e} → A σ s → halt M a s e → ExecCut σ ss e

    -- | The last of a block.
    record Ends (a : ℤ) (ss : List Stmt) (t : Term) : Set where
      field
        runs : ∀ {σ s e o s′} → A σ s → step M a s e o s′ → ∃ λ τ → ∃ λ nx → Exec σ ss τ e × Go τ t nx × Meets nx o × A τ s′
        cuts : ∀ {σ s e} → A σ s → halt M a s e → ExecCut σ ss e

    -- | A block: pieces, each going on to the next, which is no head, and
    -- an end that goes to heads.
    data Chain : ℤ → List Stmt → Term → Set where
      last : ∀ {a ss t} → Ends a ss t → (∀ {σ a′} → Go σ t (goTo a′) → Head M a′) → Chain a ss t
      next : ∀ {a ss a′ ts t} → Falls a ss a′ → (Head M a′ → ⊥) → Chain a′ ts t → Chain a (ss ++ ts) t

    module _ (bs : List Block) where

      -- | A head: with a block of its own, or with no step (a hole).
      data At (a : ℤ) : Set where
        block : ∀ b → lookupM a (byAddr bs) ≡ HM.Just b → Chain a (bStmts b) (bTerm b) → At a
        none  : (∀ {s e o s′} → step M a s e o s′ → ⊥) → (∀ {s e} → halt M a s e → ⊥) → At a

      data Same : Final → End S → Set where
        sRet : ∀ {σ s} → A σ s → Same (fRet [] σ) (back s)
        sCut : Same fCut cutE

      -- | A run of the blocks that is the machine's.
      Like : ℤ → St → List Event → End S → Set
      Like a σ e end = ∃ λ fin → Runs bs a σ e fin × Same fin end

      private
        like-e : ∀ {a σ e e′ end} → e ≡ e′ → Like a σ e end → Like a σ e′ end
        like-e refl l = l

      module _ (blocks : ∀ a → Head M a → At a) where

        machine-ok : ∀ {a σ s e end} → Head M a → A σ s → MRuns a s e end → Like a σ e end

        -- in a block, its first statements run
        private
         inside : ∀ {a₀ b σ₀ pre σ e₀ a ss s e end} → lookupM a₀ (byAddr bs) ≡ HM.Just b → bStmts b ≡ pre ++ ss
                → Exec σ₀ pre σ e₀ → Chain a ss (bTerm b) → (Head M a → Like a₀ σ₀ e₀ cutE) → A σ s → MRuns a s e end → Like a₀ σ₀ (e₀ ++ e) end

         at-head : ∀ {a σ s e end} → At a → A σ s → MRuns a s e end → Like a σ e end
         at-head (block b lk c) ag r            = inside {pre = []} lk refl xNil c (λ _ → fCut , rCut , sCut) ag r
         at-head (none n h)     ag (mCut _)     = fCut , rCut , sCut
         at-head (none n h)     ag (mHalt x)    = ⊥-elim (h x)
         at-head (none n h)     ag (mRet x)     = ⊥-elim (n x)
         at-head (none n h)     ag (mStep x _)  = ⊥-elim (n x)

        machine-ok {a} h ag r = at-head (blocks a h) ag r

        inside {e₀ = e₀} lk eq x c hd ag (mCut h) = like-e (sym (++-identityʳ e₀)) (hd h)

        inside {σ₀ = σ₀} {e₀ = e₀} lk eq x (last l hs) hd ag (mHalt {e = e} h) =
          fCut , rStopIn lk (subst (λ z → ExecCut σ₀ z (e₀ ++ e)) (sym eq) (exec-cut-++ x (Ends.cuts l ag h))) , sCut
        inside {σ₀ = σ₀} {e₀ = e₀} lk eq x (next f n c) hd ag (mHalt {e = e} h) =
          fCut , rStopIn lk (subst (λ z → ExecCut σ₀ z (e₀ ++ e)) (sym eq) (exec-cut-++ x (cut-++ʳ (Falls.cuts f ag h)))) , sCut

        inside {σ₀ = σ₀} {e₀ = e₀} lk eq x (last l hs) hd ag (mRet {e = e} {s′ = s′} go₁) = by (Ends.runs l ag go₁)
          where
          by : (∃ λ τ → ∃ λ nx → Exec _ _ τ e × Go τ _ nx × Meets nx ret × A τ s′) → Like _ σ₀ (e₀ ++ e) (back s′)
          by (τ , _ , y , g , mBack , ag′) = like-e (++-identityʳ (e₀ ++ e))
            (fRet [] τ , rBlock lk (subst (λ z → Exec σ₀ z τ (e₀ ++ e)) (sym eq) (exec-++ x y)) g tRet , sRet ag′)
        inside lk eq x (next f n c) hd ag (mRet go₁) = ⊥-elim (no (proj₁ (Falls.runs f ag go₁)))
          where
          no : ∀ {a} → ret ≡ to a → ⊥
          no ()

        inside {σ₀ = σ₀} {e₀ = e₀} lk eq x (last l hs) hd ag (mStep {e = e} {a′ = a′} {s′ = s′} {e′ = e′} {end = end} go₁ r) = by (Ends.runs l ag go₁)
          where
          by : (∃ λ τ → ∃ λ nx → Exec _ _ τ e × Go τ _ nx × Meets nx (to a′) × A τ s′) → Like _ σ₀ (e₀ ++ (e ++ e′)) end
          by (τ , .(goTo a′) , y , g , mTo , ag′) = on (machine-ok (hs g) ag′ r)
            where
            on : Like a′ τ e′ end → Like _ σ₀ (e₀ ++ (e ++ e′)) end
            on (fin , r′ , sm) = like-e (++-assoc e₀ e e′)
              (fin , rBlock lk (subst (λ z → Exec σ₀ z τ (e₀ ++ e)) (sym eq) (exec-++ x y)) g (tTo r′) , sm)
        inside {pre = pre} {e₀ = e₀} lk eq x (next {ss = ss} {a′ = a₁} {ts = ts} f n c) hd ag (mStep {e = e} {a′ = a′} {s′ = s′} {e′ = e′} {end = end} go₁ r) = by (Falls.runs f ag go₁)
          where
          by : (to a′ ≡ to a₁) × (∃ λ τ → Exec _ ss τ e × A τ s′) → Like _ _ (e₀ ++ (e ++ e′)) end
          by (refl , τ , y , ag′) = like-e (++-assoc e₀ e e′)
            (inside {pre = pre ++ ss} lk (trans eq (sym (++-assoc pre ss ts))) (exec-++ x y) c (λ h → ⊥-elim (n h)) ag′ r)
