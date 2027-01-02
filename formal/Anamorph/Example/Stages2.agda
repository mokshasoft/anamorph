-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's premises of separation (no register has parts) and of webs
-- (each definition under its register's name), from checks that run.
module Anamorph.Example.Stages2 where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
import Haskell.Prim.Maybe as HM
open import Data.Empty as DE using ()
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Files using (clob-fit; module Fl)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid using (sepAt; sp0; wcAt)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Sem.FactsB using (all-in; all-name; or-two)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink using (module SameLink)
open import Anamorph.Flow.Sep.Link using (module SepLink)
open import Anamorph.Flow.Sep.None using (module NoViews)
open import Anamorph.Flow.Webs.Link using (module WebsLink)
open import Anamorph.Flow.Webs.Sim using (module WebsSim)
open import Anamorph.Word using (mod2)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.Prim.Names.Laws using (eqS)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)

open ModelRF cfg [] (λ _ → just 32) using (ok-range)

module NV (e : Integer) = NoViews cfg F RF FO (Fl.wFrameF 0) (sepAt e) refl refl fitsB fits-ok
  using (model; sepB; sepB-ok; none; nonView)

-- every return gives each of the function's results
givesB : List String → Term → Bool
givesB rs (TRet xs) = all (λ n → elem n (map (λ x → regName (argReg x)) xs)) rs
givesB rs _         = True

retsB : Func → Bool
retsB f = all (λ b → givesB (fRets f) (bTerm b)) (fBlocks f)

elem-in : ∀ (n : String) (xs : List String) → elem n xs ≡ True → In n xs
elem-or : ∀ (n x : String) (xs : List String) → ((n == x) ≡ True) ⊎ (elem n xs ≡ True) → In n (x ∷ xs)
elem-in n []       ()
elem-in n (x ∷ xs) h = elem-or n x xs (or-two (n == x) h)
elem-or n x xs (inj₁ e) = subst (λ z → In n (z ∷ xs)) (eqS n x e) in-here
elem-or n x xs (inj₂ i) = in-there (elem-in n xs i)

rets-in : ∀ f → retsB f ≡ True → ∀ b → In b (fBlocks f) → ∀ xs → bTerm b ≡ TRet xs → ∀ n → elem n (fRets f) ≡ True → In n (map (λ x → regName (argReg x)) xs)
rets-in f h b i xs e n j =
  elem-in n (map (λ x → regName (argReg x)) xs)
    (all-name (λ n → elem n (map (λ x → regName (argReg x)) xs)) (fRets f) n
      (subst (λ t → givesB (fRets f) t ≡ True) e (all-in (λ b → givesB (fRets f) (bTerm b)) (fBlocks f) h i)) j)

of-none : ∀ {A : Set} → DE.⊥ → A
of-none ()

sepA : ∀ progP progQ tv f → NV.sepB (fEntry f) (fBlocks f) ≡ True → retsB f ≡ True
     → SepLink.Linked.SepFn F Pr E progP progQ cfg cfg RFof RFof (λ _ _ o → o) Fl.okMixF (λ _ h → h) (λ _ → refl) Fl.listedF Fl.touchF clob-fit selfPart tv (sepAt (fEntry f)) f
sepA progP progQ tv f ok rt = record
  { sf-M          = NV.model (fEntry f)
  ; sf-entry      = refl
  ; sf-clob       = λ _ → refl
  ; sf-sigsO      = refl
  ; sf-sigsF      = refl
  ; sf-touchNV    = λ c n _ h → Fl.touchF c n h
  ; sf-touchPart  = λ _ i → of-none (NV.none (fEntry f) i)
  ; sf-touchWhole = λ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-partBits   = λ _ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-rangeOp    = λ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-rangeOw    = λ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-rangeFp    = λ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-rangeFw    = λ _ _ i → of-none (NV.none (fEntry f) i)
  ; sf-spNV       = NV.nonView (fEntry f) "sp"
  ; sf-sp0NV      = NV.nonView (fEntry f) "sp0"
  ; sf-oks        = NV.sepB-ok (fEntry f) (fBlocks f) ok
  ; sf-rets       = rets-in f rt }

-- every assignment at its register's width
typeS : Stmt → Bool
typeS (Assign r e) = typedE e && eqW (widthOf e) (regW r)
typeS _            = True

typesB : List Block → Bool
typesB = all (λ b → all typeS (bStmts b))

webA : ∀ progP progQ tv f → typesB (fBlocks f) ≡ True → SameLink.RetsKept cfg F RFof Pr E progP progQ refl refl f
     → WebsLink.WebFn cfg F RFof Pr E progP progQ selfPart Fl.wFrameF Fl.touchF refl refl tv (wcAt (fEntry f) (fBlocks f)) f
webA progP progQ tv f ok rk = record
  { wf-clob    = λ _ → refl
  ; wf-sigs    = refl
  ; wf-spRd    = λ _ → in-here
  ; wf-sp0Rd   = λ _ → in-there in-here
  ; wf-inRange = range
  ; wf-outCov  = λ n h v → cover n h
  ; wf-entry   = refl
  ; wf-kept    = rk
  ; wf-typed   = λ n b i s j → typed n s (all-in typeS (bStmts b) (all-in (λ b → all typeS (bStmts b)) (fBlocks f) ok i) j)
  ; wf-defFit  = λ _ _ _ h → h }
  where
    range : ∀ ρ r → RegFile.Ok RF ρ → In r (r0 ∷ r1 ∷ sp ∷ sp0 ∷ []) → ρ (regName r) ≡ + mod2 (bits (regW r)) (ρ (regName r))
    range ρ _ o in-here                                = ok-range o "r0" 32 refl
    range ρ _ o (in-there in-here)                     = ok-range o "r1" 32 refl
    range ρ _ o (in-there (in-there in-here))          = ok-range o "sp" 32 refl
    range ρ _ o (in-there (in-there (in-there in-here))) = ok-range o "sp0" 32 refl
    cover : ∀ n → n ∈N ("r0" ∷ "r1" ∷ "sp" ∷ []) → Σ Reg (λ r → In r (r0 ∷ r1 ∷ sp ∷ sp0 ∷ []) × (regName r ≡ n))
    cover n h = one-of (n == "r0") (n == "r1") (n == "sp") refl refl refl h
      where
        one-of : ∀ a b c → (n == "r0") ≡ a → (n == "r1") ≡ b → (n == "sp") ≡ c → (a || (b || (c || False))) ≡ True
               → Σ Reg (λ r → In r (r0 ∷ r1 ∷ sp ∷ sp0 ∷ []) × (regName r ≡ n))
        one-of True  b     c     ea eb ec _ = r0 , in-here , sym (eqS n "r0" ea)
        one-of False True  c     ea eb ec _ = r1 , in-there in-here , sym (eqS n "r1" eb)
        one-of False False True  ea eb ec _ = sp , in-there (in-there in-here) , sym (eqS n "sp" ec)
        one-of False False False ea eb ec ()
    typed : ∀ n s → typeS s ≡ True → WebsSim.STyped cfg F (RFof tv) (Prog.callsAt cfg F RFof Pr E progQ n tv) (wcAt (fEntry f) (fBlocks f)) s
    typed _ (Assign r e)  h = subst (e ∶_) (eqW-sound (widthOf e) (regW r) (&&-r (typedE e) _ h)) (typedE-ok e (&&-l (typedE e) _ h))
    typed _ (Store _ _)   h = tt
    typed _ Ret           h = tt
    typed _ (Call _ _ _ _) h = tt
    typed _ (Goto _)      h = tt
    typed _ (IfGoto _ _)  h = tt
    typed _ (Switch _ _)  h = tt
    typed _ (Intrinsic _) h = tt
    typed _ (Comment _)   h = tt
    typed _ (Todo _ _)    h = tt
