-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Linking (plan 0.16, section 3, the whole program, item 4): a pass proved
-- for each function, given callees that keep their meaning, keeps the
-- meaning of the whole program.
--
-- A pass gives its relations: at a call, between the input's and the
-- output's caller states and arguments (`CallR`); at a function's entry
-- (`EntryR`), at its return (`RetR`), and after a call, in the caller
-- (`AfterR`). And how they meet the one call rule: what is related at a
-- call is related at the callee's entry (`enterR`), a related return gives
-- related states after the call (`leaveR`), an external call is matched
-- (`extR`). Its theorem for each function (`FunSim`): with calls that
-- keep these relations, a run of the input's function from related states
-- is matched by a run of the output's with the same events, ending
-- related. Then, by induction on the depth of the calls, every call keeps
-- them, and a run of the input program is matched by one of the output.
module Anamorph.Flow.Sem.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (St; Floats; RegFile; Event)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Flow.Sem.Calls
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM

module Link (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func)
            (CallR   : St → List Arg → List ℕ → St → List Arg → List ℕ → Set)
            (EntryR  : St → St → Set)
            (RetR    : St → St → Set)
            (AfterR  : St → St → St → St → Set) where
  module PP = Prog cfg F RF P E progP
  module PQ = Prog cfg F RF P E progQ

  -- Calls that keep the relations, at depth n.
  CallsSim : ℕ → Set
  CallsSim n = ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
             → done (PP.callsAt n) tv args avs c σ σ′ ev
             → Σ St (λ τ′ → done (PQ.callsAt n) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)

  CallsCut : ℕ → Set
  CallsCut n = ∀ {tv args avs args′ avs′ c σ τ ev} → CallR σ args avs τ args′ avs′
             → cut (PP.callsAt n) tv args avs c σ ev → cut (PQ.callsAt n) tv args′ avs′ c τ ev

  -- How two runs of a function end, related.
  data FinR : Final → Final → Set where
    fr-ret : ∀ {xs xs′ σ τ} → RetR σ τ → FinR (fRet xs σ) (fRet xs′ τ)
    fr-out : ∀ {a σ τ} → EntryR σ τ → FinR (fOut a σ) (fOut a τ)
    fr-end : ∀ {σ τ} → FinR (fEnd σ) (fEnd τ)
    fr-cut : FinR fCut fCut

  -- A pass's theorem for one function (f in the input, g in the output).
  FunSim : Func → Func → Set
  FunSim f g = ∀ n → CallsSim n → CallsCut n → ∀ {σ τ e fin} → EntryR σ τ
             → RunC.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin
             → Σ Final (λ fin′ → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR fin fin′)

  -- How two runs of the program from a function end, related.
  data ResR : HM.Maybe St → HM.Maybe St → Set where
    rr-just : ∀ {σ τ} → RetR σ τ → ResR (HM.Just σ) (HM.Just τ)
    rr-none : ResR HM.Nothing HM.Nothing

  module Theorem
    (funs    : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Σ Func (λ g → (lookupM (+ tv) PQ.byEntry ≡ HM.Just g) × FunSim f g))
    (outside : ∀ tv → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing)
    (enterR  : ∀ {tv args avs args′ avs′ c σ τ} → CallR σ args avs τ args′ avs′
             → EntryR (PP.enter tv σ args avs c) (PQ.enter tv τ args′ avs′ c))
    (leaveR  : ∀ {args avs args′ avs′ c σ τ σe τe} → CallR σ args avs τ args′ avs′ → RetR σe τe
             → AfterR σ τ (PP.leave σ σe c) (PQ.leave τ τe c))
    (extR    : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
             → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
             → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′))
    (extTail : ∀ {tv σ τ} → EntryR σ τ → RetR (PP.extAt (Std []) tv [] σ) (PQ.extAt (Std []) tv [] τ)) where

    -- A function's body, run from related states, at depth n.
    body : ∀ n → CallsSim n → CallsCut n → ∀ {tv σ τ e r} → EntryR σ τ
         → PP.Body.Body (PP.callsAt n) tv σ e r
         → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR r r′)
    body-ret : ∀ n {tv g τ e xs σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRet xs σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (HM.Just σe) r′)
    body-ret n hg (fRet xs′ τe , r , fr-ret R) = HM.Just τe , PQ.Body.bRet hg r , rr-just R
    body-cut : ∀ n {tv g τ e} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR fCut fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR HM.Nothing r′)
    body-cut n hg (fCut , r , fr-cut) = HM.Nothing , PQ.Body.bCut hg r , rr-none
    body-end : ∀ n {tv g τ e σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fEnd σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR HM.Nothing r′)
    body-end n hg (fEnd τe , r , fr-end) = HM.Nothing , PQ.Body.bEnd hg r , rr-none
    body-tail2 : ∀ n {tv g τ e e′ a τ1 r} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
               → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e (fOut (+ a) τ1)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) a τ1 e′ r′ × ResR r r′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR r r′)
    body-tail2 n hg q (r′ , b , rr) = r′ , PQ.Body.bTail hg q b , rr

    body-tail : ∀ n → CallsSim n → CallsCut n → ∀ {tv g τ e a σ1 e′ r} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
              → Σ Final (λ fin′ → RunC.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fOut (+ a) σ1) fin′)
              → PP.Body.Body (PP.callsAt n) a σ1 e′ r
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR r r′)
    body-tail n cs cc hg (fOut _ τ1 , q , fr-out R) b2 = body-tail2 n hg q (body n cs cc R b2)
    body n cs cc R (PP.Body.bRet {f = f} h r) = body-ret n (proj₁ (proj₂ (funs _ f h))) (proj₂ (proj₂ (funs _ f h)) n cs cc R r)
    body n cs cc R (PP.Body.bCut {f = f} h r) = body-cut n (proj₁ (proj₂ (funs _ f h))) (proj₂ (proj₂ (funs _ f h)) n cs cc R r)
    body n cs cc R (PP.Body.bEnd {f = f} h r) = body-end n (proj₁ (proj₂ (funs _ f h))) (proj₂ (proj₂ (funs _ f h)) n cs cc R r)
    body n cs cc R (PP.Body.bTail {f = f} h r b2) = body-tail n cs cc (proj₁ (proj₂ (funs _ f h))) (proj₂ (proj₂ (funs _ f h)) n cs cc R r) b2
    body n cs cc R (PP.Body.bExt h) = _ , PQ.Body.bExt (outside _ h) , rr-just (extTail R)

    -- Every call keeps the relations, at every depth.
    calls : ∀ n → CallsSim n × CallsCut n
    done-step : ∀ n → CallsSim n × CallsCut n → CallsSim (suc n)
    cut-step : ∀ n → CallsSim n × CallsCut n → CallsCut (suc n)
    calls-int : ∀ n {tv args avs args′ avs′ c σ τ ev σe} → CallR σ args avs τ args′ avs′
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv (PQ.enter tv τ args′ avs′ c) ev r′ × ResR (HM.Just σe) r′)
              → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ (PP.leave σ σe c) τ′)
    calls-int n {c = c} {τ = τ} R (HM.Just τe , b , rr-just RR) = PQ.leave τ τe c , inj₂ (τe , b , refl) , leaveR R RR
    calls-cut : ∀ n {tv τ ev} {args′ avs′ c}
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv (PQ.enter tv τ args′ avs′ c) ev r′ × ResR HM.Nothing r′)
              → PQ.Body.Body (PQ.callsAt n) tv (PQ.enter tv τ args′ avs′ c) ev HM.Nothing
    calls-cut n (HM.Nothing , b , rr-none) = b

    ext-up : ∀ n {tv args′ avs′ c σ τ σ′ ev}
           → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
    ext-up n (τ′ , d , A) = τ′ , inj₁ d , A

    calls zero = (λ {tv} {args} {avs} {args′} {avs′} {c} R d → extR {tv} {args} {avs} {args′} {avs′} {c} R d (outside tv (proj₁ d))) , (λ R ())
    calls (suc n) = done-step n (calls n) , cut-step n (calls n)

    done-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₁ d) =
      ext-up n {tv} {args′} {avs′} {c} (extR {tv} {args} {avs} {args′} {avs′} {c} R d (outside tv (proj₁ d)))
    done-step n (cs , ct) {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₂ (σe , b , refl)) =
      calls-int n {tv} {args} {avs} {args′} {avs′} {c} R
        (body n cs ct (enterR {tv} {args} {avs} {args′} {avs′} {c} R) b)

    cut-step n (cs , ct) {tv} {args} {avs} {args′} {avs′} {c} R b =
      calls-cut n {args′ = args′} {avs′ = avs′} {c = c} (body n cs ct (enterR {tv} {args} {avs} {args′} {avs′} {c} R) b)

    -- A run of the input program from a function, from related states, is
    -- matched by a run of the output program: the same events, ending
    -- related.
    prog-sim : ∀ n {tv σ τ e r} → EntryR σ τ → PP.RunsAt n tv σ e r
             → Σ (HM.Maybe St) (λ r′ → PQ.RunsAt n tv τ e r′ × ResR r r′)
    prog-sim n R b = body n (proj₁ (calls n)) (proj₂ (calls n)) R b
