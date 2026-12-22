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
-- related states after the call, the return a relation (`leaveR`), an external call is matched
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
open import Anamorph.Flow.Sem using (World; done; cut; St; Floats; RegFile; Event)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM

module Link (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func)
            (CallR   : St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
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
             → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR fin fin′)

  -- How two runs of the program from a function end, related.
  data ResR : HM.Maybe St → HM.Maybe St → Set where
    rr-just : ∀ {σ τ} → RetR σ τ → ResR (HM.Just σ) (HM.Just τ)
    rr-none : ResR HM.Nothing HM.Nothing

  module Theorem
    (funs    : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Σ Func (λ g → (lookupM (+ tv) PQ.byEntry ≡ HM.Just g) × FunSim f g))
    (outside : ∀ tv → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing)
    (enterR  : ∀ {tv args avs args′ avs′ c σ τ σi} → CallR σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi))
    (leaveR  : ∀ {tv args avs args′ avs′ c σ τ σe τe σ′} → CallR σ args avs τ args′ avs′ → RetR σe τe
             → PP.Leave c (PP.retsOf tv c) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave c (PQ.retsOf tv c) τ τe τ′ × AfterR σ τ σ′ τ′))
    (extR    : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
             → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
             → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′))
    (extTail : ∀ {tv σ τ} → EntryR σ τ → RetR (PP.extAt (Std []) tv [] σ) (PQ.extAt (Std []) tv [] τ)) where

    -- A function's body, run from related states, at depth n.
    body : ∀ n → CallsSim n → CallsCut n → ∀ {tv σ τ e r} → EntryR σ τ
         → PP.Body.Body (PP.callsAt n) tv σ e r
         → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR r r′)
    body-ret : ∀ n {tv g τ e xs σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRet xs σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (HM.Just σe) r′)
    body-ret n hg (fRet xs′ τe , r , fr-ret R) = HM.Just τe , PQ.Body.bRet hg r , rr-just R
    body-cut : ∀ n {tv g τ e} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR fCut fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR HM.Nothing r′)
    body-cut n hg (fCut , r , fr-cut) = HM.Nothing , PQ.Body.bCut hg r , rr-none
    body-end : ∀ n {tv g τ e σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fEnd σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR HM.Nothing r′)
    body-end n hg (fEnd τe , r , fr-end) = HM.Nothing , PQ.Body.bEnd hg r , rr-none
    body-tail2 : ∀ n {tv g τ e e′ a τ1 r} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
               → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e (fOut (+ a) τ1)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) a τ1 e′ r′ × ResR r r′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR r r′)
    body-tail2 n hg q (r′ , b , rr) = r′ , PQ.Body.bTail hg q b , rr

    body-tail : ∀ n → CallsSim n → CallsCut n → ∀ {tv g τ e a σ1 e′ r} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
              → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fOut (+ a) σ1) fin′)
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
    calls-int2 : ∀ n {tv args′ avs′ c σ τ ev τi τe σ′} → PQ.Enter tv τ args′ avs′ c τi
               → PQ.Body.Body (PQ.callsAt n) tv τi ev (HM.Just τe)
               → Σ St (λ τ′ → PQ.Leave c (PQ.retsOf tv c) τ τe τ′ × AfterR σ τ σ′ τ′)
               → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
    calls-int2 n {τi = τi} {τe} Ei b (τ′ , L , A) = τ′ , inj₂ (τi , Ei , τe , b , L) , A

    calls-int : ∀ n {tv args avs args′ avs′ c σ τ ev τi σe σ′} → CallR σ args avs τ args′ avs′
              → PQ.Enter tv τ args′ avs′ c τi
              → PP.Leave c (PP.retsOf tv c) σ σe σ′
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR (HM.Just σe) r′)
              → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
    calls-int n {tv} {args} {avs} {args′} {avs′} {c} R Ei L (HM.Just τe , b , rr-just RR) =
      calls-int2 n {tv} {args′} {avs′} {c} Ei b (leaveR {tv} {args} {avs} {args′} {avs′} {c} R RR L)

    calls-in : ∀ n → CallsSim n × CallsCut n → ∀ {tv args avs args′ avs′ c σ τ ev σi σe σ′} → CallR σ args avs τ args′ avs′
             → PP.Leave c (PP.retsOf tv c) σ σe σ′ → PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi)
             → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
    calls-in n (cs , ct) {tv} {args} {avs} {args′} {avs′} {c} R L b (τi , Ei , Ri) =
      calls-int n {tv} {args} {avs} {args′} {avs′} {c} R Ei L (body n cs ct Ri b)

    calls-cut : ∀ n → CallsSim n × CallsCut n → ∀ {tv τ ev σi} {args′ avs′ c} → PP.Body.Body (PP.callsAt n) tv σi ev HM.Nothing
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi)
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut2 : ∀ n {tv τ ev τi} {args′ avs′ c} → PQ.Enter tv τ args′ avs′ c τi
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR HM.Nothing r′)
               → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut2 n {τi = τi} Ei (HM.Nothing , b , rr-none) = τi , Ei , b
    calls-cut n (cs , ct) {args′ = args′} {avs′} {c} b (τi , Ei , Ri) = calls-cut2 n {args′ = args′} {avs′ = avs′} {c = c} Ei (body n cs ct Ri b)

    ext-up : ∀ n {tv args′ avs′ c σ τ σ′ ev}
           → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR σ τ σ′ τ′)
    ext-up n (τ′ , d , A) = τ′ , inj₁ d , A

    calls zero = (λ {tv} {args} {avs} {args′} {avs′} {c} R d → extR {tv} {args} {avs} {args′} {avs′} {c} R d (outside tv (proj₁ d))) , (λ R ())
    calls (suc n) = done-step n (calls n) , cut-step n (calls n)

    done-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₁ d) =
      ext-up n {tv} {args′} {avs′} {c} (extR {tv} {args} {avs} {args′} {avs′} {c} R d (outside tv (proj₁ d)))
    done-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₂ (σi , Ei , σe , b , L)) =
      calls-in n cc {tv} {args} {avs} {args′} {avs′} {c} R L b (enterR {tv} {args} {avs} {args′} {avs′} {c} R Ei)

    cut-step n cc {tv} {args} {avs} {args′} {avs′} {c} R (σi , Ei , b) =
      calls-cut n cc {args′ = args′} {avs′ = avs′} {c = c} b (enterR {tv} {args} {avs} {args′} {avs′} {c} R Ei)

    -- A run of the input program from a function, from related states, is
    -- matched by a run of the output program: the same events, ending
    -- related.
    prog-sim : ∀ n {tv σ τ e r} → EntryR σ τ → PP.RunsAt n tv σ e r
             → Σ (HM.Maybe St) (λ r′ → PQ.RunsAt n tv τ e r′ × ResR r r′)
    prog-sim n R b = body n (proj₁ (calls n)) (proj₂ (calls n)) R b
