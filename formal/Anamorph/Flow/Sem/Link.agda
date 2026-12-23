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
-- (`EntryR`), at its return (`RetR`, on the registers it returns), and
-- after a call, in the caller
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
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers)
open import Anamorph.Flow.Sem using (World; done; cut; St; bytes; Floats; RegFile; Event; ECall; Name)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Maps using (keyed; lookup-keyed; fmapM)
import Haskell.Prim.Tuple as HT

import Haskell.Prim.Maybe as HM
open import Data.Maybe.Base using (just)

open import Anamorph.Flow.Sem.Compose using (Keeps; CallKeeps)

module Link2 (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (cfgQ : LiveCfg) (RFQ : RegFile cfgQ) (P : Proto) (E : Env)
             (progP progQ : List Func)
            (CallR   : St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
            (EntryR  : St → St → Set)
            (OutR    : St → St → Set)
            (RetR    : List Name → St → St → Set)
            (RetFR   : List Name → List Arg → St → List Arg → St → Set)
            (AfterR  : Conv → St → St → St → St → Set) where
  module PP = Prog cfg F RF P E progP
  module PQ = Prog cfgQ F RFQ P E progQ

  -- Calls that keep the relations, at depth n.
  CallsSim : ℕ → Set
  CallsSim n = ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
             → done (PP.callsAt n) tv args avs c σ σ′ ev
             → Σ St (λ τ′ → done (PQ.callsAt n) tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)

  CallsCut : ℕ → Set
  CallsCut n = ∀ {tv args avs args′ avs′ c σ τ ev} → CallR σ args avs τ args′ avs′
             → cut (PP.callsAt n) tv args avs c σ ev → cut (PQ.callsAt n) tv args′ avs′ c τ ev

  -- How two runs of a function end, related (it returns rs).
  data FinR (rs : List Name) : Final → Final → Set where
    fr-ret : ∀ {xs xs′ σ τ} → RetFR rs xs σ xs′ τ → FinR rs (fRet xs σ) (fRet xs′ τ)
    fr-out : ∀ {a σ τ} → OutR σ τ → FinR rs (fOut a σ) (fOut a τ)
    fr-end : ∀ {σ τ} → FinR rs (fEnd σ) (fEnd τ)
    fr-cut : FinR rs fCut fCut

  -- A pass's theorem for one function (f in the input, g in the output).
  FunSim : Func → Func → Set
  FunSim f g = ∀ n → CallsSim n → CallsCut n → ∀ {σ τ e fin} → EntryR σ τ
             → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e fin
             → Σ Final (λ fin′ → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRets f) fin fin′)

  -- How two runs of the program from a function end, related.
  data ResR (rs : List Name) : HM.Maybe St → HM.Maybe St → Set where
    rr-just : ∀ {σ τ} → RetR rs σ τ → ResR rs (HM.Just σ) (HM.Just τ)
    rr-none : ResR rs HM.Nothing HM.Nothing

  -- Of a function found in both programs: the output's, its theorem, the same returns.
  record Found (tv : ℕ) (f : Func) : Set where
    constructor found
    field
      fd-g    : Func
      fd-at   : lookupM (+ tv) PQ.byEntry ≡ HM.Just fd-g
      fd-sim  : FunSim f fd-g
      fd-rets : fRets fd-g ≡ fRets f
  open Found public

  -- A pass that maps each function, keeping its entry: each function is
  -- where it was.
  module Mapped (h : Func → Func) (h-entry : ∀ f → fEntry (h f) ≡ fEntry f) (prog-eq : progQ ≡ map h progP) where

    pairs-map : ∀ (xs : List Func) → map (λ x → (fEntry x HT., x)) (map h xs) ≡ map (λ x → (fEntry x HT., h x)) xs
    pairs-map []       = refl
    pairs-map (x ∷ xs) = cong₂ _∷_ (cong (HT._, h x) (h-entry x)) (pairs-map xs)

    lookup-map : ∀ a → lookupM a PQ.byEntry ≡ fmapM h (lookupM a PP.byEntry)
    lookup-map a =
      trans (cong (λ ps → lookupM a (keyed fEntry (λ f → f) ps)) prog-eq)
            (trans (cong (λ l → lookupM a (fromListM l)) (pairs-map progP)) (lookup-keyed fEntry h a progP))

    found-at : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just (h f)
    found-at tv f e = trans (lookup-map (+ tv)) (cong (fmapM h) e)

    outside-map : ∀ tv → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
    outside-map tv e = trans (lookup-map (+ tv)) (cong (fmapM h) e)

  module Theorem
    (funs    : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Found tv f)
    (outside : ∀ tv → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing)
    (enterR  : ∀ {tv args avs args′ avs′ c σ τ σi} → CallR σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi))
    (leaveR  : ∀ {tv f args avs args′ avs′ c σ τ σe τe σ′} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → CallR σ args avs τ args′ avs′ → RetR (fRets f) σe τe
             → PP.Leave c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR c σ τ σ′ τ′))
    (extR    : ∀ {tv args avs args′ avs′ c σ τ σ′ ev} → CallR σ args avs τ args′ avs′
             → PP.ExtDone tv args avs c σ σ′ ev → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
             → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′))
    (extTail : ∀ {tv σ τ σe} → EntryR σ τ → PP.ExtLeave (Std []) (ext E tv [] (mod2 PP.spW (PP.spOf σ)) (bytes σ)) (PP.spOf σ) σ σe
             → Σ St (λ τe → PQ.ExtLeave (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetR (lcClobbers cfg (Std [])) σe τe))
    -- what two related returns give, related
    (retR    : ∀ {rs xs xs′ σ τ vs} → RetFR rs xs σ xs′ τ → PP.evalR σ (map argVal xs) ≡ just vs
             → Σ (List ℕ) (λ vs′ → PQ.evalR τ (map argVal xs′) ≡ just vs′
                                 × RetR rs (PP.retSt (map argReg xs) vs σ) (PQ.retSt (map argReg xs′) vs′ τ)))
    -- where a tail call goes starts from related states
    (tailE   : ∀ {σ τ σ′} → OutR σ τ → PP.TailEnter σ σ′ → Σ St (λ τ′ → PQ.TailEnter τ τ′ × EntryR σ′ τ′))
    -- a tail call returns at least what its caller returns (checked)
    (tailR   : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → RetR (PP.bodyRets a) σe τe → RetR (fRets f) σe τe) where

    rets-at : ∀ {tv f} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → PP.bodyRets tv ≡ fRets f
    rets-at {tv} {f} h = cong (HM.maybe (lcClobbers cfg (Std [])) fRets) h

    rets-out : ∀ {tv} → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → PP.bodyRets tv ≡ lcClobbers cfg (Std [])
    rets-out {tv} h = cong (HM.maybe (lcClobbers cfg (Std [])) fRets) h

    res-tail : ∀ {n tv f σ e a σ1 r r′} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → ResR (PP.bodyRets a) r r′ → ResR (fRets f) r r′
    res-tail {n} h q (rr-just R) = rr-just (tailR {n} h q R)
    res-tail h q rr-none = rr-none

    body-ext : ∀ n {tv τ σe} → lookupM (+ tv) PP.byEntry ≡ HM.Nothing
             → Σ St (λ τe → PQ.ExtLeave (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetR (lcClobbers cfg (Std [])) σe τe)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (ECall tv [] ∷ []) r′ × ResR (PP.bodyRets tv) (HM.Just σe) r′)
    body-ext n {tv} {σe = σe} h (τe , X , RR) = HM.Just τe , PQ.Body.bExt (outside _ h) X , rr-just (subst (λ z → RetR z σe τe) (sym (rets-out h)) RR)

    -- A function's body, run from related states, at depth n.
    body : ∀ n → CallsSim n → CallsCut n → ∀ {tv σ τ e r} → EntryR σ τ
         → PP.Body.Body (PP.callsAt n) tv σ e r
         → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (PP.bodyRets tv) r r′)
    body-ret : ∀ n {tv f g τ e xs σe vs} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → PP.evalR σe (map argVal xs) ≡ just vs
             → Σ Final (λ fin′ → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRets f) (fRet xs σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (PP.bodyRets tv) (HM.Just (PP.retSt (map argReg xs) vs σe)) r′)
    body-ret2 : ∀ n {tv f g τ e xs xs′ σe τe vs} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
              → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e (fRet xs′ τe)
              → Σ (List ℕ) (λ vs′ → PQ.evalR τe (map argVal xs′) ≡ just vs′
                                  × RetR (fRets f) (PP.retSt (map argReg xs) vs σe) (PQ.retSt (map argReg xs′) vs′ τe))
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (PP.bodyRets tv) (HM.Just (PP.retSt (map argReg xs) vs σe)) r′)
    body-ret2 n {xs = xs} {xs′} {σe} {τe} {vs} hf hg r (vs′ , ev′ , R) =
      HM.Just (PQ.retSt (map argReg xs′) vs′ τe) , PQ.Body.bRet hg r ev′ ,
      rr-just (subst (λ z → RetR z (PP.retSt (map argReg xs) vs σe) (PQ.retSt (map argReg xs′) vs′ τe)) (sym (rets-at hf)) R)
    body-ret n {xs = xs} {σe} {vs} hf hg ev (fRet xs′ τe , r , fr-ret R) =
      body-ret2 n {xs = xs} {xs′} {σe} {τe} {vs} hf hg r (retR {xs = xs} {xs′} {σe} {τe} {vs} R ev)
    body-cut : ∀ n {tv f g τ e} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRets f) fCut fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (PP.bodyRets tv) HM.Nothing r′)
    body-cut n hg (fCut , r , fr-cut) = HM.Nothing , PQ.Body.bCut hg r , rr-none
    body-end : ∀ n {tv f g τ e σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
             → Σ Final (λ fin′ → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRets f) (fEnd σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR (PP.bodyRets tv) HM.Nothing r′)
    body-end n hg (fEnd τe , r , fr-end) = HM.Nothing , PQ.Body.bEnd hg r , rr-none
    body-tail2 : ∀ n {tv f σ σ0 g τ e e0 e′ a τ1 τ1′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
               → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ)
               → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e (fOut (+ a) τ1) → PQ.TailEnter τ1 τ1′
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) a τ1′ e′ r′ × ResR (PP.bodyRets a) r r′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR (PP.bodyRets tv) r r′)
    body-tail2 n {r = r} hf hg p q te (r′ , b , rr) =
      r′ , PQ.Body.bTail hg q te b , subst (λ z → ResR z r r′) (sym (rets-at hf)) (res-tail {n} hf p rr)

    body-tail3 : ∀ n → CallsSim n → CallsCut n → ∀ {tv f σ0 e0 g τ e a σ1 σ1′ τ1 e′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
               → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
               → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ1)
               → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e (fOut (+ a) τ1)
               → PP.Body.Body (PP.callsAt n) a σ1′ e′ r
               → Σ St (λ τ1′ → PQ.TailEnter τ1 τ1′ × EntryR σ1′ τ1′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR (PP.bodyRets tv) r r′)

    body-tail : ∀ n → CallsSim n → CallsCut n → ∀ {tv f σ0 e0 g τ e a σ1 σ1′ e′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
              → lookupM (+ tv) PQ.byEntry ≡ HM.Just g
              → Graph.Runs cfg F RF (PP.callsAt n) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ1)
              → Σ Final (λ fin′ → Graph.Runs cfgQ F RFQ (PQ.callsAt n) (fBlocks g) (fEntry g) τ e fin′ × FinR (fRets f) (fOut (+ a) σ1) fin′)
              → PP.TailEnter σ1 σ1′ → PP.Body.Body (PP.callsAt n) a σ1′ e′ r
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR (PP.bodyRets tv) r r′)
    body-tail n cs cc hf hg p (fOut _ τ1 , q , fr-out R) te b2 = body-tail3 n cs cc hf hg p q b2 (tailE R te)

    body-tail3 n cs cc hf hg p q b2 (τ1′ , te′ , R′) = body-tail2 n hf hg p q te′ (body n cs cc R′ b2)

    body n cs cc R (PP.Body.bRet {f = f} h r ev) = body-ret n h (fd-at (funs _ f h)) ev (fd-sim (funs _ f h) n cs cc R r)
    body n cs cc R (PP.Body.bCut {f = f} h r) = body-cut n {f = f} (fd-at (funs _ f h)) (fd-sim (funs _ f h) n cs cc R r)
    body n cs cc R (PP.Body.bEnd {f = f} h r) = body-end n {f = f} (fd-at (funs _ f h)) (fd-sim (funs _ f h) n cs cc R r)
    body n cs cc R (PP.Body.bTail {f = f} h r te b2) = body-tail n cs cc h (fd-at (funs _ f h)) r (fd-sim (funs _ f h) n cs cc R r) te b2
    body n cs cc {σ = σ} {τ} R (PP.Body.bExt {tv} {σe = σe} h X) = body-ext n {tv} {σe = σe} h (extTail R X)

    -- Every call keeps the relations, at every depth.
    calls : ∀ n → CallsSim n × CallsCut n
    done-step : ∀ n → CallsSim n × CallsCut n → CallsSim (suc n)
    cut-step : ∀ n → CallsSim n × CallsCut n → CallsCut (suc n)

    calls-int2 : ∀ n {tv g args′ avs′ c σ τ ev τi τe σ′} → lookupM (+ tv) PQ.byEntry ≡ HM.Just g → PQ.Enter tv τ args′ avs′ c τi
               → PQ.Body.Body (PQ.callsAt n) tv τi ev (HM.Just τe)
               → Σ St (λ τ′ → PQ.Leave c (fRets g) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR c σ τ σ′ τ′)
               → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
    calls-int2 n {g = g} {τi = τi} {τe} hg Ei b (τ′ , L , A) = τ′ , inj₂ (g , hg , τi , Ei , τe , b , L) , A

    calls-int : ∀ n {tv f args avs args′ avs′ c σ τ ev τi σe σ′} → (h : lookupM (+ tv) PP.byEntry ≡ HM.Just f) → CallR σ args avs τ args′ avs′
              → PQ.Enter tv τ args′ avs′ c τi
              → PP.Leave c (fRets f) (PP.callerBase σ args avs) σ σe σ′
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR (PP.bodyRets tv) (HM.Just σe) r′)
              → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
    calls-int n {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe = σe} {σ′} h R Ei L (HM.Just τe , b , rr-just RR) =
      calls-int2 n {tv} {fd-g (funs tv f h)} {args′} {avs′} {c} (fd-at (funs tv f h)) Ei b
        (subst (λ z → Σ St (λ τ′ → PQ.Leave c z (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR c σ τ σ′ τ′)) (sym (fd-rets (funs tv f h)))
               (leaveR {tv} {f} {args} {avs} {args′} {avs′} {c} h R (subst (λ z → RetR z σe τe) (rets-at h) RR) L))

    calls-in : ∀ n → CallsSim n × CallsCut n → ∀ {tv f args avs args′ avs′ c σ τ ev σi σe σ′} → (h : lookupM (+ tv) PP.byEntry ≡ HM.Just f)
             → CallR σ args avs τ args′ avs′
             → PP.Leave c (fRets f) (PP.callerBase σ args avs) σ σe σ′ → PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi)
             → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
    calls-in n (cs , ct) {tv} {f} {args} {avs} {args′} {avs′} {c} h R L b (τi , Ei , Ri) =
      calls-int n {tv} {f} {args} {avs} {args′} {avs′} {c} h R Ei L (body n cs ct Ri b)

    calls-cut2 : ∀ n {tv τ ev τi} {args′ avs′ c} → PQ.Enter tv τ args′ avs′ c τi
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR (PP.bodyRets tv) HM.Nothing r′)
               → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut2 n {τi = τi} Ei (HM.Nothing , b , rr-none) = τi , Ei , b

    calls-cut : ∀ n → CallsSim n × CallsCut n → ∀ {tv τ ev σi} {args′ avs′ c} → PP.Body.Body (PP.callsAt n) tv σi ev HM.Nothing
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR σi τi)
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut n (cs , ct) {tv} {τ} {args′ = args′} {avs′} {c} b (τi , Ei , Ri) = calls-cut2 n {tv} {τ} {args′ = args′} {avs′ = avs′} {c = c} Ei (body n cs ct Ri b)

    ext-up : ∀ n {tv args′ avs′ c σ τ σ′ ev}
           → Σ St (λ τ′ → PQ.ExtDone tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt (suc n)) tv args′ avs′ c τ τ′ ev × AfterR c σ τ σ′ τ′)
    ext-up n (τ′ , d , A) = τ′ , inj₁ d , A

    calls zero = (λ {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d → extR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d (outside tv (proj₁ d))) , (λ R ())
    calls (suc n) = done-step n (calls n) , cut-step n (calls n)

    done-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₁ d) =
      ext-up n {tv} {args′} {avs′} {c} {σ} {τ} (extR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d (outside tv (proj₁ d)))
    done-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₂ (f , h , σi , Ei , σe , b , L)) =
      calls-in n cc {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} h R L b (enterR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R Ei)

    cut-step n cc {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (σi , Ei , b) =
      calls-cut n cc {tv} {τ} {args′ = args′} {avs′ = avs′} {c = c} b (enterR {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R Ei)

    -- A run of the input program from a function, from related states, is
    -- matched by a run of the output program: the same events, ending
    -- related.
    prog-sim : ∀ n {tv σ τ e r} → EntryR σ τ → PP.RunsAt n tv σ e r
             → Σ (HM.Maybe St) (λ r′ → PQ.RunsAt n tv τ e r′ × ResR (PP.bodyRets tv) r r′)
    prog-sim n R b = body n (proj₁ (calls n)) (proj₂ (calls n)) R b

    -- as the passes compose it (Sem.Compose)
    keeps : Keeps PP.RunsAt PQ.RunsAt EntryR (λ tv → ResR (PP.bodyRets tv))
    keeps n tv R b = prog-sim n R b

    -- as callers see the program: from related callers, the same events,
    -- related after the return
    callKeeps : CallKeeps (λ n → done (PP.callsAt n)) (λ n → done (PQ.callsAt n)) (λ n → cut (PP.callsAt n)) (λ n → cut (PQ.callsAt n)) CallR AfterR
    callKeeps = record { ck-done = λ n → proj₁ (calls n) ; ck-cut = λ n → proj₂ (calls n) }

-- A pass that keeps the register file: both programs over one.
module Link (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func)
            (CallR   : St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
            (EntryR  : St → St → Set)
            (OutR    : St → St → Set)
            (RetR    : List Name → St → St → Set)
            (RetFR   : List Name → List Arg → St → List Arg → St → Set)
            (AfterR  : Conv → St → St → St → St → Set)
  = Link2 cfg F RF cfg RF P E progP progQ CallR EntryR OutR RetR RetFR AfterR
