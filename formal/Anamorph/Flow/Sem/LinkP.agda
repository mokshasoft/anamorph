-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Linking with a ghost index and a premise of the run:
-- Sem.Link's theorem where each relation carries an index the pass
-- chooses (framePass's step 3: the stale set, its callers' frames held in
-- variables up the call stack), a callee's index made from its caller's
-- at the call (`enterG`) or a tail call (`tailG`), and where the input's
-- run is asked a premise the pass states of each function's run (`RunP`,
-- given what it asks of each call's result) and of each external call
-- (`ExtP`, `ExtTailP`). The premise of a whole run (`BodyP`) is built here
-- by the depth of the calls: a call into the program asks it of the
-- callee's body under the callee's index. Sem.Link is the instance with
-- one index and premises ⊤ (kept as it is, its users unchanged).
module Anamorph.Flow.Sem.LinkP where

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
open import Anamorph.Flow.Target using (lcClobbers; LiveCfg)
open import Anamorph.Flow.Sem using (World; done; cut; St; bytes; Floats; RegFile; Event; ECall; Name)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Maps using (lookup-keyed; fmapM)
open import Anamorph.Prim.Names.Member using (keyed)
import Haskell.Prim.Tuple as HT

import Haskell.Prim.Maybe as HM
open import Data.Maybe.Base using (just)

module LinkP (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (cfgQ : LiveCfg) (RFQof : ℕ → RegFile cfgQ) (P : Proto) (E : Env cp)
             (progP progQ : List Func)
             (G : Set)
             -- what the pass knows of a call site (framePass's step 3: its
             -- statement and the regions dead there)
             (Site : Set)
            (CallR   : ℕ → G → Site → ℕ → Conv → St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
            (EntryR  : ℕ → G → St → St → Set)
            (OutR    : ℕ → G → Integer → St → St → Set)
            (RetR    : ℕ → G → List Name → St → St → Set)
            (RetFR   : ℕ → G → List Name → List Arg → St → List Arg → St → Set)
            (AfterR  : ℕ → G → Site → Conv → St → St → St → St → Set)
            -- a callee's index: from its caller's (k, g) at a call, from
            -- the function's at a tail call (a call: the caller k, its index, the
            -- callee, the state at the call, the arguments, the convention)
            (enterG  : ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → G)
            (tailG   : ℕ → G → St → G)
            -- the premise of a function's run, given what it asks of each
            -- call's result (done and cut)
            (RunP    : ∀ n tv → G
                     → (Site → ∀ {t args avs c σ σ′ ev} → done (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ σ′ ev → Set)
                     → (Site → ∀ {t args avs c σ ev} → cut (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ ev → Set)
                     → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (Prog.callsAt cfg F RFof P E progP n tv) bs a σ e fin → Set)
            -- of an external call (from the caller k), and of a body run
            -- outside the program (its entry and end states)
            (ExtP     : ℕ → G → Site → ℕ → List Reg → List ℕ → Conv → St → Set)
            (ExtTailP : ℕ → G → St → St → Set) where
  module PP = Prog cfg F RFof P E progP
  module PQ = Prog cfgQ F RFQof P E progQ

  -- The premise of a run: of a function's, of each call's result, by the
  -- depth of the calls.
  mutual
    DoneP : ∀ n k → G → Site → ∀ {tv args avs c σ σ′ ev} → done (PP.callsAt n k) tv args avs c σ σ′ ev → Set
    DoneP zero    k g x {tv} {args} {avs} {c} {σ} d = ExtP k g x tv args avs c σ
    DoneP (suc n) k g x {tv} {args} {avs} {c} {σ} (inj₁ d) = ExtP k g x tv args avs c σ
    DoneP (suc n) k g x {tv} {args} {avs} {c} {σ} (inj₂ (f , h , σi , Ei , σe , b , L)) = BodyP n tv (enterG k g x tv σ args avs c) b

    CutP : ∀ n k → G → Site → ∀ {tv args avs c σ ev} → cut (PP.callsAt n k) tv args avs c σ ev → Set
    CutP zero    k g x ()
    CutP (suc n) k g x {tv} {args} {avs} {c} {σ} (σi , Ei , b) = BodyP n tv (enterG k g x tv σ args avs c) b

    BodyP : ∀ n tv → G → ∀ {σ e r} → PP.Body.Body (PP.callsAt n) tv σ e r → Set
    BodyP n tv g (PP.Body.bRet h r ev) = RunP n tv g (DoneP n tv g) (CutP n tv g) r
    BodyP n tv g (PP.Body.bCut h r)    = RunP n tv g (DoneP n tv g) (CutP n tv g) r
    BodyP n tv g (PP.Body.bEnd h r)    = RunP n tv g (DoneP n tv g) (CutP n tv g) r
    BodyP n tv g (PP.Body.bTail {a = a} {σ1 = σ1} h r te b2) = RunP n tv g (DoneP n tv g) (CutP n tv g) r × BodyP n a (tailG tv g σ1) b2
    BodyP n tv g (PP.Body.bExt {σ = σ} {σe = σe} h X) = ExtTailP tv g σ σe

  -- The calls of the function at k keep the relations, at depth n, where
  -- the run's premise holds of their results.
  CallsSim : ℕ → ℕ → Set
  CallsSim n k = ∀ {g tv args avs args′ avs′ c σ τ σ′ ev x} → CallR k g x tv c σ args avs τ args′ avs′
               → (d : done (PP.callsAt n k) tv args avs c σ σ′ ev) → DoneP n k g x d
               → Σ St (λ τ′ → done (PQ.callsAt n k) tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)

  CallsCut : ℕ → ℕ → Set
  CallsCut n k = ∀ {g tv args avs args′ avs′ c σ τ ev x} → CallR k g x tv c σ args avs τ args′ avs′
               → (d : cut (PP.callsAt n k) tv args avs c σ ev) → CutP n k g x d → cut (PQ.callsAt n k) tv args′ avs′ c τ ev

  Calls : ℕ → Set
  Calls n = ∀ k → CallsSim n k × CallsCut n k

  data FinR (tv : ℕ) (g : G) (rs : List Name) : Final → Final → Set where
    fr-ret : ∀ {xs xs′ σ τ} → RetFR tv g rs xs σ xs′ τ → FinR tv g rs (fRet xs σ) (fRet xs′ τ)
    fr-out : ∀ {a σ τ} → OutR tv g a σ τ → FinR tv g rs (fOut a σ) (fOut a τ)
    fr-end : ∀ {σ τ} → FinR tv g rs (fEnd σ) (fEnd τ)
    fr-cut : FinR tv g rs fCut fCut

  -- A pass's theorem for one function: from related states, a run of the
  -- input's whose premise holds is matched.
  FunSim : ℕ → Func → Func → Set
  FunSim tv f h = ∀ n → CallsSim n tv → CallsCut n tv → ∀ {g σ τ e fin} → EntryR tv g σ τ
                → (r : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e fin) → RunP n tv g (DoneP n tv g) (CutP n tv g) r
                → Σ Final (λ fin′ → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e fin′ × FinR tv g (fRets f) fin fin′)

  data ResR (tv : ℕ) (g : G) (rs : List Name) : HM.Maybe St → HM.Maybe St → Set where
    rr-just : ∀ {σ τ} → RetR tv g rs σ τ → ResR tv g rs (HM.Just σ) (HM.Just τ)
    rr-none : ResR tv g rs HM.Nothing HM.Nothing

  record Found (tv : ℕ) (f : Func) : Set where
    constructor found
    field
      fd-g    : Func
      fd-at   : lookupM (+ tv) PQ.byEntry ≡ HM.Just fd-g
      fd-sim  : FunSim tv f fd-g
      fd-rets : fRets fd-g ≡ fRets f
  open Found public

  -- A pass that maps each function, keeping its entry.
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
    (enterR  : ∀ {k g tv args avs args′ avs′ c σ τ σi x} → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR tv (enterG k g x tv σ args avs c) σi τi))
    -- a return: given the input callee's entry and run too (what it kept)
    (leaveR  : ∀ {n k g tv f args avs args′ avs′ c σ τ σi ev σe τe σ′ x} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → BodyP n tv (enterG k g x tv σ args avs c) b
             → RetR tv (enterG k g x tv σ args avs c) (fRets f) σe τe
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
             → Σ St (λ τ′ → PQ.Leave k c (fRets f) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR k g x c σ τ σ′ τ′))
    (extR    : ∀ {k g tv args avs args′ avs′ c σ τ σ′ ev x} → CallR k g x tv c σ args avs τ args′ avs′
             → PP.ExtDone k tv args avs c σ σ′ ev → ExtP k g x tv args avs c σ → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing
             → Σ St (λ τ′ → PQ.ExtDone k tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′))
    (extTail : ∀ {tv g σ τ σe} → EntryR tv g σ τ → PP.ExtLeave tv (Std []) (ext E tv [] (mod2 PP.spW (PP.spOf σ)) (bytes σ)) (PP.spOf σ) σ σe
             → ExtTailP tv g σ σe
             → Σ St (λ τe → PQ.ExtLeave tv (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetR tv g (lcClobbers cfg (Std [])) σe τe))
    (retR    : ∀ {tv g rs xs xs′ σ τ vs} → RetFR tv g rs xs σ xs′ τ → PP.evalR σ (map argVal xs) ≡ just vs
             → Σ (List ℕ) (λ vs′ → PQ.evalR τ (map argVal xs′) ≡ just vs′
                                 × RetR tv g rs (PP.retSt tv (map argReg xs) vs σ) (PQ.retSt tv (map argReg xs′) vs′ τ)))
    (tailE   : ∀ {tv g a σ τ σ′} → OutR tv g (+ a) σ τ → PP.TailEnter a σ σ′ → Σ St (λ τ′ → PQ.TailEnter a τ τ′ × EntryR a (tailG tv g σ) σ′ τ′))
    (tailR   : ∀ {n tv g f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → RetR a (tailG tv g σ1) (PP.bodyRets a) σe τe → RetR tv g (fRets f) σe τe) where

    rets-at : ∀ {tv f} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → PP.bodyRets tv ≡ fRets f
    rets-at {tv} {f} h = cong (HM.maybe (lcClobbers cfg (Std [])) fRets) h

    rets-out : ∀ {tv} → lookupM (+ tv) PP.byEntry ≡ HM.Nothing → PP.bodyRets tv ≡ lcClobbers cfg (Std [])
    rets-out {tv} h = cong (HM.maybe (lcClobbers cfg (Std [])) fRets) h

    res-tail : ∀ {n tv g f σ e a σ1 r r′} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
             → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
             → ResR a (tailG tv g σ1) (PP.bodyRets a) r r′ → ResR tv g (fRets f) r r′
    res-tail {n} {tv} {g} h q (rr-just R) = rr-just (tailR {n} {tv} {g} h q R)
    res-tail h q rr-none = rr-none

    body-ext : ∀ n {tv g τ σe} → lookupM (+ tv) PP.byEntry ≡ HM.Nothing
             → Σ St (λ τe → PQ.ExtLeave tv (Std []) (ext E tv [] (mod2 PQ.spW (PQ.spOf τ)) (bytes τ)) (PQ.spOf τ) τ τe × RetR tv g (lcClobbers cfg (Std [])) σe τe)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (ECall tv [] ∷ []) r′ × ResR tv g (PP.bodyRets tv) (HM.Just σe) r′)
    body-ext n {tv} {g} {σe = σe} h (τe , X , RR) = HM.Just τe , PQ.Body.bExt (outside _ h) X , rr-just (subst (λ z → RetR tv g z σe τe) (sym (rets-out h)) RR)

    body : ∀ n → Calls n → ∀ {tv g σ τ e r} → EntryR tv g σ τ
         → (b : PP.Body.Body (PP.callsAt n) tv σ e r) → BodyP n tv g b
         → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR tv g (PP.bodyRets tv) r r′)

    body-ret2 : ∀ n {tv g f h τ e xs xs′ σe τe vs} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
              → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e (fRet xs′ τe)
              → Σ (List ℕ) (λ vs′ → PQ.evalR τe (map argVal xs′) ≡ just vs′
                                  × RetR tv g (fRets f) (PP.retSt tv (map argReg xs) vs σe) (PQ.retSt tv (map argReg xs′) vs′ τe))
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR tv g (PP.bodyRets tv) (HM.Just (PP.retSt tv (map argReg xs) vs σe)) r′)
    body-ret2 n {tv} {g} {xs = xs} {xs′} {σe} {τe} {vs} hf hg r (vs′ , ev′ , R) =
      HM.Just (PQ.retSt tv (map argReg xs′) vs′ τe) , PQ.Body.bRet hg r ev′ ,
      rr-just (subst (λ z → RetR tv g z (PP.retSt tv (map argReg xs) vs σe) (PQ.retSt tv (map argReg xs′) vs′ τe)) (sym (rets-at hf)) R)

    body-ret : ∀ n {tv g f h τ e xs σe vs} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
             → PP.evalR σe (map argVal xs) ≡ just vs
             → Σ Final (λ fin′ → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e fin′ × FinR tv g (fRets f) (fRet xs σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR tv g (PP.bodyRets tv) (HM.Just (PP.retSt tv (map argReg xs) vs σe)) r′)
    body-ret n {tv} {g} {xs = xs} {σe} {vs} hf hg ev (fRet xs′ τe , r , fr-ret R) =
      body-ret2 n {tv} {g} {xs = xs} {xs′} {σe} {τe} {vs} hf hg r (retR {tv} {g} {xs = xs} {xs′} {σe} {τe} {vs} R ev)

    body-cut : ∀ n {tv g f h τ e} → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
             → Σ Final (λ fin′ → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e fin′ × FinR tv g (fRets f) fCut fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR tv g (PP.bodyRets tv) HM.Nothing r′)
    body-cut n hg (fCut , r , fr-cut) = HM.Nothing , PQ.Body.bCut hg r , rr-none

    body-end : ∀ n {tv g f h τ e σe} → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
             → Σ Final (λ fin′ → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e fin′ × FinR tv g (fRets f) (fEnd σe) fin′)
             → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ e r′ × ResR tv g (PP.bodyRets tv) HM.Nothing r′)
    body-end n hg (fEnd τe , r , fr-end) = HM.Nothing , PQ.Body.bEnd hg r , rr-none

    body-tail2 : ∀ n {tv g f σ σ0 h τ e e0 e′ a τ1 τ1′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
               → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ)
               → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e (fOut (+ a) τ1) → PQ.TailEnter a τ1 τ1′
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) a τ1′ e′ r′ × ResR a (tailG tv g σ) (PP.bodyRets a) r r′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR tv g (PP.bodyRets tv) r r′)
    body-tail2 n {tv} {g} {r = r} hf hg p q te (r′ , b , rr) =
      r′ , PQ.Body.bTail hg q te b , subst (λ z → ResR tv g z r r′) (sym (rets-at hf)) (res-tail {n} {tv} {g} hf p rr)

    body-tail3 : ∀ n → Calls n → ∀ {tv g f σ0 e0 h τ e a σ1 σ1′ τ1 e′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
               → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
               → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ1)
               → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e (fOut (+ a) τ1)
               → (b2 : PP.Body.Body (PP.callsAt n) a σ1′ e′ r) → BodyP n a (tailG tv g σ1) b2
               → Σ St (λ τ1′ → PQ.TailEnter a τ1 τ1′ × EntryR a (tailG tv g σ1) σ1′ τ1′)
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR tv g (PP.bodyRets tv) r r′)
    body-tail3 n cs {tv} {g} hf hg p q b2 p2 (τ1′ , te′ , R′) = body-tail2 n {tv} {g} hf hg p q te′ (body n cs R′ b2 p2)

    body-tail : ∀ n → Calls n → ∀ {tv g f σ0 e0 h τ e a σ1 σ1′ e′ r} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
              → lookupM (+ tv) PQ.byEntry ≡ HM.Just h
              → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ0 e0 (fOut (+ a) σ1)
              → Σ Final (λ fin′ → Graph.Runs cfgQ F (RFQof tv) (PQ.callsAt n tv) (fBlocks h) (fEntry h) τ e fin′ × FinR tv g (fRets f) (fOut (+ a) σ1) fin′)
              → PP.TailEnter a σ1 σ1′ → (b2 : PP.Body.Body (PP.callsAt n) a σ1′ e′ r) → BodyP n a (tailG tv g σ1) b2
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τ (e ++ˡ e′) r′ × ResR tv g (PP.bodyRets tv) r r′)
    body-tail n cs {tv} {g} {a = a} hf hg p (fOut _ τ1 , q , fr-out R) te b2 p2 = body-tail3 n cs {tv} {g} hf hg p q b2 p2 (tailE {tv} {g} {a} R te)

    body n cs {tv} R (PP.Body.bRet {f = f} h r ev) p = body-ret n h (fd-at (funs _ f h)) ev (fd-sim (funs _ f h) n (proj₁ (cs tv)) (proj₂ (cs tv)) R r p)
    body n cs {tv} {g} R (PP.Body.bCut {f = f} h r) p = body-cut n {g = g} {f = f} (fd-at (funs _ f h)) (fd-sim (funs _ f h) n (proj₁ (cs tv)) (proj₂ (cs tv)) R r p)
    body n cs {tv} {g} R (PP.Body.bEnd {f = f} h r) p = body-end n {g = g} {f = f} (fd-at (funs _ f h)) (fd-sim (funs _ f h) n (proj₁ (cs tv)) (proj₂ (cs tv)) R r p)
    body n cs {tv} R (PP.Body.bTail {f = f} h r te b2) (p , p2) = body-tail n cs h (fd-at (funs _ f h)) r (fd-sim (funs _ f h) n (proj₁ (cs tv)) (proj₂ (cs tv)) R r p) te b2 p2
    body n cs {g = g} {σ = σ} {τ} R (PP.Body.bExt {tv} {σe = σe} h X) p = body-ext n {tv} {g} {σe = σe} h (extTail R X p)

    -- Every call keeps the relations, at every depth.
    calls : ∀ n → Calls n
    done-step : ∀ n → Calls n → ∀ k → CallsSim (suc n) k
    cut-step : ∀ n → Calls n → ∀ k → CallsCut (suc n) k

    calls-int2 : ∀ n {k g tv h args′ avs′ c σ τ ev τi τe σ′ x} → lookupM (+ tv) PQ.byEntry ≡ HM.Just h → PQ.Enter tv τ args′ avs′ c τi
               → PQ.Body.Body (PQ.callsAt n) tv τi ev (HM.Just τe)
               → Σ St (λ τ′ → PQ.Leave k c (fRets h) (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR k g x c σ τ σ′ τ′)
               → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
    calls-int2 n {h = h} {τi = τi} {τe} hg Ei b (τ′ , L , A) = τ′ , inj₂ (h , hg , τi , Ei , τe , b , L) , A

    calls-int : ∀ n {k g tv f args avs args′ avs′ c σ τ ev σi τi σe σ′ x} → (h : lookupM (+ tv) PP.byEntry ≡ HM.Just f) → CallR k g x tv c σ args avs τ args′ avs′
              → PP.Enter tv σ args avs c σi → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe)) → BodyP n tv (enterG k g x tv σ args avs c) b
              → PQ.Enter tv τ args′ avs′ c τi
              → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′
              → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR tv (enterG k g x tv σ args avs c) (PP.bodyRets tv) (HM.Just σe) r′)
              → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
    calls-int n {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σe = σe} {σ′} {x} h R Ep b pb Ei L (HM.Just τe , b′ , rr-just RR) =
      calls-int2 n {k} {g} {tv} {fd-g (funs tv f h)} {args′} {avs′} {c} (fd-at (funs tv f h)) Ei b′
        (subst (λ z → Σ St (λ τ′ → PQ.Leave k c z (PQ.callerBase τ args′ avs′) τ τe τ′ × AfterR k g x c σ τ σ′ τ′)) (sym (fd-rets (funs tv f h)))
               (leaveR {n} {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} h R Ep b pb (subst (λ z → RetR tv (enterG k g x tv σ args avs c) z σe τe) (rets-at h) RR) L))

    calls-in : ∀ n → Calls n → ∀ {k g tv f args avs args′ avs′ c σ τ ev σi σe σ′ x} → (h : lookupM (+ tv) PP.byEntry ≡ HM.Just f)
             → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → PP.Leave k c (fRets f) (PP.callerBase σ args avs) σ σe σ′ → (b : PP.Body.Body (PP.callsAt n) tv σi ev (HM.Just σe))
             → BodyP n tv (enterG k g x tv σ args avs c) b
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR tv (enterG k g x tv σ args avs c) σi τi)
             → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
    calls-in n cs {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} h R Ep L b pb (τi , Ei , Ri) =
      calls-int n {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} h R Ep b pb Ei L (body n cs Ri b pb)

    calls-cut2 : ∀ n {tv g τ ev τi} {args′ avs′ c} → PQ.Enter tv τ args′ avs′ c τi
               → Σ (HM.Maybe St) (λ r′ → PQ.Body.Body (PQ.callsAt n) tv τi ev r′ × ResR tv g (PP.bodyRets tv) HM.Nothing r′)
               → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut2 n {τi = τi} Ei (HM.Nothing , b , rr-none) = τi , Ei , b

    calls-cut : ∀ n → Calls n → ∀ {tv g τ ev σi} {args′ avs′ c} → (b : PP.Body.Body (PP.callsAt n) tv σi ev HM.Nothing) → BodyP n tv g b
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR tv g σi τi)
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × PQ.Body.Body (PQ.callsAt n) tv τi ev HM.Nothing)
    calls-cut n cs {tv} {g} {τ} {args′ = args′} {avs′} {c} b pb (τi , Ei , Ri) = calls-cut2 n {tv} {g} {τ} {args′ = args′} {avs′ = avs′} {c = c} Ei (body n cs Ri b pb)

    ext-up : ∀ n {k g tv args′ avs′ c σ τ σ′ ev x}
           → Σ St (λ τ′ → PQ.ExtDone k tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
           → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
    ext-up n (τ′ , d , A) = τ′ , inj₁ d , A

    calls zero k = (λ {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d p → extR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d p (outside tv (proj₁ d))) , (λ R ())
    calls (suc n) k = done-step n (calls n) k , cut-step n (calls n) k

    done-step n cc k {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₁ d) p =
      ext-up n {k} {g} {tv} {args′} {avs′} {c} {σ} {τ} (extR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R d p (outside tv (proj₁ d)))
    done-step n cc k {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R (inj₂ (f , h , σi , Ei , σe , b , L)) p =
      calls-in n cc {k} {g} {tv} {f} {args} {avs} {args′} {avs′} {c} {σ} {τ} h R Ei L b p (enterR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R Ei)

    cut-step n cc k {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {ev} {x} R (σi , Ei , b) p =
      calls-cut n cc {tv} {enterG k g x tv σ args avs c} {τ} {args′ = args′} {avs′ = avs′} {c = c} b p (enterR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} R Ei)

    -- A run of the input program from a function, from related states,
    -- whose premise holds, is matched by a run of the output program: the
    -- same events, ending related.
    prog-sim : ∀ n {tv g σ τ e r} → EntryR tv g σ τ → (b : PP.RunsAt n tv σ e r) → BodyP n tv g b
             → Σ (HM.Maybe St) (λ r′ → PQ.RunsAt n tv τ e r′ × ResR tv g (PP.bodyRets tv) r r′)
    prog-sim n R b p = body n (calls n) R b p
