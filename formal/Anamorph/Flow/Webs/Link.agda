-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- splitPointers, for one function of the program (plan 0.16, section 3,
-- the whole program, item 3): its theorem as linking asks it (`FunSim`).
-- The input's run crosses to the output's calls (SameLink.Crossing), where
-- splitPointers's theorem holds with its world's premise proved of the
-- program's calls (Sem.Worlds' webWorld); how it ends (`WMatch`) gives
-- linking's relation, given check (1) (`RetsKept`). At a jump out of the
-- function the theorem gives each machine register alike at its width:
-- a state that can be holds no more bits than that (`inRangeW`), and what
-- a function jumped to is given is such registers (`outCov`).
module Anamorph.Flow.Webs.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcOverlaps; lcClobbers)
open import Anamorph.Flow.Sem using (St; regs; bytes; Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Sem.Ret using (eval-world)
open import Anamorph.Flow.Sem.Worlds using (module ProgWebWorld)
open import Anamorph.Flow.Webs using (WebCfg; wcRegs; wcClob; wcCallRd; wcEntry; wcDef; webs)
open import Anamorph.Flow.Webs.Sim using (module WebsSim; AtW)
open import Anamorph.Flow.Webs.Graph using (module WebsGraph)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

module WebsLink (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (progP progQ : List Func)
  (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
         → RegFile.Ok (RFof k) ρ₁ → RegFile.Ok (RFof k) ρ₂ → RegFile.Ok (RFof k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → Prog.clobB cfg F RFof P E progQ c n ≡ Prog.clobB cfg F RFof P E progQ c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progQ) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
              → (elem n (fRets f) || Prog.clobB cfg F RFof P E progQ c n) ≡ (elem m (fRets f) || Prog.clobB cfg F RFof P E progQ c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB cfg F RFof P E progQ c (regName r) ≡ True)
  (wFrame : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFof k) r v ρ n ≡ ρ n)
  (listed : ∀ c n → Prog.clobB cfg F RFof P E progQ c n ≡ True → elem n (lcClobbers cfg c) ≡ True)
  (retsClob : ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progQ) ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True
            → Prog.clobB cfg F RFof P E progQ c n ≡ True)
  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open ProgEval cfg F using (evalR)

  -- One function's configuration (the function at tv, over its file): its
  -- webs, its entry, what its calls read; with the model's premises for it.
  module Fun (tv : ℕ) (wc : WebCfg)
    (clobEq : ∀ c → wcClob wc c ≡ lcClobbers cfg c)
    (spRdW  : ∀ t → In (pSp P) (wcCallRd wc t))
    (sp0RdW : ∀ t → In (MkReg sp0Name (regW (pSp P))) (wcCallRd wc t))
    -- a state that can be holds a register's bits and no more
    (inRangeW : ∀ ρ r → RegFile.Ok (RFof tv) ρ → In r (wcRegs wc) → ρ (regName r) ≡ + mod2 (bits (regW r)) (ρ (regName r)))
    -- what a function jumped to is given is such registers
    (outCov : ∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → Σ Reg (λ r → In r (wcRegs wc) × regName r ≡ n))
    -- a web's name fits as its register does (one width per name)
    (defFit : ∀ a i r → RegFile.Fits (RFof tv) r → RegFile.Fits (RFof tv) (MkReg (wcDef wc a i (regName r)) (regW r))) where
    open RegFile (RFof tv)

    -- Alike at their widths, both states that can be: the same.
    out-by : ∀ {σ τ} → AtW (wcRegs wc) σ τ → Ok (regs σ) → Ok (regs τ) → ∀ m → Σ Reg (λ r → In r (wcRegs wc) × regName r ≡ m)
           → regs σ m ≡ regs τ m
    out-by {σ} {τ} at o₁ o₂ .(regName r) (r , i , refl) =
      trans (inRangeW (regs σ) r o₁ i) (trans (cong +_ (at r i)) (sym (inRangeW (regs τ) r o₂ i)))

    module _ (n : ℕ) (cs : CallsSim n tv) (cc : CallsCut n tv) where
      open SameW cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) using (Sm; s-regs; s-mem; FinSm; fsRet; fsEnd; fsOut; fsCut; evs-same; same-ok; runs-world)
      open WebsGraph cfg F (RFof tv) (PQ.callsAt n tv) wc using (WMatch; wRet; wEnd; wOut; wCut; webs-ok)
      open WebsSim cfg F (RFof tv) (PQ.callsAt n tv) wc using (AllTyped)

      evR : ∀ {σ τ} → Sm σ τ → ∀ es → evalR σ es ≡ evalR τ es
      evR {σ} {τ} q es = trans (sym (eval-world cfg F (RFof tv) (PP.callsAt n tv) σ es)) (trans (evs-same q es) (eval-world cfg F (RFof tv) (PP.callsAt n tv) τ es))

      fin-w : ∀ f {fin mid fin′} → FinCov (fRets f) fin → FinSm fin mid → WMatch mid fin′ → FinR tv (fRets f) fin fin′
      fin-w f c (fsRet {xs} {σ} {τ} q) (wRet {ys = ys} {τ = τ′} hg hv hm) =
        fr-ret (sym hg
               , (λ vs h → trans (sym (eval-world cfg F (RFof tv) (PQ.callsAt n tv) τ′ (map argVal ys)))
                                (trans (sym hv) (trans (eval-world cfg F (RFof tv) (PQ.callsAt n tv) τ (map argVal xs)) (trans (sym (evR q (map argVal xs))) h))))
               , (λ m h → inj₁ (c m h)) , (λ a → trans (s-mem q a) (hm a)))
      fin-w f c (fsEnd q) (wEnd hm at o₁ o₂) = fr-end
      fin-w f c (fsOut {τ = τ} q) (wOut {τ = τ′} hm at o₁ o₂) =
        fr-out ((λ m h v → trans (s-regs q m) (out-by {τ} {τ′} at o₁ o₂ m (outCov m h v))) , (λ a → trans (s-mem q a) (hm a)))
      fin-w f c fsCut wCut = fr-cut

      webs-two : ∀ f out {τ e fin mid} → FinCov (fRets f) fin → FinSm fin mid
               → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) out (wcEntry wc) τ e fin′ × WMatch mid fin′)
               → wcEntry wc ≡ fEntry f
               → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) out (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
      webs-two f out {τ} {e} c fs (fin′ , r′ , w) ew =
        fin′ , subst (λ a → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) out a τ e fin′) ew r′ , fin-w f c fs w

      webs-mid : ∀ f out {τ e fin} → wcEntry wc ≡ fEntry f → (∀ b → In b (fBlocks f) → AllTyped (bStmts b))
               → webs wc (fBlocks f) ≡ HM.Just out → Ok (regs τ) → FinCov (fRets f) fin
               → Σ Final (λ mid → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks f) (fEntry f) τ e mid × FinSm fin mid)
               → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) out (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
      webs-mid f out {τ} {e} ew ty h o c (mid , r , fs) =
        webs-two f out c fs
          (webs-ok (ProgWebWorld.webWorld cfg F RFof P E progQ okMix clobClosed retsClosed modesClob wc wFrame clobEq listed retsClob spRdW sp0RdW n tv) defFit
                   (fBlocks f) out ty h (λ a → refl) (λ _ → refl) o o
                   (subst (λ a → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (fBlocks f) a τ e mid) (sym ew) r))
          ew

    -- splitPointers's theorem, of one function: given check (1) and the
    -- statements typed.
    webs-fun : ∀ f out → wcEntry wc ≡ fEntry f → RetsKept f
             → (∀ n b → In b (fBlocks f) → WebsSim.AllTyped cfg F (RFof tv) (PQ.callsAt n tv) wc (bStmts b))
             → webs wc (fBlocks f) ≡ HM.Just out
             → FunSim tv f (MkFunc (fEntry f) out (fRets f))
    webs-fun f out ew K ty h n cs cc ((hr , hm) , o₁ , o₂ , _) r =
      webs-mid n cs cc f out ew (ty n) h o₂ (kept-fin n tv f K r)
        (SameW.runs-world cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Crossing.same-world n tv cs cc) (fBlocks f) (SameW.same-ok hr hm o₁ o₂) r)

  -- Of every function, each with its configuration (`wcOf`, the
  -- analysis's) and the model's premises for it: its webs where they are
  -- found, else as it was. The whole program.
  record WebFn (tv : ℕ) (wc : WebCfg) (f : Func) : Set where
    field
      wf-clob    : ∀ c → wcClob wc c ≡ lcClobbers cfg c
      wf-spRd    : ∀ t → In (pSp P) (wcCallRd wc t)
      wf-sp0Rd   : ∀ t → In (MkReg sp0Name (regW (pSp P))) (wcCallRd wc t)
      wf-inRange : ∀ ρ r → RegFile.Ok (RFof tv) ρ → In r (wcRegs wc) → ρ (regName r) ≡ + mod2 (bits (regW r)) (ρ (regName r))
      wf-outCov  : ∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → Σ Reg (λ r → In r (wcRegs wc) × regName r ≡ n)
      wf-entry   : wcEntry wc ≡ fEntry f
      wf-kept    : RetsKept f
      wf-typed   : ∀ n b → In b (fBlocks f) → WebsSim.AllTyped cfg F (RFof tv) (PQ.callsAt n tv) wc (bStmts b)
      wf-defFit  : ∀ a i r → RegFile.Fits (RFof tv) r → RegFile.Fits (RFof tv) (MkReg (wcDef wc a i (regName r)) (regW r))

  websF : (Func → WebCfg) → Func → Func
  websF wcOf f = HM.maybe f (λ out → MkFunc (fEntry f) out (fRets f)) (webs (wcOf f) (fBlocks f))

  wents : ∀ f (m : HM.Maybe (List Block)) → fEntry (HM.maybe f (λ out → MkFunc (fEntry f) out (fRets f)) m) ≡ fEntry f
  wents f HM.Nothing    = refl
  wents f (HM.Just out) = refl

  wrets : ∀ f (m : HM.Maybe (List Block)) → fRets (HM.maybe f (λ out → MkFunc (fEntry f) out (fRets f)) m) ≡ fRets f
  wrets f HM.Nothing    = refl
  wrets f (HM.Just out) = refl

  web-m : ∀ tv wc f → WebFn tv wc f → (m : HM.Maybe (List Block)) → webs wc (fBlocks f) ≡ m
        → FunSim tv f (HM.maybe f (λ out → MkFunc (fEntry f) out (fRets f)) m)
  web-m tv wc f W HM.Nothing    h = one-world tv f (fBlocks f) (λ n o r → r)
  web-m tv wc f W (HM.Just out) h =
    Fun.webs-fun tv wc (WebFn.wf-clob W) (WebFn.wf-spRd W) (WebFn.wf-sp0Rd W) (WebFn.wf-inRange W) (WebFn.wf-outCov W) (WebFn.wf-defFit W)
      f out (WebFn.wf-entry W) (WebFn.wf-kept W) (WebFn.wf-typed W) h

  module Whole (wcOf : Func → WebCfg) (pe : progQ ≡ map (websF wcOf) progP) (ts : TailSub)
               (fnOK : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → WebFn tv (wcOf f) f) where
    open MappedWhole (websF wcOf) (λ f → wents f (webs (wcOf f) (fBlocks f))) (λ f → wrets f (webs (wcOf f) (fBlocks f))) pe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → web-m tv (wcOf f) f (fnOK tv f e) (webs (wcOf f) (fBlocks f)) refl) public
