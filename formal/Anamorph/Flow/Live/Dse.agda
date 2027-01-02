-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- dse, sound: what a function's blocks do, run from
-- a state, what dse makes of them does from the same state: the same calls
-- in the same order, and it ends the same way, in a state that agrees on
-- what is seen there (at a return lcAtRet, else lcAll; all of memory).
--
-- Where the liveness it is given is a solution (validLive, checked as dse
-- runs) by each block's backBlock (Anamorph.Flow.Live.Back); else dse keeps
-- the blocks as they are. The premises: of each statement, what a call
-- reads and changes (CallSpec) and a register write well typed; and the
-- float operations of the evaluator the liveness simplifies with, the
-- model's (FloatsOK).
module Anamorph.Flow.Live.Dse where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Live.Back
open import Anamorph.Flow.Live.Parts using (FloatsOK; module PartsOK)
open import Anamorph.Flow.Sem hiding (done)
import Anamorph.Flow.Sem as FS
open import Anamorph.Flow.Sem.Same using (module SameW)
import Data.Product.Base as P
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there; keyed)
open import Anamorph.Prim.Names.Maps

import Haskell.Prim.Maybe as HM
import Data.Integer.Base
open import Data.Integer.Base using (+_)
open import Haskell.Data.Maybe using (isJust)

-- How a run ends, seen alike.
data Match (cfg : LiveCfg) : Final → Final → Set where
  mRet : ∀ {xs σ₁ σ₂} → SameOn (lcAtRet cfg xs) σ₁ σ₂ → SameMem σ₁ σ₂ → Match cfg (fRet xs σ₁) (fRet xs σ₂)
  mEnd : ∀ {σ₁ σ₂} → SameOn (lcAll cfg) σ₁ σ₂ → SameMem σ₁ σ₂ → Match cfg (fEnd σ₁) (fEnd σ₂)
  mOut : ∀ {a σ₁ σ₂} → SameOn (lcAll cfg) σ₁ σ₂ → SameMem σ₁ σ₂ → Match cfg (fOut a σ₁) (fOut a σ₂)
  mCut : Match cfg fCut fCut

match-refl : ∀ cfg fin → Match cfg fin fin
match-refl cfg (fRet xs σ) = mRet (λ _ _ → refl) (λ _ → refl)
match-refl cfg (fEnd σ)    = mEnd (λ _ _ → refl) (λ _ → refl)
match-refl cfg (fOut a σ)  = mOut (λ _ _ → refl) (λ _ → refl)
match-refl cfg fCut        = mCut

-- The blocks, by address, as dse makes them.
map-map : ∀ {A B C : Set} (g : B → C) (f : A → B) xs → map g (map f xs) ≡ map (λ x → g (f x)) xs
map-map g f []       = refl
map-map g f (x ∷ xs) = cong (g (f x) ∷_) (map-map g f xs)

byAddr-dse : ∀ cfg lv bs → byAddr (map (dseWith cfg lv) bs) ≡ keyed bStart (dseWith cfg lv) bs
byAddr-dse cfg lv bs = cong fromListM (map-map (λ b → (bStart b , b)) (dseWith cfg lv) bs)

-- A jump table's target is one of its targets.
nth-in : ∀ v (ts : List Integer) a → nthT v ts ≡ just a → In a ts
nth-in v     []       a ()
nth-in z     (t ∷ ts) a refl = in-here
nth-in (1+ v) (t ∷ ts) a h   = in-there (nth-in v ts a h)

-- Of the sets a list gives, the union holds each.
∈-unions-map : ∀ (f : Integer → NameSet) (xs : List Integer) a n → In a xs → n ∈N f a → n ∈N unionsN (map f xs)
∈-unions-map f (x ∷ xs) a n in-here      t = ∈-unionˡ n (f x) (unionsN (map f xs)) t
∈-unions-map f (x ∷ xs) a n (in-there i) t = ∈-unionʳ n (f x) (unionsN (map f xs)) (∈-unions-map f xs a n i t)

module Dse (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd′
  -- (any state, for the typing of what the simplifier gives)
  σ₀ : St
  σ₀ = st (λ _ → Data.Integer.Base.+_ 0) (λ _ → Data.Integer.Base.+_ 0)

  open Back cfg F RF Wd Wd′ (mach F σ₀) (PartsOK.CA cfg F RF Wd Wd′ FO σ₀)
  open Graph cfg F RF Wd
  module OG = Graph cfg F RF Wd′

  -- The ending of a run of the blocks dse keeps.
  record Done (bs′ : List Block) (a : Integer) (σ₂ : St) (e : List Event) (fin : Final) : Set where
    constructor done
    field
      fin′  : Final
      run′  : OG.Runs bs′ a σ₂ e fin′
      match : Match cfg fin fin′

  record DoneT (bs′ : List Block) (nx : Next) (σ₂ : St) (e : List Event) (fin : Final) : Set where
    constructor doneT
    field
      finT  : Final
      thenT : OG.Then bs′ nx σ₂ e finT
      matchT : Match cfg fin finT

  -- What the states agree on, where a block's end goes.
  module _ (byA : AddrMap Block) (starts : AddrMap NameSet) where
    NextAgree : Next → St → St → Set
    NextAgree (goTo a)   σ₁ σ₂ = Agree cfg RF (succNeeds cfg byA starts a) σ₁ σ₂
    NextAgree (goRet xs) σ₁ σ₂ = Agree cfg RF (lcAtRet cfg xs) σ₁ σ₂
    NextAgree goEnd      σ₁ σ₂ = Agree cfg RF (lcAll cfg) σ₁ σ₂

    record GoOK (t : Term) (nx : Next) (σ₁ σ₂ : St) : Set where
      constructor go-ok
      field
        go₂ : OG.Go σ₂ t nx
        nag : NextAgree nx σ₁ σ₂

    to-succ : ∀ {σ₁ σ₂} t a → In a (succsOf t) → Agree cfg RF (outGo cfg byA starts t) σ₁ σ₂ → Agree cfg RF (succNeeds cfg byA starts a) σ₁ σ₂
    to-succ t a i ag = agree-sub cfg RF
      (λ n u → ∈-unionʳ n (termNames t) _ (∈-unions-map (succNeeds cfg byA starts) (succsOf t) a n i u)) ag

    cond-same : ∀ {σ₁ σ₂} (e : Expr) t → (∀ n → n ∈N namesE e → n ∈N termNames t)
              → Agree cfg RF (outGo cfg byA starts t) σ₁ σ₂ → evalS σ₁ e ≡ evalS σ₂ e
    cond-same e t h ag = evalS-same e (λ n u → same ag n (∈-unionˡ n (termNames t) _ (h n u))) (mem ag)

    -- A block's end goes alike in states that agree on what is live there.
    go-same : ∀ {σ₁ σ₂} t nx → Agree cfg RF (outRaw cfg byA starts t) σ₁ σ₂ → Go σ₁ t nx → GoOK t nx σ₁ σ₂
    go-same (TRet xs) _ ag gRet = go-ok gRet ag
    go-same TEnd      _ ag gEnd = go-ok gEnd ag
    go-same (TFall n) _ ag gFall = go-ok gFall (to-succ (TFall n) n in-here ag)
    go-same (TGoto g) _ ag gGoto = go-ok gGoto (to-succ (TGoto g) g in-here ag)
    go-same (TIf c g n) _ ag (gIfT h) =
      go-ok (gIfT (trans (sym (cond-same c (TIf c g n) (one-names c) ag)) h)) (to-succ (TIf c g n) g in-here ag)
    go-same (TIf c g n) _ ag (gIfF h) =
      go-ok (gIfF (trans (sym (cond-same c (TIf c g n) (one-names c) ag)) h)) (to-succ (TIf c g n) n (in-there in-here) ag)
    go-same (TSwitch e ts) _ ag (gSw {v = v} {a = a} h k) =
      go-ok (gSw (trans (sym (cond-same e (TSwitch e ts) (one-names e) ag)) h) k) (to-succ (TSwitch e ts) a (case-in ts (+ v) a k) ag)

  -- -------------------------------------------------------------------------
  -- The blocks dse keeps, where the liveness is a solution

  module _ (pe : PartsEquiv) (ra : ResRegs) (bs : List Block) (lv : AddrMap NameSet)
           (valid : validLive cfg bs lv ≡ True)
           (calls : ∀ b → In b bs → AllCalls (bStmts b)) where
    private
      byA    = byAddr bs
      starts = startsOf cfg lv bs
      bs′    = map (dseWith cfg lv) bs

    endOf : Block → NameSet
    endOf b = findWithDefaultM emptyN (bStart b) lv

    -- Where a block starts, its start is what is live.
    start-at : ∀ a b → lookupM a byA ≡ HM.Just b → succNeeds cfg byA starts a ≡ startOf cfg lv b
    start-at a b h =
      trans (if-T (member-just a byA b h))
            (findWithDefault-just emptyN a starts (startOf cfg lv b) (lookup-keyed-just bStart (startOf cfg lv) a bs b h))

    out-at : ∀ a → lookupM a byA ≡ HM.Nothing → succNeeds cfg byA starts a ≡ lcAll cfg
    out-at a h = if-F (cong isJust h)

    -- dse's blocks are found where the blocks are.
    found′ : ∀ a b → lookupM a byA ≡ HM.Just b → lookupM a (byAddr bs′) ≡ HM.Just (dseWith cfg lv b)
    found′ a b h = trans (cong (lookupM a) (byAddr-dse cfg lv bs)) (lookup-keyed-just bStart (dseWith cfg lv) a bs b h)

    missing′ : ∀ a → lookupM a byA ≡ HM.Nothing → lookupM a (byAddr bs′) ≡ HM.Nothing
    missing′ a h = trans (cong (lookupM a) (byAddr-dse cfg lv bs))
                         (trans (lookup-keyed bStart (dseWith cfg lv) a bs) (cong (fmapM (dseWith cfg lv)) h))

    -- A block's end holds what those after it need.
    holds : ∀ a b → lookupM a byA ≡ HM.Just b → subsetN (outOf cfg byA starts b) (endOf b) ≡ True
    holds a b h = lookup-all (λ b → subsetN (outOf cfg byA starts b) (endOf b)) bStart a bs b valid h

    at-end : ∀ {σ₁ σ₂} a b → lookupM a byA ≡ HM.Just b → Agree cfg RF (expandLive cfg (endOf b)) σ₁ σ₂
           → Agree cfg RF (outRaw cfg byA starts (bTerm b)) σ₁ σ₂
    at-end {σ₁} {σ₂} a b h ag =
      agree (expand-same cfg RF {σ₁} {σ₂} (ok₁ ag) (ok₂ ag) (outRaw cfg byA starts (bTerm b))
               (λ n u → expand-same cfg RF {σ₁} {σ₂} (ok₁ ag) (ok₂ ag) (endOf b) (same ag) n
                          (∈-subset n (outOf cfg byA starts b) (endOf b) (holds a b h) u)))
            (mem ag) (ok₁ ag) (ok₂ ag)

    mutual
      runs-ok : ∀ {a σ₁ σ₂ e fin} → Agree cfg RF (succNeeds cfg byA starts a) σ₁ σ₂ → Runs bs a σ₁ e fin → Done bs′ a σ₂ e fin
      runs-ok ag rCut = done fCut rCut mCut
      runs-ok {a} ag (rOut h) =
        done _ (rOut (missing′ a h)) (out-match (subst (λ L → Agree cfg RF L _ _) (out-at a h) ag))
      runs-ok {a} ag (rBlock {b = b} h x g th) =
        block-ok a b h (backBlock-ok pe ra (endOf b) (bStmts b) (calls b (lookup-in bStart a bs b h))
                          (subst (λ L → Agree cfg RF L _ _) (start-at a b h) ag) x) g th

      runs-ok {a} ag (rStopIn {b = b} h x) =
        done fCut (rStopIn (found′ a b h) (backBlock-cut pe ra (endOf b) (bStmts b) (calls b (lookup-in bStart a bs b h))
                                            (subst (λ L → Agree cfg RF L _ _) (start-at a b h) ag) x)) mCut

      runs-ok {a} ag (rStop {b = b} h x) =
        stop-ok a b h (backBlock-ok pe ra (endOf b) (bStmts b) (calls b (lookup-in bStart a bs b h))
                         (subst (λ L → Agree cfg RF L _ _) (start-at a b h) ag) x)

      -- Cut after the statements: the same calls.
      stop-ok : ∀ {σ₂ σ₁′ e} a b → lookupM a byA ≡ HM.Just b
              → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endOf b)) σ₁′ → Done bs′ a σ₂ e fCut
      stop-ok a b h (out-ok σ₂′ run agr) = done fCut (rStop (found′ a b h) run) mCut

      block-ok : ∀ {σ₂ σ₁′ e e′ nx fin} a b → (h : lookupM a byA ≡ HM.Just b)
               → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endOf b)) σ₁′
               → Go σ₁′ (bTerm b) nx → Then bs nx σ₁′ e′ fin → Done bs′ a σ₂ (e ++ˡ e′) fin
      block-ok a b h (out-ok σ₂′ run agr) g th =
        block-go a b h run (go-same byA starts (bTerm b) _ (at-end a b h agr) g) th

      block-go : ∀ {σ₂ σ₁′ σ₂′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b
               → O.Exec σ₂ (bStmts (dseWith cfg lv b)) σ₂′ e → GoOK byA starts (bTerm b) nx σ₁′ σ₂′
               → Then bs nx σ₁′ e′ fin → Done bs′ a σ₂ (e ++ˡ e′) fin
      block-go a b h run (go-ok go₂ nag) th = block-then a b h run go₂ (then-ok nag th)

      block-then : ∀ {σ₂ σ₂′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b
                 → O.Exec σ₂ (bStmts (dseWith cfg lv b)) σ₂′ e → OG.Go σ₂′ (bTerm b) nx
                 → DoneT bs′ nx σ₂′ e′ fin → Done bs′ a σ₂ (e ++ˡ e′) fin
      block-then a b h run go₂ (doneT finT thenT matchT) = done finT (rBlock (found′ a b h) run go₂ thenT) matchT

      then-ok : ∀ {nx σ₁ σ₂ e fin} → NextAgree byA starts nx σ₁ σ₂ → Then bs nx σ₁ e fin → DoneT bs′ nx σ₂ e fin
      then-ok ag (tTo r) = then-to (runs-ok ag r)
      then-ok ag tRet = doneT _ tRet (mRet (same ag) (mem ag))
      then-ok ag tEnd = doneT _ tEnd (mEnd (same ag) (mem ag))

      then-to : ∀ {a σ₂ e fin} → Done bs′ a σ₂ e fin → DoneT bs′ (goTo a) σ₂ e fin
      then-to (done fin′ run′ match) = doneT fin′ (tTo run′) match

      out-match : ∀ {a σ₁ σ₂} → Agree cfg RF (lcAll cfg) σ₁ σ₂ → Match cfg (fOut a σ₁) (fOut a σ₂)
      out-match ag = mOut (same ag) (mem ag)

  -- -------------------------------------------------------------------------
  -- dse

  -- Where the check fails the blocks are kept: in the output's world, from
  -- the same state, each call done as in the input's (its premise, from
  -- states the same).
  module SS = SameW cfg F RF Wd Wd′

  gives-same : ∀ {c was σ₁ σ₂ σ₁′ tv gs vs ev} → SS.Sm σ₁ σ₂
             → P.Σ St (λ σ₂′ → FS.done Wd′ tv gs vs c σ₂ σ₂′ ev × CallGives c was σ₁ σ₂ σ₁′ σ₂′)
             → P.Σ St (λ τ′ → FS.done Wd′ tv gs vs c σ₂ τ′ ev P.× SS.Sm σ₁′ τ′)
  gives-same q (σ₂′ P., (d , g)) =
    σ₂′ P., (d P., SS.same-ok (λ n → g-regs g n (inj₂ (inj₂ (SS.s-regs q n)))) (g-mem g) (g-ok₁ g) (g-ok₂ g))

  call-same : ∀ s → CallsOK s → SS.SameS s
  call-same (Call t c args was) cs = record
    { c-step = λ q ht d → gives-same q (stepC cs ht (λ n _ → SS.s-regs q n) (SS.s-mem q) (SS.s-ok₁ q) (SS.s-ok₂ q) d)
    ; c-cut  = λ q ht k → cutC cs ht (λ n _ → SS.s-regs q n) (SS.s-mem q) (SS.s-ok₁ q) (SS.s-ok₂ q) k }
  call-same (Assign _ _) cs = tt
  call-same (Store _ _) cs = tt
  call-same Ret cs = tt
  call-same (Goto _) cs = tt
  call-same (IfGoto _ _) cs = tt
  call-same (Switch _ _) cs = tt
  call-same (Intrinsic _) cs = tt
  call-same (Comment _) cs = tt
  call-same (Todo _ _) cs = tt

  calls-same : ∀ {ss} → AllCalls ss → ∀ s → In s ss → SS.SameS s
  calls-same (calls-∷ c cs) s in-here      = call-same s c
  calls-same (calls-∷ c cs) s (in-there i) = calls-same cs s i

  fin-match : ∀ {fin fin′} → SS.FinSm fin fin′ → Match cfg fin fin′
  fin-match (SS.fsRet q) = mRet (λ n _ → SS.s-regs q n) (SS.s-mem q)
  fin-match (SS.fsEnd q) = mEnd (λ n _ → SS.s-regs q n) (SS.s-mem q)
  fin-match (SS.fsOut q) = mOut (λ n _ → SS.s-regs q n) (SS.s-mem q)
  fin-match SS.fsCut     = mCut

  kept : ∀ {bs a σ e fin} → P.Σ Final (λ f → OG.Runs bs a σ e f P.× SS.FinSm fin f) → Done bs a σ e fin
  kept (f P., (r P., w)) = done f r (fin-match w)

  agree-refl : ∀ L σ → Ok (regs σ) → Agree cfg RF L σ σ
  agree-refl L σ o = agree (λ _ _ → refl) (λ _ → refl) o o

  dse-by : PartsEquiv → ResRegs → ∀ bs lv → (∀ b → In b bs → AllCalls (bStmts b)) → ∀ {a σ e fin} → Ok (regs σ)
         → Runs bs a σ e fin → (v : Bool) → validLive cfg bs lv ≡ v
         → Done (if v then map (dseWith cfg lv) bs else bs) a σ e fin
  dse-by pe ra bs lv calls {a} {σ} o r True  h =
    runs-ok pe ra bs lv h calls (agree-refl (succNeeds cfg (byAddr bs) (startsOf cfg lv bs) a) σ o) r
  dse-by pe ra bs lv calls {a} {σ} o r False h =
    kept (SS.SRuns.runs-same bs (λ a b lk → calls-same (calls b (lookup-in bStart a bs b lk))) (SS.same-ok (λ _ → refl) (λ _ → refl) o o) r)

  -- dse is sound: what the blocks do from a state, what dse makes of them
  -- does from it, seen alike.
  dse-ok : ResRegs → ∀ bs → (∀ b → In b bs → AllCalls (bStmts b)) → ∀ {a σ e fin} → Ok (regs σ)
         → Runs bs a σ e fin → Done (dse cfg bs) a σ e fin
  dse-ok ra bs calls o r =
    dse-by (PartsOK.partsEquiv cfg F RF Wd Wd′ FO) ra bs (liveness cfg bs) calls o r (validLive cfg bs (liveness cfg bs)) refl

  -- The parameters (what the decompiler takes from liveIns at the entry):
  -- where the liveness is a solution, what the blocks do from a state, what
  -- dse makes of them does from any state that agrees with it on them.
  params-by : PartsEquiv → ResRegs → ∀ bs lv → validLive cfg bs lv ≡ True → (∀ b → In b bs → AllCalls (bStmts b))
            → ∀ {a b σ₁ σ₂ e fin} → lookupM a (byAddr bs) ≡ HM.Just b
            → Agree cfg RF (findWithDefaultM emptyN a (startsOf cfg lv bs)) σ₁ σ₂ → Runs bs a σ₁ e fin
            → Done (map (dseWith cfg lv) bs) a σ₂ e fin
  params-by pe ra bs lv v calls {a} {b} h ag r =
    runs-ok pe ra bs lv v calls
      (subst (λ L → Agree cfg RF L _ _)
             (trans (findWithDefault-just emptyN a (startsOf cfg lv bs) (startOf cfg lv b) (lookup-keyed-just bStart (startOf cfg lv) a bs b h))
                    (sym (start-at pe ra bs lv v calls a b h)))
             ag) r

  params-ok : ResRegs → ∀ bs → validLive cfg bs (liveness cfg bs) ≡ True → (∀ b → In b bs → AllCalls (bStmts b))
            → ∀ {a b σ₁ σ₂ e fin} → lookupM a (byAddr bs) ≡ HM.Just b
            → Agree cfg RF (findWithDefaultM emptyN a (liveIns cfg bs)) σ₁ σ₂ → Runs bs a σ₁ e fin
            → Done (dse cfg bs) a σ₂ e fin
  params-ok ra bs v calls h ag r =
    subst (λ bs′ → Done bs′ _ _ _ _) (sym (if-T {b = validLive cfg bs (liveness cfg bs)} v))
      (params-by (PartsOK.partsEquiv cfg F RF Wd Wd′ FO) ra bs (liveness cfg bs) v calls h ag r)
