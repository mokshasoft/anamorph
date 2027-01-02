-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bits.Live, which agda2hs compiles.)
--
-- trimBits, sound: what a function's blocks do, run from a state, what is
-- left of them does from the same state: the same calls in the same order,
-- and it ends the same way, alike on what is seen there (Flow.Live.Dse's
-- Match). Where the liveness by bits it is given is a solution (validBits,
-- checked as it runs); else the blocks are kept as they are. The premises
-- are dse's, and that a name overlaps itself alone (Flat).
module Anamorph.Flow.Bits.Run where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; _^_; ⊥)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Haskell.Prim.List using (map)
open import Data.Integer.Base using (+_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Bits.Asks
open import Anamorph.Flow.Bits.Live
open import Anamorph.Flow.Bits.Step
open import Anamorph.Flow.Live.Dse using (map-map; Match; mCut; mEnd; module Dse; mOut; mRet)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem hiding (done)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Target
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-F; if-T)
open import Anamorph.Prim.Names.Maps
open import Anamorph.Prim.Names.Member using (In; in-here; in-there; keyed)

module BitRuns (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (FL : Flat cfg RF) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd′ using (AllCalls; calls-[]; calls-∷)
  open BitSteps cfg F RF Wd Wd′ FL
  open Graph cfg F RF Wd
  module OG = Graph cfg F RF Wd′
  module D  = Dse cfg F RF Wd Wd′ FO

  -- -------------------------------------------------------------------------
  -- A block's statements

  record OutS (τ : St) (ss : List Stmt) (e : List Event) (l : LiveB) (σ′ : St) : Set where
    constructor outS-ok
    field
      τ′   : St
      runS : O.Exec τ ss τ′ e
      agrS : AgreeB l σ′ τ′

  kept : LiveB → List Stmt → List Stmt
  kept end ss = HT.fst (backB cfg end ss)

  start : LiveB → List Stmt → LiveB
  start end ss = HT.snd (backB cfg end ss)

  -- what stepB leaves of a statement and the rest
  kept-∷ : ∀ end s ss → kept end (s ∷ ss) ≡ left s (start end ss) ∷ kept end ss
  kept-∷ end s ss with backB cfg end ss
  ... | acc HT., l = cong HT.fst (step-is s acc l)

  start-∷ : ∀ end s ss → start end (s ∷ ss) ≡ lv s (start end ss)
  start-∷ end s ss with backB cfg end ss
  ... | acc HT., l = cong HT.snd (step-is s acc l)

  back-sim : ∀ end ss {σ τ σ′ e} → AllCalls ss → AgreeB (start end ss) σ τ → Exec σ ss σ′ e → OutS τ (kept end ss) e end σ′
  back-sim end []       _              ag xNil = outS-ok _ xNil ag
  back-sim end (s ∷ ss) {τ = τ} (calls-∷ c cs) ag (xCons {e = e} {e′ = e′} x xs) =
    subst (λ r → OutS τ r (e ++ˡ e′) end _) (sym (kept-∷ end s ss))
      (two (step-sim s (start end ss) c (subst (λ l → AgreeB l _ τ) (start-∷ end s ss) ag) x) xs)
    where
    two : ∀ {σ₁} → OutB τ (left s (start end ss)) e (start end ss) σ₁ → Exec σ₁ ss _ e′ → OutS τ (left s (start end ss) ∷ kept end ss) (e ++ˡ e′) end _
    two (outB-ok τ₁ x₁ a₁) ys with back-sim end ss cs a₁ ys
    ... | outS-ok τ₂ ys′ a₂ = outS-ok τ₂ (xCons x₁ ys′) a₂

  back-cut : ∀ end ss {σ τ e} → AllCalls ss → AgreeB (start end ss) σ τ → ExecCut σ ss e → O.ExecCut τ (kept end ss) e
  back-cut end (s ∷ ss) {τ = τ} (calls-∷ c cs) ag k =
    subst (λ r → O.ExecCut τ r _) (sym (kept-∷ end s ss)) (by k)
    where
    ag′ = subst (λ l → AgreeB l _ τ) (start-∷ end s ss) ag
    by : ∀ {e} → ExecCut _ (s ∷ ss) e → O.ExecCut τ (left s (start end ss) ∷ kept end ss) e
    by (cHere k′) = cHere (step-cut s (start end ss) c ag′ k′)
    by (cThere x xs) with step-sim s (start end ss) c ag′ x
    ... | outB-ok τ₁ x₁ a₁ = cThere x₁ (back-cut end ss cs a₁ xs)

  -- -------------------------------------------------------------------------
  -- A block's end

  agree-le : ∀ {a b σ τ} → leB a b ≡ True → AgreeB b σ τ → AgreeB a σ τ
  agree-le {a} {b} {σ} {τ} h (agreeB p m o₁ o₂) = agreeB (le-alike {σ} {τ} a b h p) m o₁ o₂

  module _ (byA : AddrMap Block) (starts : AddrMap LiveB) where
    NextB : Next → St → St → Set
    NextB (goTo a)   σ τ = AgreeB (succB cfg byA starts a) σ τ
    NextB (goRet xs) σ τ = AgreeB (wholeS (lcAtRet cfg xs)) σ τ
    NextB goEnd      σ τ = AgreeB (wholeS (lcAll cfg)) σ τ

    succs : List Integer → LiveB
    succs ts = foldr′ ts
      where foldr′ : List Integer → LiveB
            foldr′ ts = HP.foldr (λ s acc → joinB (succB cfg byA starts s) acc) emptyNM ts

    succs-alike : ∀ σ τ ts a → In a ts → Alikes (succs ts) σ τ → Alikes (succB cfg byA starts a) σ τ
    succs-alike σ τ (t ∷ ts) .t in-here      h = pairs-alike {σ} {τ} (succB cfg byA starts t) (proj₁ (join-alike {σ} {τ} (succB cfg byA starts t) (succs ts) h))
    succs-alike σ τ (t ∷ ts) a (in-there i) h = succs-alike σ τ ts a i (proj₂ (join-alike {σ} {τ} (succB cfg byA starts t) (succs ts) h))

    go-to : ∀ t a {σ τ} → In a t → Alikes (succs t) σ τ → AgreeB (succs t) σ τ → AgreeB (succB cfg byA starts a) σ τ
    go-to ts a {σ} {τ} i h ag = agreeB (succs-alike σ τ ts a i h) (memB ag) (okB₁ ag) (okB₂ ag)

    go-alike : ∀ t {nx σ τ} → AgreeB (outB cfg byA starts t) σ τ → Go σ t nx → OG.Go τ t nx × NextB nx σ τ
    go-alike (TRet xs)   ag gRet  = gRet , ag
    go-alike TEnd        ag gEnd  = gEnd , ag
    go-alike (TFall n)   ag gFall = gFall , go-to (n ∷ []) n in-here (asks ag) ag
    go-alike (TGoto g)   ag gGoto = gGoto , go-to (g ∷ []) g in-here (asks ag) ag
    go-alike (TIf c g n) {σ = σ} {τ} ag (gIfT h) =
      let (h′ , r) = whole-ev c (succs (g ∷ n ∷ [])) (asks ag) (memB ag) h
      in gIfT h′ , agreeB (succs-alike σ τ (g ∷ n ∷ []) g in-here r) (memB ag) (okB₁ ag) (okB₂ ag)
    go-alike (TIf c g n) {σ = σ} {τ} ag (gIfF h) =
      let (h′ , r) = whole-ev c (succs (g ∷ n ∷ [])) (asks ag) (memB ag) h
      in gIfF h′ , agreeB (succs-alike σ τ (g ∷ n ∷ []) n (in-there in-here) r) (memB ag) (okB₁ ag) (okB₂ ag)
    go-alike (TSwitch e cs) {σ = σ} {τ} ag (gSw {v = v} {a = a} h k) =
      let (h′ , r) = whole-ev e (succs (caseTargets cs)) (asks ag) (memB ag) h
      in gSw h′ k , agreeB (succs-alike σ τ (caseTargets cs) a (case-in cs (+ v) a k) r) (memB ag) (okB₁ ag) (okB₂ ag)

  -- -------------------------------------------------------------------------
  -- The blocks, where the liveness is a solution

  module _ (bs : List Block) (lvs : AddrMap LiveB) (valid : validBits cfg bs lvs ≡ True)
           (calls : ∀ b → In b bs → AllCalls (bStmts b)) where
    private
      byA    = byAddr bs
      starts = startsB cfg lvs bs
      bs′    = map (trimBlock cfg lvs) bs

    start-at : ∀ a b → lookupM a byA ≡ HM.Just b → succB cfg byA starts a ≡ startB cfg lvs b
    start-at a b h =
      trans (if-T (member-just a byA b h))
            (findWithDefault-just emptyNM a starts (startB cfg lvs b) (lookup-keyed-just bStart (startB cfg lvs) a bs b h))

    out-at : ∀ a → lookupM a byA ≡ HM.Nothing → succB cfg byA starts a ≡ wholeS (lcAll cfg)
    out-at a h = if-F (cong isJust h)

    byAddr-trim : byAddr bs′ ≡ keyed bStart (trimBlock cfg lvs) bs
    byAddr-trim = cong fromListM (map-map (λ b → (bStart b HT., b)) (trimBlock cfg lvs) bs)

    found′ : ∀ a b → lookupM a byA ≡ HM.Just b → lookupM a (byAddr bs′) ≡ HM.Just (trimBlock cfg lvs b)
    found′ a b h = trans (cong (lookupM a) byAddr-trim) (lookup-keyed-just bStart (trimBlock cfg lvs) a bs b h)

    missing′ : ∀ a → lookupM a byA ≡ HM.Nothing → lookupM a (byAddr bs′) ≡ HM.Nothing
    missing′ a h = trans (cong (lookupM a) byAddr-trim)
                     (trans (lookup-keyed bStart (trimBlock cfg lvs) a bs) (cong (fmapM (trimBlock cfg lvs)) h))

    holds : ∀ a b → lookupM a byA ≡ HM.Just b → leB (outB cfg byA starts (bTerm b)) (endB lvs b) ≡ True
    holds a b h = lookup-all (λ b → leB (outB cfg byA starts (bTerm b)) (endB lvs b)) bStart a bs b valid h

    at-start : ∀ {σ τ} a b → lookupM a byA ≡ HM.Just b → AgreeB (succB cfg byA starts a) σ τ → AgreeB (startB cfg lvs b) σ τ
    at-start a b h ag = subst (λ l → AgreeB l _ _) (start-at a b h) ag

    all-eq : ∀ ns {σ τ} → AgreeB (wholeS ns) σ τ → ∀ n → memberN n ns ≡ True → regs σ n ≡ regs τ n
    all-eq ns {σ} {τ} ag = whole-alike {σ} {τ} ns (asks ag)

    mutual
      runs-ok : ∀ {a σ τ e fin} → AgreeB (succB cfg byA starts a) σ τ → Runs bs a σ e fin → D.Done bs′ a τ e fin
      runs-ok ag rCut = D.done fCut rCut mCut
      runs-ok {a} ag (rOut h) =
        let ag′ = subst (λ l → AgreeB l _ _) (out-at a h) ag
        in D.done _ (rOut (missing′ a h)) (mOut (all-eq (lcAll cfg) ag′) (memB ag′))
      runs-ok {a} ag (rStopIn {b = b} h x) =
        D.done fCut (rStopIn (found′ a b h) (back-cut (endB lvs b) (bStmts b) (calls b (lookup-in bStart a bs b h)) (at-start a b h ag) x)) mCut
      runs-ok {a} ag (rStop {b = b} h x) =
        stop-ok a b h (back-sim (endB lvs b) (bStmts b) (calls b (lookup-in bStart a bs b h)) (at-start a b h ag) x)
      runs-ok {a} ag (rBlock {b = b} h x g th) =
        block-ok a b h (back-sim (endB lvs b) (bStmts b) (calls b (lookup-in bStart a bs b h)) (at-start a b h ag) x) g th

      stop-ok : ∀ {τ σ′ e} a b → lookupM a byA ≡ HM.Just b → OutS τ (kept (endB lvs b) (bStmts b)) e (endB lvs b) σ′ → D.Done bs′ a τ e fCut
      stop-ok a b h (outS-ok _ run _) = D.done fCut (rStop (found′ a b h) run) mCut

      block-ok : ∀ {τ σ′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b → OutS τ (kept (endB lvs b) (bStmts b)) e (endB lvs b) σ′
               → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin → D.Done bs′ a τ (e ++ˡ e′) fin
      block-ok a b h (outS-ok _ run agr) g th =
        let gn = go-alike byA starts (bTerm b) (agree-le {outB cfg byA starts (bTerm b)} {endB lvs b} (holds a b h) agr) g
        in block-then a b h run (proj₁ gn) (then-ok (proj₂ gn) th)

      block-then : ∀ {τ τ′ e e′ nx fin} a b → lookupM a byA ≡ HM.Just b → O.Exec τ (kept (endB lvs b) (bStmts b)) τ′ e → OG.Go τ′ (bTerm b) nx
                 → D.DoneT bs′ nx τ′ e′ fin → D.Done bs′ a τ (e ++ˡ e′) fin
      block-then a b h run g (D.doneT finT th m) = D.done finT (rBlock (found′ a b h) run g th) m

      then-ok : ∀ {nx σ τ e fin} → NextB byA starts nx σ τ → Then bs nx σ e fin → D.DoneT bs′ nx τ e fin
      then-ok ag (tTo r) = then-to (runs-ok ag r)
      then-ok ag (tRet {xs = xs}) = D.doneT _ tRet (mRet (all-eq (lcAtRet cfg xs) ag) (memB ag))
      then-ok ag tEnd = D.doneT _ tEnd (mEnd (all-eq (lcAll cfg) ag) (memB ag))

      then-to : ∀ {a τ e fin} → D.Done bs′ a τ e fin → D.DoneT bs′ (goTo a) τ e fin
      then-to (D.done fin′ run m) = D.doneT fin′ (tTo run) m

  -- -------------------------------------------------------------------------
  -- trimBits

  trim-by : ∀ bs lvs → (∀ b → In b bs → AllCalls (bStmts b)) → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin
          → ∀ v → validBits cfg bs lvs ≡ v → D.Done (if v then map (trimBlock cfg lvs) bs else bs) a σ e fin
  trim-by bs lvs calls {a} o r True  h = runs-ok bs lvs h calls (agreeB (λ n → same-ask (askAt n (succB cfg (byAddr bs) (startsB cfg lvs bs) a)) refl) (λ _ → refl) o o) r
  trim-by bs lvs calls o r False h =
    D.kept (D.SS.SRuns.runs-same bs (λ a b lk → D.calls-same (calls b (lookup-in bStart a bs b lk))) (D.SS.same-ok (λ _ → refl) (λ _ → refl) o o) r)

  trimBits-ok : ∀ bs → (∀ b → In b bs → AllCalls (bStmts b)) → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → D.Done (trimBits cfg bs) a σ e fin
  trimBits-ok bs calls o r = trim-by bs (liveBits cfg bs) calls o r (validBits cfg bs (liveBits cfg bs)) refl
