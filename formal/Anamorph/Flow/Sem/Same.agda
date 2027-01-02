-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The same blocks in two worlds:
-- where a pass's check fails it keeps its input, and the input runs in the
-- input's world, what is kept in the output's. From states the same, a run
-- in the one is a run in the other, seen alike, ending in states the same,
-- where each call does that (from states the same, done in the one world,
-- it is done in the other to states the same; a cut inside it is too).
module Anamorph.Flow.Sem.Same where

open import Haskell.Prelude using (Integer; String)
open import Haskell.Prim.List using (map)
import Haskell.Prim.Maybe as HM
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Target using (byAddr; LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (callGv-same; storeAt-same)
open import Anamorph.Flow.Sem.Eval using (eval-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

module SameW (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) where
  open RegFile RF
  module S  = Run cfg F RF Wd
  module SG = Graph cfg F RF Wd
  module T  = Run cfg F RF Wd′
  module TG = Graph cfg F RF Wd′

  -- The same at every name, memory the same, both states that can be.
  record Sm (σ τ : St) : Set where
    constructor same-ok
    field
      s-regs : ∀ n → regs σ n ≡ regs τ n
      s-mem  : SameMem σ τ
      s-ok₁  : Ok (regs σ)
      s-ok₂  : Ok (regs τ)
  open Sm public

  -- What each call needs, of the statement.
  record SameCall (t : Expr) (c : Conv) (args : List Arg) : Set where
    field
      c-step : ∀ {tv avs σ τ σ′ ev} → Sm σ τ → S.evalS σ t ≡ just tv
             → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev
             → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c τ τ′ ev × Sm σ′ τ′)
      c-cut  : ∀ {tv avs σ τ ev} → Sm σ τ → S.evalS σ t ≡ just tv
             → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ ev
             → cut Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c τ ev
  open SameCall public

  SameS : Stmt → Set
  SameS (Call t c args _) = SameCall t c args
  SameS _                 = ⊤

  data FinSm : Final → Final → Set where
    fsRet : ∀ {xs σ τ} → Sm σ τ → FinSm (fRet xs σ) (fRet xs τ)
    fsEnd : ∀ {σ τ} → Sm σ τ → FinSm (fEnd σ) (fEnd τ)
    fsOut : ∀ {a σ τ} → Sm σ τ → FinSm (fOut a σ) (fOut a τ)
    fsCut : FinSm fCut fCut

  ev-same : ∀ {σ τ} → Sm σ τ → ∀ e → S.evalS σ e ≡ S.evalS τ e
  ev-same {σ} {τ} q e = eval-same F σ τ (s-mem q) e (λ n _ → s-regs q n)

  evs-same : ∀ {σ τ} → Sm σ τ → ∀ es → S.evalAll σ es ≡ S.evalAll τ es
  evs-same q []       = refl
  evs-same q (e ∷ es) = cong₂ (λ p r → p >>= λ v → r >>= λ vs → just (v ∷ vs)) (ev-same q e) (evs-same q es)

  set-same : ∀ {σ τ} (r : Reg) (v : ℕ) → Sm σ τ → Sm (S.setReg r v σ) (S.setReg r v τ)
  set-same {σ} {τ} r v q = same-ok (λ n → local r v (regs σ) (regs τ) n (s-regs q n)) (s-mem q)
                                   (write-ok r v (regs σ) (s-ok₁ q)) (write-ok r v (regs τ) (s-ok₂ q))

  store-same : ∀ {σ τ} w x v → Sm σ τ → Sm (st (regs σ) (storeAt cp w x v (bytes σ))) (st (regs τ) (storeAt cp w x v (bytes τ)))
  store-same {σ} {τ} w x v q = same-ok (s-regs q) (λ a → storeAt-same cp (bytes σ) (bytes τ) (s-mem q) w x v a) (s-ok₁ q) (s-ok₂ q)

  -- A call's results, set alike.
  after-same : ∀ {σ τ} rs → Sm σ τ → Sm (S.afterCall rs σ) (S.afterCall rs τ)
  after-same {σ} {τ} rs q =
    same-ok (λ n → S.put-same (λ _ → ⊤) σ τ rs σ τ (λ r _ → s-regs q (regName (resReg r))) (λ m _ → s-regs q m) n tt)
            (λ a → trans (cong (λ m → m a) (S.put-bytes σ rs σ)) (trans (s-mem q a) (sym (cong (λ m → m a) (S.put-bytes τ rs τ)))))
            (S.put-ok σ rs σ (s-ok₁ q)) (S.put-ok τ rs τ (s-ok₂ q))

  call-fin : ∀ {τ t c args rs tv avs σ′ ev} → T.evalS τ t ≡ just tv → T.evalAll τ (map argVal args) ≡ just avs
           → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs τ) tv args avs) c τ τ′ ev × Sm σ′ τ′) → (∀ x → In x rs → Fits (resVar x))
           → Σ St (λ τ′ → T.Exec1 τ (Call t c args rs) τ′ ev × Sm (S.afterCall rs σ′) τ′)
  call-fin {rs = rs} ht ha (τ′ , d , q′) fr = T.afterCall rs τ′ , T.xCall ht ha d fr , after-same rs q′

  stmt-same : ∀ {σ τ s σ′ e} → Sm σ τ → SameS s → S.Exec1 σ s σ′ e → Σ St (λ τ′ → T.Exec1 τ s τ′ e × Sm σ′ τ′)
  stmt-same q sc (S.xAssign {r = r} {e} {v} h f) = _ , T.xAssign (trans (sym (ev-same q e)) h) f , set-same r v q
  stmt-same q sc (S.xStore {a = a} {e} {x} {v} ha he) =
    _ , T.xStore (trans (sym (ev-same q a)) ha) (trans (sym (ev-same q e)) he) , store-same (bits (widthOf e)) x v q
  stmt-same {σ} {τ} q sc (S.xCall {σ′ = σ′} {t = t} {c = c} {args = args} {tv = tv} {avs = avs} {ev = ev} ht ha d fr) =
    call-fin (trans (sym (ev-same q t)) ht) (trans (sym (evs-same q (map argVal args))) ha)
             (subst (λ vs → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) vs c τ τ′ ev × Sm σ′ τ′))
                    (callGv-same cfg (regs σ) (regs τ) tv args avs (s-regs q)) (c-step sc q ht d)) fr
  stmt-same q sc S.xComment   = _ , T.xComment , q
  stmt-same q sc S.xIntrinsic = _ , T.xIntrinsic , q

  exec-fin : ∀ {τ s ss τ₁ σ′ e e′} → T.Exec1 τ s τ₁ e → Σ St (λ τ′ → T.Exec τ₁ ss τ′ e′ × Sm σ′ τ′)
           → Σ St (λ τ′ → T.Exec τ (s ∷ ss) τ′ (e ++ˡ e′) × Sm σ′ τ′)
  exec-fin x₁ (τ′ , y , q′) = τ′ , T.xCons x₁ y , q′

  mutual
    exec-same : ∀ {σ τ ss σ′ e} → Sm σ τ → (∀ s → In s ss → SameS s) → S.Exec σ ss σ′ e → Σ St (λ τ′ → T.Exec τ ss τ′ e × Sm σ′ τ′)
    exec-same q sc S.xNil = _ , T.xNil , q
    exec-same q sc (S.xCons x xs) = exec-two (stmt-same q (sc _ in-here) x) (λ s i → sc s (in-there i)) xs

    exec-two : ∀ {τ s ss σ₁ σ′ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Sm σ₁ τ₁) → (∀ s → In s ss → SameS s) → S.Exec σ₁ ss σ′ e′
             → Σ St (λ τ′ → T.Exec τ (s ∷ ss) τ′ (e ++ˡ e′) × Sm σ′ τ′)
    exec-two (τ₁ , x₁ , q₁) sc′ xs′ = exec-fin x₁ (exec-same q₁ sc′ xs′)

  cut1-same : ∀ {σ τ s e} → Sm σ τ → SameS s → S.Cut1 σ s e → T.Cut1 τ s e
  cut1-same {σ} {τ} q sc (S.xCallCut {t = t} {c = c} {args = args} {tv = tv} {avs = avs} {ev = ev} ht ha k) =
    T.xCallCut (trans (sym (ev-same q t)) ht) (trans (sym (evs-same q (map argVal args))) ha)
               (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs c τ ev) (callGv-same cfg (regs σ) (regs τ) tv args avs (s-regs q)) (c-cut sc q ht k))

  cut-fin : ∀ {τ s ss τ₁ e e′} → T.Exec1 τ s τ₁ e → T.ExecCut τ₁ ss e′ → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
  cut-fin x₁ y = T.cThere x₁ y

  mutual
    cut-same : ∀ {σ τ ss e} → Sm σ τ → (∀ s → In s ss → SameS s) → S.ExecCut σ ss e → T.ExecCut τ ss e
    cut-same q sc (S.cHere k) = T.cHere (cut1-same q (sc _ in-here) k)
    cut-same q sc (S.cThere x xs) = cut-two (stmt-same q (sc _ in-here) x) (λ s i → sc s (in-there i)) xs

    cut-two : ∀ {τ s ss σ₁ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Sm σ₁ τ₁) → (∀ s → In s ss → SameS s) → S.ExecCut σ₁ ss e′
            → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
    cut-two (τ₁ , x₁ , q₁) sc′ xs′ = cut-fin x₁ (cut-same q₁ sc′ xs′)

  go-same : ∀ {σ τ t nx} → Sm σ τ → SG.Go σ t nx → TG.Go τ t nx
  go-same q SG.gRet  = TG.gRet
  go-same q SG.gEnd  = TG.gEnd
  go-same q SG.gFall = TG.gFall
  go-same q SG.gGoto = TG.gGoto
  go-same q (SG.gIfT {c = c} h) = TG.gIfT (trans (sym (ev-same q c)) h)
  go-same q (SG.gIfF {c = c} h) = TG.gIfF (trans (sym (ev-same q c)) h)
  go-same q (SG.gSw {e = e} h i) = TG.gSw (trans (sym (ev-same q e)) h) i

  module SRuns (bs : List Block) (sc : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → ∀ s → In s (bStmts b) → SameS s) where

    th-to : ∀ {a τ e fin} → Σ Final (λ f → TG.Runs bs a τ e f × FinSm fin f) → Σ Final (λ f → TG.Then bs (goTo a) τ e f × FinSm fin f)
    th-to (f , r , w) = f , TG.tTo r , w

    stop-fin : ∀ {a b τ σ′ e} → lookupM a (byAddr bs) ≡ HM.Just b → Σ St (λ τ′ → T.Exec τ (bStmts b) τ′ e × Sm σ′ τ′)
             → Σ Final (λ f → TG.Runs bs a τ e f × FinSm fCut f)
    stop-fin lk (τ′ , x , _) = fCut , TG.rStop lk x , fsCut

    blk-fin : ∀ {a b τ τ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → T.Exec τ (bStmts b) τ′ e → TG.Go τ′ (bTerm b) nx
            → Σ Final (λ f → TG.Then bs nx τ′ e′ f × FinSm fin f) → Σ Final (λ f → TG.Runs bs a τ (e ++ˡ e′) f × FinSm fin f)
    blk-fin lk x g (f , th , w) = f , TG.rBlock lk x g th , w

    mutual
      runs-same : ∀ {a σ τ e fin} → Sm σ τ → SG.Runs bs a σ e fin → Σ Final (λ f → TG.Runs bs a τ e f × FinSm fin f)
      runs-same q SG.rCut        = fCut , TG.rCut , fsCut
      runs-same q (SG.rOut lk)   = _ , TG.rOut lk , fsOut q
      runs-same q (SG.rStop {a = a} {b = b} lk x) = stop-fin lk (exec-same q (sc a b lk) x)
      runs-same q (SG.rStopIn {a = a} {b = b} lk x) = fCut , TG.rStopIn lk (cut-same q (sc a b lk) x) , fsCut
      runs-same q (SG.rBlock {a = a} {b = b} lk x g th) = block-same lk g th (exec-same q (sc a b lk) x)

      block-same : ∀ {a b τ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → SG.Go σ′ (bTerm b) nx → SG.Then bs nx σ′ e′ fin
                 → Σ St (λ τ′ → T.Exec τ (bStmts b) τ′ e × Sm σ′ τ′) → Σ Final (λ f → TG.Runs bs a τ (e ++ˡ e′) f × FinSm fin f)
      block-same lk g th (τ′ , x , q′) = blk-fin lk x (go-same q′ g) (then-same q′ th)

      then-same : ∀ {nx σ τ e fin} → Sm σ τ → SG.Then bs nx σ e fin → Σ Final (λ f → TG.Then bs nx τ e f × FinSm fin f)
      then-same q (SG.tTo r) = th-to (runs-same q r)
      then-same q SG.tRet    = _ , TG.tRet , fsRet q
      then-same q SG.tEnd    = _ , TG.tEnd , fsEnd q

  -- Of the worlds themselves: a call done in the input's from a state is
  -- done in the output's from one the same, to one the same; and cut alike.
  record SameWorld : Set where
    field
      w-step : ∀ {tv gs avs c σ τ σ′ ev} → Sm σ τ → done Wd tv gs avs c σ σ′ ev → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ ev × Sm σ′ τ′)
      w-cut  : ∀ {tv gs avs c σ τ ev} → Sm σ τ → cut Wd tv gs avs c σ ev → cut Wd′ tv gs avs c τ ev
  open SameWorld public

  world-calls : SameWorld → ∀ s → SameS s
  world-calls W (Call t c args _) = record { c-step = λ q _ d → w-step W q d ; c-cut = λ q _ k → w-cut W q k }
  world-calls W (Assign _ _)  = tt
  world-calls W (Store _ _)   = tt
  world-calls W Ret           = tt
  world-calls W (Goto _)      = tt
  world-calls W (IfGoto _ _)  = tt
  world-calls W (Switch _ _)  = tt
  world-calls W (Intrinsic _) = tt
  world-calls W (Comment _)   = tt
  world-calls W (Todo _ _)    = tt

  -- A function's blocks run in the one world from a state run in the other
  -- from one the same, ending the same.
  runs-world : SameWorld → ∀ bs {a σ τ e fin} → Sm σ τ → SG.Runs bs a σ e fin → Σ Final (λ f → TG.Runs bs a τ e f × FinSm fin f)
  runs-world W bs q r = SRuns.runs-same bs (λ a b lk s i → world-calls W s) q r
