-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The same blocks in two worlds from states the same where P holds:
-- Sem.Same with "every name" made
-- "every name P holds of". A write keeps it (a register file's write
-- changes each name from that name alone), an expression that reads only
-- such names has the same value, and each call does that (from states
-- the same where P holds, done in the one world, it is done in the other
-- to states the same there; a cut inside it is too). Where a pass's check
-- fails and it keeps its input, the output's run may start from a state
-- that differs at names the code never reads (propagation's copies).
module Anamorph.Flow.Sem.SameP where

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
open import Anamorph.Flow.Sem.Laws using (callGv-P; CallP; storeAt-same)
open import Anamorph.Flow.Sem.Eval using (eval-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)

-- What the code reads, P holds of (of no world).
module ReadsOf (cfg : LiveCfg) (P : Name → Set) where
  -- An expression that reads only such names.
  ReadP : Expr → Set
  ReadP e = ∀ n → n ∈N namesE e → P n

  ReadsP : List Expr → Set
  ReadsP es = ∀ e → In e es → ReadP e

  -- And each end.
  TermP : Term → Set
  TermP t = ReadsP (termExprs t)

  -- A call's results read their registers.
  ResP : List Res → Set
  ResP rs = ∀ r → In r rs → P (regName (resReg r))

  NextP : Next → Set
  NextP (goRet xs) = ReadsP (map argVal xs)
  NextP _          = ⊤

  -- What a statement reads, and a call's arguments' registers.
  ReadsOK : Stmt → Set
  ReadsOK (Assign _ e)      = ReadP e
  ReadsOK (Store a e)       = ReadP a × ReadP e
  ReadsOK (Call t c args rs) = ReadP t × (ReadsP (map argVal args) × (CallP P cfg t args × ResP rs))
  ReadsOK _                 = ⊤

module SameP (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (P : Name → Set) where
  open RegFile RF
  open ReadsOf cfg P public
  module S  = Run cfg F RF Wd
  module SG = Graph cfg F RF Wd
  module T  = Run cfg F RF Wd′
  module TG = Graph cfg F RF Wd′

  -- The same at every name P holds of, memory the same, both states that can be.
  record Sm (σ τ : St) : Set where
    constructor same-ok
    field
      s-regs : ∀ n → P n → regs σ n ≡ regs τ n
      s-mem  : SameMem σ τ
      s-ok₁  : Ok (regs σ)
      s-ok₂  : Ok (regs τ)
  open Sm public

  -- What each call needs, of the statement.
  record SameCall (t : Expr) (c : Conv) (args : List Arg) : Set where
    field
      c-reads : CallP P cfg t args
      c-step : ∀ {tv gs vs σ τ σ′ ev} → (∀ r → In r gs → P (regName r)) → Sm σ τ → S.evalS σ t ≡ just tv → done Wd tv gs vs c σ σ′ ev
             → Σ St (λ τ′ → done Wd′ tv gs vs c τ τ′ ev × Sm σ′ τ′)
      c-cut  : ∀ {tv gs vs σ τ ev} → (∀ r → In r gs → P (regName r)) → Sm σ τ → S.evalS σ t ≡ just tv → cut Wd tv gs vs c σ ev → cut Wd′ tv gs vs c τ ev
  open SameCall public

  -- What each statement needs: it reads only such names; a call, its calls.
  SameS : Stmt → Set
  SameS (Assign _ e)      = ReadP e
  SameS (Store a e)       = ReadP a × ReadP e
  SameS (Call t c args rs) = ReadP t × (ReadsP (map argVal args) × (SameCall t c args × ResP rs))
  SameS _                 = ⊤

  data FinSm : Final → Final → Set where
    fsRet : ∀ {xs σ τ} → Sm σ τ → ReadsP (map argVal xs) → FinSm (fRet xs σ) (fRet xs τ)
    fsEnd : ∀ {σ τ} → Sm σ τ → FinSm (fEnd σ) (fEnd τ)
    fsOut : ∀ {a σ τ} → Sm σ τ → FinSm (fOut a σ) (fOut a τ)
    fsCut : FinSm fCut fCut

  ev-same : ∀ {σ τ} → Sm σ τ → ∀ e → ReadP e → S.evalS σ e ≡ S.evalS τ e
  ev-same {σ} {τ} q e h = eval-same F σ τ (s-mem q) e (λ n i → s-regs q n (h n i))

  evs-same : ∀ {σ τ} → Sm σ τ → ∀ es → ReadsP es → S.evalAll σ es ≡ S.evalAll τ es
  evs-same q []       h = refl
  evs-same q (e ∷ es) h =
    cong₂ (λ p r → p >>= λ v → r >>= λ vs → just (v ∷ vs)) (ev-same q e (h e in-here)) (evs-same q es (λ e′ i → h e′ (in-there i)))

  set-same : ∀ {σ τ} (r : Reg) (v : ℕ) → Sm σ τ → Sm (S.setReg r v σ) (S.setReg r v τ)
  set-same {σ} {τ} r v q = same-ok (λ n p → local r v (regs σ) (regs τ) n (s-regs q n p)) (s-mem q)
                                   (write-ok r v (regs σ) (s-ok₁ q)) (write-ok r v (regs τ) (s-ok₂ q))

  store-same : ∀ {σ τ} w x v → Sm σ τ → Sm (st (regs σ) (storeAt cp w x v (bytes σ))) (st (regs τ) (storeAt cp w x v (bytes τ)))
  store-same {σ} {τ} w x v q = same-ok (s-regs q) (λ a → storeAt-same cp (bytes σ) (bytes τ) (s-mem q) w x v a) (s-ok₁ q) (s-ok₂ q)

  -- A call's results, set alike where they read registers P holds of.
  after-same : ∀ {σ τ} rs → ResP rs → Sm σ τ → Sm (S.afterCall rs σ) (S.afterCall rs τ)
  after-same {σ} {τ} rs rp q =
    same-ok (λ n p → S.put-same P σ τ rs σ τ (λ r i → s-regs q (regName (resReg r)) (rp r i)) (s-regs q) n p)
            (λ a → trans (cong (λ m → m a) (S.put-bytes σ rs σ)) (trans (s-mem q a) (sym (cong (λ m → m a) (S.put-bytes τ rs τ)))))
            (S.put-ok σ rs σ (s-ok₁ q)) (S.put-ok τ rs τ (s-ok₂ q))

  call-fin : ∀ {τ t c args rs tv avs σ′ ev} → ResP rs → T.evalS τ t ≡ just tv → T.evalAll τ (map argVal args) ≡ just avs
           → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs τ) tv args avs) c τ τ′ ev × Sm σ′ τ′) → (∀ x → In x rs → Fits (resVar x))
           → Σ St (λ τ′ → T.Exec1 τ (Call t c args rs) τ′ ev × Sm (S.afterCall rs σ′) τ′)
  call-fin {rs = rs} rp ht ha (τ′ , d , q′) fr = T.afterCall rs τ′ , T.xCall ht ha d fr , after-same rs rp q′

  stmt-same : ∀ {σ τ s σ′ e} → Sm σ τ → SameS s → S.Exec1 σ s σ′ e → Σ St (λ τ′ → T.Exec1 τ s τ′ e × Sm σ′ τ′)
  stmt-same q pe (S.xAssign {r = r} {e} {v} h f) = _ , T.xAssign (trans (sym (ev-same q e pe)) h) f , set-same r v q
  stmt-same q (pa , pe) (S.xStore {a = a} {e} {x} {v} ha he) =
    _ , T.xStore (trans (sym (ev-same q a pa)) ha) (trans (sym (ev-same q e pe)) he) , store-same (bits (widthOf e)) x v q
  stmt-same {σ} {τ} q (pt , pas , sc , rp) (S.xCall {σ′ = σ′} {t = t} {c = c} {args = args} {tv = tv} {avs = avs} {ev = ev} ht ha d fr) =
    call-fin rp (trans (sym (ev-same q t pt)) ht) (trans (sym (evs-same q (map argVal args) pas)) ha)
      (subst (λ vs → Σ St (λ τ′ → done Wd′ tv (callGs cfg tv args avs) vs c τ τ′ ev × Sm σ′ τ′))
             (callGv-P P cfg t args tv avs (regs σ) (regs τ) (c-reads sc) (S.tgt-of ht) (s-regs q))
             (c-step sc (c-reads sc tv avs (S.tgt-of ht)) q ht d)) fr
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
  cut1-same {σ} {τ} q (pt , pas , sc , rp) (S.xCallCut {t = t} {c = c} {args = args} {tv = tv} {avs = avs} {ev = ev} ht ha k) =
    T.xCallCut (trans (sym (ev-same q t pt)) ht) (trans (sym (evs-same q (map argVal args) pas)) ha)
      (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs c τ ev)
             (callGv-P P cfg t args tv avs (regs σ) (regs τ) (c-reads sc) (S.tgt-of ht) (s-regs q))
             (c-cut sc (c-reads sc tv avs (S.tgt-of ht)) q ht k))

  cut-fin : ∀ {τ s ss τ₁ e e′} → T.Exec1 τ s τ₁ e → T.ExecCut τ₁ ss e′ → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
  cut-fin x₁ y = T.cThere x₁ y

  mutual
    cut-same : ∀ {σ τ ss e} → Sm σ τ → (∀ s → In s ss → SameS s) → S.ExecCut σ ss e → T.ExecCut τ ss e
    cut-same q sc (S.cHere k) = T.cHere (cut1-same q (sc _ in-here) k)
    cut-same q sc (S.cThere x xs) = cut-two (stmt-same q (sc _ in-here) x) (λ s i → sc s (in-there i)) xs

    cut-two : ∀ {τ s ss σ₁ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Sm σ₁ τ₁) → (∀ s → In s ss → SameS s) → S.ExecCut σ₁ ss e′
            → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
    cut-two (τ₁ , x₁ , q₁) sc′ xs′ = cut-fin x₁ (cut-same q₁ sc′ xs′)

  go-same : ∀ {σ τ t nx} → Sm σ τ → TermP t → SG.Go σ t nx → TG.Go τ t nx
  go-same q pt SG.gRet  = TG.gRet
  go-same q pt SG.gEnd  = TG.gEnd
  go-same q pt SG.gFall = TG.gFall
  go-same q pt SG.gGoto = TG.gGoto
  go-same q pt (SG.gIfT {c = c} h) = TG.gIfT (trans (sym (ev-same q c (pt c in-here))) h)
  go-same q pt (SG.gIfF {c = c} h) = TG.gIfF (trans (sym (ev-same q c (pt c in-here))) h)
  go-same q pt (SG.gSw {e = e} h i) = TG.gSw (trans (sym (ev-same q e (pt e in-here))) h) i

  go-next : ∀ {σ t nx} → TermP t → SG.Go σ t nx → NextP nx
  go-next pt SG.gRet       = pt
  go-next pt SG.gEnd       = tt
  go-next pt SG.gFall      = tt
  go-next pt SG.gGoto      = tt
  go-next pt (SG.gIfT h)   = tt
  go-next pt (SG.gIfF h)   = tt
  go-next pt (SG.gSw h i)  = tt

  module SRuns (bs : List Block)
               (sc : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → (∀ s → In s (bStmts b) → SameS s) × TermP (bTerm b)) where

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
      runs-same q (SG.rStop {a = a} {b = b} lk x) = stop-fin lk (exec-same q (proj₁ (sc a b lk)) x)
      runs-same q (SG.rStopIn {a = a} {b = b} lk x) = fCut , TG.rStopIn lk (cut-same q (proj₁ (sc a b lk)) x) , fsCut
      runs-same q (SG.rBlock {a = a} {b = b} lk x g th) = block-same lk (proj₂ (sc a b lk)) g th (exec-same q (proj₁ (sc a b lk)) x)

      block-same : ∀ {a b τ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → TermP (bTerm b) → SG.Go σ′ (bTerm b) nx → SG.Then bs nx σ′ e′ fin
                 → Σ St (λ τ′ → T.Exec τ (bStmts b) τ′ e × Sm σ′ τ′) → Σ Final (λ f → TG.Runs bs a τ (e ++ˡ e′) f × FinSm fin f)
      block-same lk pt g th (τ′ , x , q′) = blk-fin lk x (go-same q′ pt g) (then-same q′ (go-next pt g) th)

      then-same : ∀ {nx σ τ e fin} → Sm σ τ → NextP nx → SG.Then bs nx σ e fin → Σ Final (λ f → TG.Then bs nx τ e f × FinSm fin f)
      then-same q np (SG.tTo r) = th-to (runs-same q r)
      then-same q np SG.tRet    = _ , TG.tRet , fsRet q np
      then-same q np SG.tEnd    = _ , TG.tEnd , fsEnd q

  -- Of the worlds themselves: a call done in the input's from a state is
  -- done in the output's from one the same where P holds, to one the same
  -- there, given it reads its arguments from such names; and cut alike.
  record SameWorld : Set where
    field
      w-step : ∀ {tv gs avs c σ τ σ′ ev} → (∀ r → In r gs → P (regName r)) → Sm σ τ → done Wd tv gs avs c σ σ′ ev
             → Σ St (λ τ′ → done Wd′ tv gs avs c τ τ′ ev × Sm σ′ τ′)
      w-cut  : ∀ {tv gs avs c σ τ ev} → (∀ r → In r gs → P (regName r)) → Sm σ τ → cut Wd tv gs avs c σ ev → cut Wd′ tv gs avs c τ ev
  open SameWorld public

  world-calls : SameWorld → ∀ s → ReadsOK s → SameS s
  world-calls W (Call t c args _) (pt , pas , pr , rp) = pt , pas , record { c-reads = pr ; c-step = λ g q _ d → w-step W g q d ; c-cut = λ g q _ k → w-cut W g q k } , rp
  world-calls W (Assign _ _)  h = h
  world-calls W (Store _ _)   h = h
  world-calls W Ret           h = tt
  world-calls W (Goto _)      h = tt
  world-calls W (IfGoto _ _)  h = tt
  world-calls W (Switch _ _)  h = tt
  world-calls W (Intrinsic _) h = tt
  world-calls W (Comment _)   h = tt
  world-calls W (Todo _ _)    h = tt

  -- A function's blocks run in the one world from a state run in the other
  -- from one the same where P holds, ending the same there, given what
  -- they read P holds of.
  runs-world : SameWorld → ∀ bs → (∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → (∀ s → In s (bStmts b) → ReadsOK s) × TermP (bTerm b))
             → ∀ {a σ τ e fin} → Sm σ τ → SG.Runs bs a σ e fin → Σ Final (λ f → TG.Runs bs a τ e f × FinSm fin f)
  runs-world W bs rk q r = SRuns.runs-same bs (λ a b lk → (λ s i → world-calls W s (proj₁ (rk a b lk) s i)) , proj₂ (rk a b lk)) q r
