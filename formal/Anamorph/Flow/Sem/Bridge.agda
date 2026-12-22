-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Flow.Sem's meaning and Flow.Sem.Res's agree where every call's result
-- gives a register to itself (plan 0.16, section 3): a run in the first is
-- a run in the second, with the same calls in the same order, ending alike
-- (each state the same at every name, memory the same). Written what it
-- reads, a register changes nothing (the register file's write-self), and
-- a call from states the same at every name gives states the same at every
-- name (CallExt; liveness's CallSpec gives it for a call whose results its
-- convention kills).
module Anamorph.Flow.Sem.Bridge where

open import Haskell.Prelude using (Integer; String)
open import Haskell.Prim.List using (map)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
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
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameMem; eval-same)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Res using (module RunR)
open import Anamorph.Flow.Prop.Seeds using (pairs-keyed; lookup-at; pair-inj)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed)

-- Every result of a call gives a register to itself.
SelfRes : List Res → Set
SelfRes rs = ∀ r → In r rs → resVar r ≡ resReg r

SelfS : Stmt → Set
SelfS (Assign _ _)    = ⊤
SelfS (Store _ _)     = ⊤
SelfS Ret             = ⊤
SelfS (Call _ _ _ rs) = SelfRes rs
SelfS (Goto _)        = ⊤
SelfS (IfGoto _ _)    = ⊤
SelfS (Switch _ _)    = ⊤
SelfS (Intrinsic _)   = ⊤
SelfS (Comment _)     = ⊤
SelfS (Todo _ _)      = ⊤

AllSelf : List Block → Set
AllSelf bs = ∀ b → In b bs → ∀ s → In s (bStmts b) → SelfS s

module Bridge (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wd Wd′ : World) where
  open RegFile RF
  module S  = Run cfg F RF Wd
  module SG = Graph cfg F RF Wd
  module T  = RunR cfg F RF Wd′
  module TG = Graph cfg F RF Wd′
  module TS = Run cfg F RF Wd′

  -- The same at every name, memory the same.
  record Same (σ τ : St) : Set where
    field
      s-regs : ∀ n → regs σ n ≡ regs τ n
      s-mem  : SameMem σ τ
      s-ok₁  : Ok (regs σ)
      s-ok₂  : Ok (regs τ)
  open Same public

  -- The premise: a call done from a state is done from one the same, in
  -- the other world, to a state the same (and a cut inside it is too).
  record CallExt : Set where
    field
      e-step : ∀ {tv args avs c σ τ σ′ ev} → Same σ τ → done Wd tv args avs c σ σ′ ev
             → Σ St (λ τ′ → done Wd′ tv args avs c τ τ′ ev × Same σ′ τ′)
      e-cut  : ∀ {tv args avs c σ τ ev} → Same σ τ → cut Wd tv args avs c σ ev → cut Wd′ tv args avs c τ ev

  data FinSame : Final → Final → Set where
    fsRet : ∀ {xs σ τ} → Same σ τ → FinSame (fRet xs σ) (fRet xs τ)
    fsEnd : ∀ {σ τ} → Same σ τ → FinSame (fEnd σ) (fEnd τ)
    fsOut : ∀ {a σ τ} → Same σ τ → FinSame (fOut a σ) (fOut a τ)
    fsCut : FinSame fCut fCut

  ev-same : ∀ {σ τ} → Same σ τ → ∀ e → S.evalS σ e ≡ S.evalS τ e
  ev-same {σ} {τ} q e = eval-same F σ τ (s-mem q) e (λ n _ → s-regs q n)

  evs-same : ∀ {σ τ} → Same σ τ → ∀ es → S.evalAll σ es ≡ S.evalAll τ es
  evs-same q []       = refl
  evs-same q (e ∷ es) = cong₂ (λ p r → p >>= λ v → r >>= λ vs → just (v ∷ vs)) (ev-same q e) (evs-same q es)

  set-same : ∀ {σ τ} (r : Reg) (v : ℕ) → Same σ τ → Same (S.setReg r v σ) (S.setReg r v τ)
  set-same {σ} {τ} r v q = record
    { s-regs = λ n → local r v (regs σ) (regs τ) n (s-regs q n)
    ; s-mem  = s-mem q
    ; s-ok₁  = write-ok r v (regs σ) (s-ok₁ q)
    ; s-ok₂  = write-ok r v (regs τ) (s-ok₂ q) }

  -- A result that gives a register to itself changes nothing.
  put-one : ∀ (σc τ₀ : St) (r : Res) → resVar r ≡ resReg r → (∀ n → regs τ₀ n ≡ regs σc n) → Ok (regs τ₀)
          → ∀ n → regs (S.setReg (resVar r) (T.resVal σc r) τ₀) n ≡ regs τ₀ n
  put-one σc τ₀ r e eq ok n =
    write-self (resVar r) (regs τ₀) (T.resVal σc r) n ok
      (trans (cong (mod2 (bits (regW (resVar r)))) (eq (regName (resVar r))))
        (trans (sym (mod2-id (bits (regW (resVar r))) (mod2-< (bits (regW (resVar r))) (regs σc (regName (resVar r))))))
               (cong (λ q → mod2 (bits (regW (resVar r))) (+ mod2 (bits (regW q)) (regs σc (regName q)))) e)))

  put-self : ∀ (σc : St) (rs : List Res) (τ₀ : St) → SelfRes rs → (∀ n → regs τ₀ n ≡ regs σc n) → Ok (regs τ₀)
           → (∀ n → regs (T.putRes σc rs τ₀) n ≡ regs σc n) × Ok (regs (T.putRes σc rs τ₀))
  put-self σc []       τ₀ sr eq ok = eq , ok
  put-self σc (r ∷ rs) τ₀ sr eq ok =
    put-self σc rs (S.setReg (resVar r) (T.resVal σc r) τ₀) (λ q i → sr q (in-there i))
      (λ n → trans (put-one σc τ₀ r (sr r in-here) eq ok n) (eq n)) (write-ok (resVar r) (T.resVal σc r) (regs τ₀) ok)

  put-bytes : ∀ (σc : St) (rs : List Res) (τ₀ : St) → ∀ a → bytes (T.putRes σc rs τ₀) a ≡ bytes τ₀ a
  put-bytes σc []       τ₀ a = refl
  put-bytes σc (r ∷ rs) τ₀ a = put-bytes σc rs (S.setReg (resVar r) (T.resVal σc r) τ₀) a

  module Steps (CE : CallExt) where
    open CallExt CE

    call-same : ∀ {σ τ} (rs : List Res) → SelfRes rs → Same σ τ → Same σ (T.afterCall rs τ)
    call-same {σ} {τ} rs sr q = record
      { s-regs = λ n → trans (s-regs q n) (sym (proj₁ (put-self τ rs τ sr (λ _ → refl) (s-ok₂ q)) n))
      ; s-mem  = λ a → trans (s-mem q a) (sym (put-bytes τ rs τ a))
      ; s-ok₁  = s-ok₁ q
      ; s-ok₂  = proj₂ (put-self τ rs τ sr (λ _ → refl) (s-ok₂ q)) }

    call-fin : ∀ {τ t c args rs tv avs σ′ ev} → TS.evalS τ t ≡ just tv → TS.evalAll τ (map argVal args) ≡ just avs → SelfRes rs
             → Σ St (λ τ′ → done Wd′ tv (map argReg args) avs c τ τ′ ev × Same σ′ τ′)
             → Σ St (λ τ′ → T.Exec1 τ (Call t c args rs) τ′ ev × Same σ′ τ′)
    call-fin ht ha sr (τ′ , d , q′) = _ , T.xCall ht ha d , call-same _ sr q′

    store-same : ∀ {σ τ} w x v → Same σ τ → Same (st (regs σ) (storeAt w x v (bytes σ))) (st (regs τ) (storeAt w x v (bytes τ)))
    store-same {σ} {τ} w x v q = record
      { s-regs = s-regs q
      ; s-mem  = λ a → storeAt-same (bytes σ) (bytes τ) (s-mem q) w x v a
      ; s-ok₁  = s-ok₁ q
      ; s-ok₂  = s-ok₂ q }

    stmt-same : ∀ {σ τ s σ′ e} → Same σ τ → SelfS s → S.Exec1 σ s σ′ e → Σ St (λ τ′ → T.Exec1 τ s τ′ e × Same σ′ τ′)
    stmt-same q sr (S.xAssign {r = r} {e} {v} h) = _ , T.xAssign (trans (sym (ev-same q e)) h) , set-same r v q
    stmt-same q sr (S.xStore {a = a} {e} {x} {v} ha he) =
      _ , T.xStore (trans (sym (ev-same q a)) ha) (trans (sym (ev-same q e)) he) , store-same (bits (widthOf e)) x v q
    stmt-same q sr (S.xCall {t = t} {c} {args} {rs} {tv} {avs} ht ha d) =
      call-fin (trans (sym (ev-same q t)) ht) (trans (sym (evs-same q (map argVal args))) ha) sr (e-step q d)
    stmt-same q sr S.xComment   = _ , T.xComment , q
    stmt-same q sr S.xIntrinsic = _ , T.xIntrinsic , q

    exec-fin : ∀ {τ s ss τ₁ σ′ e e′} → T.Exec1 τ s τ₁ e → Σ St (λ τ′ → T.Exec τ₁ ss τ′ e′ × Same σ′ τ′)
             → Σ St (λ τ′ → T.Exec τ (s ∷ ss) τ′ (e ++ˡ e′) × Same σ′ τ′)
    exec-fin x₁ (τ′ , y , q′) = τ′ , T.xCons x₁ y , q′

    mutual
      exec-same : ∀ {σ τ ss σ′ e} → Same σ τ → (∀ s → In s ss → SelfS s) → S.Exec σ ss σ′ e → Σ St (λ τ′ → T.Exec τ ss τ′ e × Same σ′ τ′)
      exec-same q sr S.xNil = _ , T.xNil , q
      exec-same q sr (S.xCons x xs) = exec-two (stmt-same q (sr _ in-here) x) (λ s i → sr s (in-there i)) xs

      exec-two : ∀ {τ s ss σ₁ σ′ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Same σ₁ τ₁) → (∀ s → In s ss → SelfS s) → S.Exec σ₁ ss σ′ e′
               → Σ St (λ τ′ → T.Exec τ (s ∷ ss) τ′ (e ++ˡ e′) × Same σ′ τ′)
      exec-two (τ₁ , x₁ , q₁) sr′ xs′ = exec-fin x₁ (exec-same q₁ sr′ xs′)

    cut1-same : ∀ {σ τ s e} → Same σ τ → S.Cut1 σ s e → TS.Cut1 τ s e
    cut1-same q (S.xCallCut {t = t} {args = args} ht ha k) =
      TS.xCallCut (trans (sym (ev-same q t)) ht) (trans (sym (evs-same q (map argVal args))) ha) (e-cut q k)

    cut-fin : ∀ {τ s ss τ₁ e e′} → T.Exec1 τ s τ₁ e → T.ExecCut τ₁ ss e′ → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
    cut-fin x₁ y = T.cThere x₁ y

    mutual
      cut-same : ∀ {σ τ ss e} → Same σ τ → (∀ s → In s ss → SelfS s) → S.ExecCut σ ss e → T.ExecCut τ ss e
      cut-same q sr (S.cHere k) = T.cHere (cut1-same q k)
      cut-same q sr (S.cThere x xs) = cut-two (stmt-same q (sr _ in-here) x) (λ s i → sr s (in-there i)) xs

      cut-two : ∀ {τ s ss σ₁ e e′} → Σ St (λ τ₁ → T.Exec1 τ s τ₁ e × Same σ₁ τ₁) → (∀ s → In s ss → SelfS s) → S.ExecCut σ₁ ss e′
              → T.ExecCut τ (s ∷ ss) (e ++ˡ e′)
      cut-two (τ₁ , x₁ , q₁) sr′ xs′ = cut-fin x₁ (cut-same q₁ sr′ xs′)

    go-same : ∀ {σ τ t nx} → Same σ τ → SG.Go σ t nx → TG.Go τ t nx
    go-same q SG.gRet  = TG.gRet
    go-same q SG.gEnd  = TG.gEnd
    go-same q SG.gFall = TG.gFall
    go-same q SG.gGoto = TG.gGoto
    go-same q (SG.gIfT {c = c} h) = TG.gIfT (trans (sym (ev-same q c)) h)
    go-same q (SG.gIfF {c = c} h) = TG.gIfF (trans (sym (ev-same q c)) h)
    go-same q (SG.gSw {e = e} h i) = TG.gSw (trans (sym (ev-same q e)) h) i

    -- The runs of the blocks
    module BRuns (bs : List Block) (sr : AllSelf bs) where

      bi-by : ∀ {a b} → Σ Block (λ y → In y bs × (a HT., b) ≡ (bStart y HT., y)) → In b bs
      bi-by (y , t , e) = subst (λ z → In z bs) (sym (proj₂ (pair-inj e))) t

      blk-in : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → In b bs
      blk-in {a} {b} lk = bi-by (pairs-keyed bStart bs (a HT., b) (lookup-at a (keyed bStart (λ x → x) bs) b lk))

      stop-fin : ∀ {a b τ e} → lookupM a (byAddr bs) ≡ HM.Just b → Σ St (λ τ′ → T.Exec τ (bStmts b) τ′ e × ⊤)
               → Σ Final (λ f → T.Runs bs a τ e f × FinSame fCut f)
      stop-fin lk (τ′ , x , _) = fCut , T.rStop lk x , fsCut

      drop-same : ∀ {τ ss σ′ e} → Σ St (λ τ′ → T.Exec τ ss τ′ e × Same σ′ τ′) → Σ St (λ τ′ → T.Exec τ ss τ′ e × ⊤)
      drop-same (τ′ , x , _) = τ′ , x , tt

      th-to : ∀ {a τ e fin} → Σ Final (λ f → T.Runs bs a τ e f × FinSame fin f) → Σ Final (λ f → T.Then bs (goTo a) τ e f × FinSame fin f)
      th-to (f , r , w) = f , T.tTo r , w

      blk-fin : ∀ {a b τ τ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → T.Exec τ (bStmts b) τ′ e → TG.Go τ′ (bTerm b) nx
              → Σ Final (λ f → T.Then bs nx τ′ e′ f × FinSame fin f) → Σ Final (λ f → T.Runs bs a τ (e ++ˡ e′) f × FinSame fin f)
      blk-fin lk x g (f , th , w) = f , T.rBlock lk x g th , w

      mutual
        runs-same : ∀ {a σ τ e fin} → Same σ τ → SG.Runs bs a σ e fin → Σ Final (λ f → T.Runs bs a τ e f × FinSame fin f)
        runs-same q SG.rCut        = fCut , T.rCut , fsCut
        runs-same q (SG.rOut lk)   = _ , T.rOut lk , fsOut q
        runs-same q (SG.rStop {b = b} lk x) = stop-fin lk (drop-same (exec-same q (sr b (blk-in lk)) x))
        runs-same q (SG.rStopIn {b = b} lk x) = fCut , T.rStopIn lk (cut-same q (sr b (blk-in lk)) x) , fsCut
        runs-same q (SG.rBlock {b = b} lk x g th) = block-same lk g th (exec-same q (sr b (blk-in lk)) x)

        block-same : ∀ {a b τ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → SG.Go σ′ (bTerm b) nx → SG.Then bs nx σ′ e′ fin
                   → Σ St (λ τ′ → T.Exec τ (bStmts b) τ′ e × Same σ′ τ′) → Σ Final (λ f → T.Runs bs a τ (e ++ˡ e′) f × FinSame fin f)
        block-same lk g th (τ′ , x , q′) = blk-fin lk x (go-same q′ g) (then-same q′ th)

        then-same : ∀ {nx σ τ e fin} → Same σ τ → SG.Then bs nx σ e fin → Σ Final (λ f → T.Then bs nx τ e f × FinSame fin f)
        then-same q (SG.tTo r) = th-to (runs-same q r)
        then-same q SG.tRet    = _ , T.tRet , fsRet q
        then-same q SG.tEnd    = _ , T.tEnd , fsEnd q

  -- Where every result gives a register to itself, a run in Flow.Sem's
  -- meaning is one in Flow.Sem.Res's, from the same state.
  bridge : CallExt → ∀ (bs : List Block) → AllSelf bs → ∀ {a σ e fin} → Ok (regs σ) → SG.Runs bs a σ e fin
         → Σ Final (λ f → T.Runs bs a σ e f × FinSame fin f)
  bridge CE bs sr ok r =
    Steps.BRuns.runs-same CE bs sr (record { s-regs = λ _ → refl ; s-mem = λ _ → refl ; s-ok₁ = ok ; s-ok₂ = ok }) r
