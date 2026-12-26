-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, a function's run (plan 0.16, "How step 3 is
-- built"): from related states, a run of the checked blocks has a run of
-- their rewrites, the same events, ending alike (a return's values the
-- same). What the run must give is said of the run itself: each access,
-- at the state it is made in, as Acc says (the stack discipline).
module Anamorph.Flow.Frame.Slots.Run where

open import Haskell.Prelude using (Bool; True; False; _&&_; all; List; []; _∷_; iFoldableList; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _≤_; _<_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Data.List.Base as DL

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-in; lookup-keyed; lookup-keyed-just; fmapM)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs; byAddr)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Prop using (mapTerm)
open import Anamorph.Flow.Bound.Sound using (keys-trim)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name)
open import Anamorph.Flow.Frame.Slots
open import Anamorph.Flow.Frame.Slots.Ints
open import Anamorph.Flow.Frame.Slots.Stmt

module RunSim (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wld Wld′ : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥))
  (gpos     : ∀ g → In g gs → 0 < nB (rgW g))
  (uniq     : ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h)
  (sep      : ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g))
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g))
  (sigNV    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → ∀ g → In g gs → (regName p ≡ rgName g → ⊥)) where

  open StmtSim cfg F RF Wld Wld′ sc gs so s0 base base-at base-lim nsp gpos uniq sep ovR ovV fitsV sigNV public
  open Graph cfg F RF Wld
  module OG = Graph cfg F RF Wld′

  argL : Arg → Arg
  argL a = MkArg (argReg a) (L (argVal a))

  -- ---------------------------------------------------------------------------
  -- Statements in a row

  PremL : List Stmt → Set
  PremL []       = ⊤
  PremL (s ∷ ss) = Prem s × PremL ss

  AccX : ∀ {σ ss σ″ e} → I.Exec σ ss σ″ e → Set
  AccX RunCore.xNil = ⊤
  AccX (RunCore.xCons {σ = σ} {s = s} x xs) = AccS σ s × AccX xs

  AccC : ∀ {σ ss e} → I.ExecCut σ ss e → Set
  AccC (RunCore.cHere {σ = σ} {s = s} c)      = AccS σ s
  AccC (RunCore.cThere {σ = σ} {s = s} x xs) = AccS σ s × AccC xs

  consX : ∀ {τ s′ ss′ σ′ σ″ e₁ e₂} → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e₁ × SR σ′ τ′)
        → (∀ {τ′} → SR σ′ τ′ → Σ St (λ τ″ → O.Exec τ′ ss′ τ″ e₂ × SR σ″ τ″))
        → Σ St (λ τ″ → O.Exec τ (s′ ∷ ss′) τ″ (e₁ DL.++ e₂) × SR σ″ τ″)
  consX (τ′ , x , R′) k = proj₁ (k R′) , RunCore.xCons x (proj₁ (proj₂ (k R′))) , proj₂ (proj₂ (k R′))

  thereX : ∀ {τ s′ ss′ σ′ e₁ e₂} → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e₁ × SR σ′ τ′)
         → (∀ {τ′} → SR σ′ τ′ → O.ExecCut τ′ ss′ e₂) → O.ExecCut τ (s′ ∷ ss′) (e₁ DL.++ e₂)
  thereX (τ′ , x , R′) k = RunCore.cThere x (k R′)

  simX : ∀ {σ τ} {ss : List Stmt} {σ″ e} → SR σ τ → all (stmtOkS sc gs so) ss ≡ True → PremL ss → (x : I.Exec σ ss σ″ e) → AccX x
       → Σ St (λ τ″ → O.Exec τ (HP.map (slotStmt sc gs so) ss) τ″ e × SR σ″ τ″)
  simX {τ = τ} R ok pl RunCore.xNil tt = τ , RunCore.xNil , R
  simX R ok (p , pl) (RunCore.xCons {s = s} {ss = ss} x xs) (a , ax) =
    consX (sim1 R (&&-l (stmtOkS sc gs so s) _ ok) a p x) (λ R′ → simX R′ (&&-r (stmtOkS sc gs so s) (all (stmtOkS sc gs so) ss) ok) pl xs ax)

  cutX : ∀ {σ τ} {ss : List Stmt} {e} → SR σ τ → all (stmtOkS sc gs so) ss ≡ True → PremL ss → (c : I.ExecCut σ ss e) → AccC c
       → O.ExecCut τ (HP.map (slotStmt sc gs so) ss) e
  cutX R ok (p , pl) (RunCore.cHere {s = s} c) a = RunCore.cHere (cut1 R (&&-l (stmtOkS sc gs so s) _ ok) a p c)
  cutX R ok (p , pl) (RunCore.cThere {s = s} {ss = ss} x xs) (a , ax) =
    thereX (sim1 R (&&-l (stmtOkS sc gs so s) _ ok) a p x) (λ R′ → cutX R′ (&&-r (stmtOkS sc gs so s) (all (stmtOkS sc gs so) ss) ok) pl xs ax)

  -- ---------------------------------------------------------------------------
  -- A block's end

  AccT : St → Term → Set
  AccT σ t = AccL σ (termExprs t)

  -- A return's values, with the slots this function leaves results in.
  lvs : List Arg
  lvs = leafArgs sc (fiLeaves so)

  leafN : Next → Next
  leafN (goTo a)   = goTo a
  leafN (goRet xs) = goRet (xs HP.++ lvs)
  leafN goEnd      = goEnd

  go-leaf : ∀ {σ t nx} → Go σ t nx → Go σ (leafT sc (fiLeaves so) t) (leafN nx)
  go-leaf gRet      = gRet
  go-leaf gEnd      = gEnd
  go-leaf gFall     = gFall
  go-leaf gGoto     = gGoto
  go-leaf (gIfT h)  = gIfT h
  go-leaf (gIfF h)  = gIfF h
  go-leaf (gSw h k) = gSw h k

  nxL : Next → Next
  nxL (goTo a)   = goTo a
  nxL (goRet xs) = goRet (HP.map argL xs)
  nxL goEnd      = goEnd

  goS : ∀ {σ τ nx} t → SR σ τ → all (exprOkS sc gs) (termExprs t) ≡ True → AccT σ t → Go σ t nx → OG.Go τ (mapTerm L t) (nxL nx)
  goS (TRet xs)      R ok a gRet          = gRet
  goS TEnd           R ok a gEnd          = gEnd
  goS (TFall n)      R ok a gFall         = gFall
  goS (TGoto g)      R ok a gGoto         = gGoto
  goS (TIf c g n)    R ok (ac , _) (gIfT h)   = gIfT (trans (At.sim-e R c (&&-l (exprOkS sc gs c) _ ok) ac) h)
  goS (TIf c g n)    R ok (ac , _) (gIfF h)   = gIfF (trans (At.sim-e R c (&&-l (exprOkS sc gs c) _ ok) ac) h)
  goS (TSwitch e cs) R ok (ae , _) (gSw h k) = gSw (trans (At.sim-e R e (&&-l (exprOkS sc gs e) _ ok) ae) h) k

  -- A return's values, the same.
  RetV : Next → St → St → Set
  RetV (goRet xs) σ τ = ∀ x → In x xs → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  RetV (goTo _)   σ τ = ⊤
  RetV goEnd      σ τ = ⊤

  ret-v : ∀ {σ τ} → SR σ τ → ∀ xs → all (exprOkS sc gs) (HP.map argVal xs) ≡ True → AccL σ (HP.map argVal xs)
        → ∀ x → In x xs → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  ret-v R (y ∷ ys) ok (a , as) .y in-here      = At.sim-e R (argVal y) (&&-l (exprOkS sc gs (argVal y)) _ ok) a
  ret-v R (y ∷ ys) ok (a , as) x  (in-there i) = ret-v R ys (&&-r (exprOkS sc gs (argVal y)) _ ok) as x i

  go-ret : ∀ {σ τ nx} t → SR σ τ → all (exprOkS sc gs) (termExprs t) ≡ True → AccT σ t → Go σ t nx → RetV nx σ τ
  go-ret (TRet xs)      R ok a gRet      = ret-v R xs ok a
  go-ret TEnd           R ok a gEnd      = tt
  go-ret (TFall n)      R ok a gFall     = tt
  go-ret (TGoto g)      R ok a gGoto     = tt
  go-ret (TIf c g n)    R ok a (gIfT h)  = tt
  go-ret (TIf c g n)    R ok a (gIfF h)  = tt
  go-ret (TSwitch e cs) R ok a (gSw h k) = tt

  -- How a run ends, alike.
  data FinR : Final → Final → Set where
    f-cut : FinR fCut fCut
    f-out : ∀ {a σ τ} → SR σ τ → FinR (fOut a σ) (fOut a τ)
    f-end : ∀ {σ τ} → SR σ τ → FinR (fEnd σ) (fEnd τ)
    f-ret : ∀ {xs σ τ} → SR σ τ → (∀ x → In x (xs HP.++ lvs) → ev τ (L (argVal x)) ≡ ev σ (argVal x))
          → FinR (fRet xs σ) (fRet (HP.map argL (xs HP.++ lvs)) τ)

  -- ---------------------------------------------------------------------------
  -- A function's blocks

  module Blocks (bs : List Block) (oks : all (blockOkS sc gs so) bs ≡ True) (prems : ∀ b → In b bs → PremL (bStmts b)) where

    us : List Block
    us = HP.map (slotBlock sc gs so) bs

    found : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr us) ≡ HM.Just (slotBlock sc gs so b)
    found a b h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim (slotBlock sc gs so) (λ _ → refl) bs))
                        (lookup-keyed-just bStart (slotBlock sc gs so) a bs b h)

    missing : ∀ a → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr us) ≡ HM.Nothing
    missing a h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim (slotBlock sc gs so) (λ _ → refl) bs))
                        (trans (lookup-keyed bStart (slotBlock sc gs so) a bs) (cong (fmapM (slotBlock sc gs so)) h))

    blk-ok : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → blockOkS sc gs so b ≡ True
    blk-ok a b h = all-in (blockOkS sc gs so) bs oks (lookup-in bStart a bs b h)

    sts-ok : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → all (stmtOkS sc gs so) (bStmts b) ≡ True
    sts-ok a b h = &&-l (all (stmtOkS sc gs so) (bStmts b)) _ (blk-ok a b h)

    term-ok : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → all (exprOkS sc gs) (termExprs (leafT sc (fiLeaves so) (bTerm b))) ≡ True
    term-ok a b h = &&-r (all (stmtOkS sc gs so) (bStmts b)) _ (blk-ok a b h)

    blk-pr : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → PremL (bStmts b)
    blk-pr a b h = prems b (lookup-in bStart a bs b h)

    -- What a run must give, said of it.
    mutual
      AccR : ∀ {a σ e fin} → Runs bs a σ e fin → Set
      AccR rCut                = ⊤
      AccR (rStop h x)         = AccX x
      AccR (rStopIn h c)       = AccC c
      AccR (rOut h)            = ⊤
      AccR (rBlock {_} {b} {_} {σ′} h x g th) = AccX x × (AccT σ′ (leafT sc (fiLeaves so) (bTerm b)) × AccTh th)

      AccTh : ∀ {nx σ e fin} → Then bs nx σ e fin → Set
      AccTh (tTo r) = AccR r
      AccTh tRet    = ⊤
      AccTh tEnd    = ⊤

    OutR : Integer → St → List Event → Final → Set
    OutR a τ e fin = Σ Final (λ fin′ → OG.Runs us a τ e fin′ × FinR fin fin′)

    OutT : Next → St → List Event → Final → Set
    OutT nx τ e fin = Σ Final (λ fin′ → OG.Then us (nxL (leafN nx)) τ e fin′ × FinR fin fin′)

    to-t : ∀ {a τ e fin} → OutR a τ e fin → OutT (goTo a) τ e fin
    to-t (fin′ , r , f) = fin′ , tTo r , f

    blk2 : ∀ {a b τ τ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b
         → O.Exec τ (HP.map (slotStmt sc gs so) (bStmts b)) τ′ e → OG.Go τ′ (mapTerm L (leafT sc (fiLeaves so) (bTerm b))) (nxL (leafN nx))
         → OutT nx τ′ e′ fin
         → OutR a τ (e DL.++ e′) fin
    blk2 {a} {b} h x g (fin′ , th , f) = fin′ , rBlock (found a b h) x g th , f

    mutual
      sim : ∀ {a σ τ e fin} → SR σ τ → (r : Runs bs a σ e fin) → AccR r → OutR a τ e fin
      sim R rCut tt = fCut , rCut , f-cut
      sim {a} {τ = τ} R (rOut h) tt = fOut a τ , rOut (missing a h) , f-out R
      sim {a} R (rStop {_} {b} h x) ax = fCut , rStop (found a b h) (proj₁ (proj₂ (simX R (sts-ok a b h) (blk-pr a b h) x ax))) , f-cut
      sim {a} R (rStopIn {_} {b} h c) ac = fCut , rStopIn (found a b h) (cutX R (sts-ok a b h) (blk-pr a b h) c ac) , f-cut
      sim {a} R (rBlock {_} {b} h x g th) (ax , at , ath) = blk a b h g th at ath (simX R (sts-ok a b h) (blk-pr a b h) x ax)

      blk : ∀ {τ σ′ e e′ nx fin} a b → (h : lookupM a (byAddr bs) ≡ HM.Just b) → Go σ′ (bTerm b) nx → (th : Then bs nx σ′ e′ fin)
          → AccT σ′ (leafT sc (fiLeaves so) (bTerm b)) → AccTh th
          → Σ St (λ τ′ → O.Exec τ (HP.map (slotStmt sc gs so) (bStmts b)) τ′ e × SR σ′ τ′) → OutR a τ (e DL.++ e′) fin
      blk a b h g th at ath (τ′ , x′ , R′) =
        blk2 h x′ (goS (leafT sc (fiLeaves so) (bTerm b)) R′ (term-ok a b h) at (go-leaf g))
                  (simTh R′ (go-ret (leafT sc (fiLeaves so) (bTerm b)) R′ (term-ok a b h) at (go-leaf g)) th ath)

      simTh : ∀ {nx σ τ e fin} → SR σ τ → RetV (leafN nx) σ τ → (th : Then bs nx σ e fin) → AccTh th → OutT nx τ e fin
      simTh R rv (tTo r) a = to-t (sim R r a)
      simTh {τ = τ} R rv (tRet {xs}) tt = fRet (HP.map argL (xs HP.++ lvs)) τ , tRet , f-ret R rv
      simTh {τ = τ} R rv tEnd tt = fEnd τ , tEnd , f-end R
