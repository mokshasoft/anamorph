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
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Run (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; all; elem; if_then_else_; List; []; _∷_; iFoldableList; Integer; String; _==_)
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _≤_; _<_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Data.List.Base as DL

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM; fromListM)
open import Anamorph.Prim.Names.Laws using (_∉N_; eqS)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; in-rev; lookup-in; lookup-keyed; lookup-keyed-just; fmapM)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs; byAddr)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Prop using (mapTerm)
open import Anamorph.Flow.Bound.Sound using (keys-trim)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn
open import Anamorph.Flow.Frame.Slots.Stmt cp dn
open import Anamorph.Flow.Frame.Slots.Store cp dn using (tf)
open import Anamorph.Flow.Prop.GraphSim using (go-succ)

-- What a key finds is under that key (a block found at a starts at a).
lk-kv-if : ∀ {A : Set} (a j : Integer) (v x : A) (ps : List (Integer HT.× A)) (b : Bool) → (a == j) ≡ b
         → (lookupM a ps ≡ HM.Just x → In (a HT., x) ps)
         → (if b then HM.Just v else lookupM a ps) ≡ HM.Just x → In (a HT., x) ((j HT., v) ∷ ps)
lk-kv-if a j v x ps True  e ih refl = subst (λ z → In (a HT., v) ((z HT., v) ∷ ps)) (equality a j e) in-here
lk-kv-if a j v x ps False e ih h    = in-there (ih h)

lk-kv : ∀ {A : Set} (a : Integer) (ps : List (Integer HT.× A)) (x : A) → lookupM a ps ≡ HM.Just x → In (a HT., x) ps
lk-kv a []               x ()
lk-kv a ((j HT., v) ∷ ps) x h = lk-kv-if a j v x ps (a == j) refl (lk-kv a ps x) h

in-keyed : ∀ (a : Integer) (x : Block) (bs : List Block) → In (a HT., x) (HP.map (λ b → (bStart b HT., b)) bs) → bStart x ≡ a
in-keyed a x (b ∷ bs) in-here      = refl
in-keyed a x (b ∷ bs) (in-there i) = in-keyed a x bs i

key-or : ∀ (a : Integer) (x : Block) (bs : List Block) → In (a HT., x) [] ⊎ In (a HT., x) (HP.map (λ b → (bStart b HT., b)) bs) → bStart x ≡ a
key-or a x bs (inj₁ ())
key-or a x bs (inj₂ i) = in-keyed a x bs i

key-of : ∀ (a : Integer) (bs : List Block) (x : Block) → lookupM a (byAddr bs) ≡ HM.Just x → bStart x ≡ a
key-of a bs x h = key-or a x bs (in-rev (a HT., x) [] (HP.map (λ b → (bStart b HT., b)) bs) (lk-kv a (byAddr bs) x h))

-- A list's names all in another's: a name not in it is in neither.
sub-by : ∀ (n y : String) (ys es : List String) (b : Bool) → (n == y) ≡ b → elem y es ≡ True → elem n ys ≡ False → elem n es ≡ False
       → ((n == y) || elem n ys) ≡ False
sub-by n y ys es True  q py r e = ⊥-elim (tf (trans (sym py) (trans (cong (λ z → elem z es) (sym (eqS n y q))) e)))
sub-by n y ys es False q py r e = trans (cong (_|| elem n ys) q) r

sub-F : ∀ (n : String) (ds es : List String) → subsetS ds es ≡ True → elem n es ≡ False → elem n ds ≡ False
sub-F n []       es h e = refl
sub-F n (y ∷ ys) es h e = sub-by n y ys es (n == y) refl (&&-l _ _ h) (sub-F n ys es (&&-r _ _ h) e) e

-- What a run must give (of the data only: the link states it before it
-- has the frame's proofs).
module RunAcc (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ) (Dd : ℕ → Bool)
  (AccW : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set) where

  open StmtAcc cfg F RF Wld sc gs so s0 base Dd AccW AccK
  open Graph cfg F RF Wld

  AccX : ∀ {σ ss σ″ e} → IA.Exec σ ss σ″ e → Set
  AccX RunCore.xNil = ⊤
  AccX (RunCore.xCons {σ = σ} {s = s} x xs) = AccS σ s × (AccE x × AccX xs)

  AccC : ∀ {σ ss e} → IA.ExecCut σ ss e → Set
  AccC (RunCore.cHere {σ = σ} {s = s} c)      = AccS σ s × AccE1 c
  AccC (RunCore.cThere {σ = σ} {s = s} x xs) = AccS σ s × (AccE x × AccC xs)

  AccT : St → Term → Set
  AccT σ t = AccL σ (termExprs t)

  -- What a run of a function's blocks must give, said of it (of the
  -- blocks only: the link states it before it has the calls' premises).
  module BlocksA (bs : List Block) where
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

module RunSim (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld Wld′ : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  (Dd : ℕ → Bool)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥))
  (gpos     : ∀ g → In g gs → 0 < nB (rgW g))
  (uniq     : ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h)
  (sep      : ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g))
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g))
  (sigNV    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → ∀ g → In g gs → (regName p ≡ rgName g → ⊥))
  (sigNS    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
  -- what the run gives of each call's result (the link's: the callee's
  -- run under the stack discipline, an external call's footprint)
  (AccW : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set) where

  open StmtSim cfg F RF Wld Wld′ sc gs so s0 base base-at base-lim Dd nsp gpos uniq sep ovR ovV fitsV sigNV sigNS AccW AccK public
  open RunAcc cfg F RF Wld sc gs so s0 base Dd AccW AccK public
  open Graph cfg F RF Wld
  module OG = Graph cfg F RF Wld′

  argL : Arg → Arg
  argL a = MkArg (argReg a) (L (argVal a))

  -- ---------------------------------------------------------------------------
  -- Statements in a row

  PremL : List Stmt → Set
  PremL []       = ⊤
  PremL (s ∷ ss) = Prem s × PremL ss

  consX : ∀ {τ s′ ss′ σ′ σ″ e₁ e₂ d₁ d₂} → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e₁ × SR d₁ σ′ τ′)
        → (∀ {τ′} → SR d₁ σ′ τ′ → Σ St (λ τ″ → O.Exec τ′ ss′ τ″ e₂ × SR d₂ σ″ τ″))
        → Σ St (λ τ″ → O.Exec τ (s′ ∷ ss′) τ″ (e₁ DL.++ e₂) × SR d₂ σ″ τ″)
  consX (τ′ , x , R′) k = proj₁ (k R′) , RunCore.xCons x (proj₁ (proj₂ (k R′))) , proj₂ (proj₂ (k R′))

  thereX : ∀ {τ s′ ss′ σ′ e₁ e₂ d₁} → Σ St (λ τ′ → O.Exec1 τ s′ τ′ e₁ × SR d₁ σ′ τ′)
         → (∀ {τ′} → SR d₁ σ′ τ′ → O.ExecCut τ′ ss′ e₂) → O.ExecCut τ (s′ ∷ ss′) (e₁ DL.++ e₂)
  thereX (τ′ , x , R′) k = RunCore.cThere x (k R′)

  -- The regions dead after a block's statements (liveRun's).
  endD : List String → List Stmt → List String
  endD ds []       = ds
  endD ds (s ∷ ss) = endD (slotDead sc gs so ds s) ss

  live-end : ∀ ds ss t → liveRun sc gs so ds ss t ≡ True → liveRun sc gs so (endD ds ss) [] t ≡ True
  live-end ds []       t h = h
  live-end ds (s ∷ ss) t h = live-end (slotDead sc gs so ds s) ss t (&&-r _ _ h)

  simX : ∀ {ds σ τ} {ss : List Stmt} {σ″ e} t → SR ds σ τ → all (stmtOkS sc gs so) ss ≡ True → liveRun sc gs so ds ss t ≡ True → PremL ss
       → (x : I.Exec σ ss σ″ e) → AccX x
       → Σ St (λ τ″ → O.Exec τ (HP.map (slotStmt sc gs so) ss) τ″ e × SR (endD ds ss) σ″ τ″)
  simX {τ = τ} t R ok lv pl RunCore.xNil tt = τ , RunCore.xNil , R
  simX t R ok lv (p , pl) (RunCore.xCons {s = s} {ss = ss} x xs) (a , aw , ax) =
    consX (sim1 R (&&-l (stmtOkS sc gs so s) _ ok) (&&-l _ _ lv) a p x aw)
          (λ R′ → simX t R′ (&&-r (stmtOkS sc gs so s) (all (stmtOkS sc gs so) ss) ok) (&&-r _ _ lv) pl xs ax)

  cutX : ∀ {ds σ τ} {ss : List Stmt} {e} t → SR ds σ τ → all (stmtOkS sc gs so) ss ≡ True → liveRun sc gs so ds ss t ≡ True → PremL ss
       → (c : I.ExecCut σ ss e) → AccC c → O.ExecCut τ (HP.map (slotStmt sc gs so) ss) e
  cutX t R ok lv (p , pl) (RunCore.cHere {s = s} c) (a , ak) = RunCore.cHere (cut1 R (&&-l (stmtOkS sc gs so s) _ ok) (&&-l _ _ lv) a p c ak)
  cutX t R ok lv (p , pl) (RunCore.cThere {s = s} {ss = ss} x xs) (a , aw , ax) =
    thereX (sim1 R (&&-l (stmtOkS sc gs so s) _ ok) (&&-l _ _ lv) a p x aw)
           (λ R′ → cutX t R′ (&&-r (stmtOkS sc gs so s) (all (stmtOkS sc gs so) ss) ok) (&&-r _ _ lv) pl xs ax)

  -- ---------------------------------------------------------------------------
  -- A block's end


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

  goS : ∀ {ds σ τ nx} t → SR ds σ τ → all (exprOkS sc gs) (termExprs t) ≡ True → all (readsLive sc gs ds) (termExprs t) ≡ True → AccT σ t → Go σ t nx
      → OG.Go τ (mapTerm L t) (nxL nx)
  goS (TRet xs)      R ok l a gRet          = gRet
  goS TEnd           R ok l a gEnd          = gEnd
  goS (TFall n)      R ok l a gFall         = gFall
  goS (TGoto g)      R ok l a gGoto         = gGoto
  goS (TIf c g n)    R ok l (ac , _) (gIfT h)   = gIfT (trans (At.sim-e R c (&&-l (exprOkS sc gs c) _ ok) (&&-l _ _ l) ac) h)
  goS (TIf c g n)    R ok l (ac , _) (gIfF h)   = gIfF (trans (At.sim-e R c (&&-l (exprOkS sc gs c) _ ok) (&&-l _ _ l) ac) h)
  goS (TSwitch e cs) R ok l (ae , _) (gSw h k) = gSw (trans (At.sim-e R e (&&-l (exprOkS sc gs e) _ ok) (&&-l _ _ l) ae) h) k

  -- A return's values, the same.
  RetV : Next → St → St → Set
  RetV (goRet xs) σ τ = ∀ x → In x xs → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  RetV (goTo _)   σ τ = ⊤
  RetV goEnd      σ τ = ⊤

  ret-v : ∀ {ds σ τ} → SR ds σ τ → ∀ xs → all (exprOkS sc gs) (HP.map argVal xs) ≡ True → all (readsLive sc gs ds) (HP.map argVal xs) ≡ True
        → AccL σ (HP.map argVal xs) → ∀ x → In x xs → ev τ (L (argVal x)) ≡ ev σ (argVal x)
  ret-v R (y ∷ ys) ok l (a , as) .y in-here      = At.sim-e R (argVal y) (&&-l (exprOkS sc gs (argVal y)) _ ok) (&&-l _ _ l) a
  ret-v R (y ∷ ys) ok l (a , as) x  (in-there i) = ret-v R ys (&&-r (exprOkS sc gs (argVal y)) _ ok) (&&-r _ _ l) as x i

  go-ret : ∀ {ds σ τ nx} t → SR ds σ τ → all (exprOkS sc gs) (termExprs t) ≡ True → all (readsLive sc gs ds) (termExprs t) ≡ True → AccT σ t → Go σ t nx
         → RetV nx σ τ
  go-ret (TRet xs)      R ok l a gRet      = ret-v R xs ok l a
  go-ret TEnd           R ok l a gEnd      = tt
  go-ret (TFall n)      R ok l a gFall     = tt
  go-ret (TGoto g)      R ok l a gGoto     = tt
  go-ret (TIf c g n)    R ok l a (gIfT h)  = tt
  go-ret (TIf c g n)    R ok l a (gIfF h)  = tt
  go-ret (TSwitch e cs) R ok l a (gSw h k) = tt

  -- A jump's target: the regions dead at its start include the end's.
  NxW : List String → Next → Set
  NxW D (goTo a)   = subsetS D (deadAt so a) ≡ True
  NxW D (goRet xs) = ⊤
  NxW D goEnd      = ⊤

  nx-w : ∀ {σ} D t nx → Go σ t nx → all (λ a → subsetS D (deadAt so a)) (succsOf t) ≡ True → NxW D nx
  nx-w D t (goTo a)   g h = all-in (λ a → subsetS D (deadAt so a)) (succsOf t) h (go-succ t g)
  nx-w D t (goRet xs) g h = tt
  nx-w D t goEnd      g h = tt

  -- How a run ends, alike.
  data FinR : Final → Final → Set where
    f-cut : FinR fCut fCut
    f-out : ∀ {a ds σ τ} → SR ds σ τ → FinR (fOut a σ) (fOut a τ)
    f-end : ∀ {ds σ τ} → SR ds σ τ → FinR (fEnd σ) (fEnd τ)
    f-ret : ∀ {xs ds σ τ} → SR ds σ τ → (∀ x → In x (xs HP.++ lvs) → ev τ (L (argVal x)) ≡ ev σ (argVal x))
          → FinR (fRet xs σ) (fRet (HP.map argL (xs HP.++ lvs)) τ)

  -- ---------------------------------------------------------------------------
  -- A function's blocks

  module Blocks (bs : List Block) (oks : all (blockOkS sc gs so) bs ≡ True) (lives : all (blockLive sc gs so) bs ≡ True)
                (prems : ∀ b → In b bs → PremL (bStmts b)) where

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

    -- its run from the regions dead at its start
    blk-live : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → liveRun sc gs so (deadAt so a) (bStmts b) (bTerm b) ≡ True
    blk-live a b h = subst (λ z → liveRun sc gs so (deadAt so z) (bStmts b) (bTerm b) ≡ True) (key-of a bs b h)
                           (all-in (blockLive sc gs so) bs lives (lookup-in bStart a bs b h))

    blk-end : ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → liveRun sc gs so (endD (deadAt so a) (bStmts b)) [] (bTerm b) ≡ True
    blk-end a b h = live-end (deadAt so a) (bStmts b) (bTerm b) (blk-live a b h)

    open BlocksA bs public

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
      sim : ∀ {a σ τ e fin} → SR (deadAt so a) σ τ → (r : Runs bs a σ e fin) → AccR r → OutR a τ e fin
      sim R rCut tt = fCut , rCut , f-cut
      sim {a} {τ = τ} R (rOut h) tt = fOut a τ , rOut (missing a h) , f-out R
      sim {a} R (rStop {_} {b} h x) ax =
        fCut , rStop (found a b h) (proj₁ (proj₂ (simX (bTerm b) R (sts-ok a b h) (blk-live a b h) (blk-pr a b h) x ax))) , f-cut
      sim {a} R (rStopIn {_} {b} h c) ac = fCut , rStopIn (found a b h) (cutX (bTerm b) R (sts-ok a b h) (blk-live a b h) (blk-pr a b h) c ac) , f-cut
      sim {a} R (rBlock {_} {b} h x g th) (ax , at , ath) = blk a b h g th at ath (simX (bTerm b) R (sts-ok a b h) (blk-live a b h) (blk-pr a b h) x ax)

      blk : ∀ {τ σ′ e e′ nx fin} a b → (h : lookupM a (byAddr bs) ≡ HM.Just b) → Go σ′ (bTerm b) nx → (th : Then bs nx σ′ e′ fin)
          → AccT σ′ (leafT sc (fiLeaves so) (bTerm b)) → AccTh th
          → Σ St (λ τ′ → O.Exec τ (HP.map (slotStmt sc gs so) (bStmts b)) τ′ e × SR (endD (deadAt so a) (bStmts b)) σ′ τ′) → OutR a τ (e DL.++ e′) fin
      blk {nx = nx} a b h g th at ath (τ′ , x′ , R′) =
        blk2 h x′ (goS (leafT sc (fiLeaves so) (bTerm b)) R′ (term-ok a b h) (&&-l _ _ (blk-end a b h)) at (go-leaf g))
                  (simTh R′ (nx-w (endD (deadAt so a) (bStmts b)) (bTerm b) nx g (&&-r _ _ (blk-end a b h)))
                         (go-ret (leafT sc (fiLeaves so) (bTerm b)) R′ (term-ok a b h) (&&-l _ _ (blk-end a b h)) at (go-leaf g)) th ath)

      simTh : ∀ {D nx σ τ e fin} → SR D σ τ → NxW D nx → RetV (leafN nx) σ τ → (th : Then bs nx σ e fin) → AccTh th → OutT nx τ e fin
      simTh {D} R w rv (tTo {a} r) ac = to-t (sim (sr-weak R (λ n e → sub-F n D (deadAt so a) w e)) r ac)
      simTh {τ = τ} R w rv (tRet {xs}) tt = fRet (HP.map argL (xs HP.++ lvs)) τ , tRet , f-ret R rv
      simTh {τ = τ} R w rv tEnd tt = fEnd τ , tEnd , f-end R
