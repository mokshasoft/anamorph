-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- Separation, the graph: a run of the blocks on the
-- machine, whose views overlap, from any block whose holders hold, is a
-- run of the separated blocks on the variables, each name its own: the
-- same calls in the same order, and the same end (the same values
-- returned, memory alike). The holders each block starts from need not be
-- the fixpoint Sep.insOf looks for: every block's end syncs to what its
-- successors start from.
module Anamorph.Flow.Sep.Graph where

open import Haskell.Prelude using (Bool; True; False; String; Integer; map; fst; snd)
import           Haskell.Prelude as HP
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (fromMaybe)
open import Haskell.Prim using (if_then_else_)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Read using (module Reads)
open import Anamorph.Flow.Sep.Step using (module Merges; in-mapH; in-mapH-inv)
open import Anamorph.Flow.Sep.Stmt using (module SepStmts; module StmtOKs)
open import Anamorph.Flow.Sep.End using (module Ends)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Target using (byAddr; LiveCfg)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Prop using (regsOf; mapTerm; nubI; mapStmtE)
open import Anamorph.Prim.Names.Laws using (if-T; if-F)
open import Anamorph.Flow.Prop.Subst using (_∈R_)
open import Anamorph.Flow.Prop.Seeds using (lookup-key; nubI-cover; pairs-keyed; lookup-at; pair-inj)
open import Anamorph.Flow.Prop.GraphSim using (go-succ; pred-nub)
open import Anamorph.Prim.Names using (lookupM; emptyNM; fromListM; lookupNM; unionNM)
open import Anamorph.Prim.Names.NameMaps using (lookup-union)
open import Anamorph.Prim using (eqI)
open import Anamorph.Fuel using (Done; More)
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Prim.Names.Maps using (lookup-keyed; lookup-keyed-just; fmapM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there; keyed)

-- ---------------------------------------------------------------------------
-- With no views, separating changes nothing

++-nil : ∀ {A : Set} (xs : List A) → xs HP.++ [] ≡ xs
++-nil []       = refl
++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

arg-eta : ∀ (x : Arg) → MkArg (argReg x) (argVal x) ≡ x
arg-eta (MkArg r v) = refl

block-eta : ∀ (b : Block) → MkBlock (bStart b) (bStmts b) (bTerm b) ≡ b
block-eta (MkBlock a ss t) = refl

module _ (mi : MachineI) where

  any-nil : ∀ h (xs : List Reg) → HP.any (λ q → stale [] h (regName q)) xs ≡ False
  any-nil h []       = refl
  any-nil h (x ∷ xs) = any-nil h xs

  readsIn-nil : ∀ h e → readsIn mi [] h e ≡ e
  readsIn-nil h e = if-F (any-nil h (regsOf e))

  args-nil : ∀ h (xs : List Arg) → map (λ a → MkArg (argReg a) (readsIn mi [] h (argVal a))) xs ≡ xs
  args-nil h []       = refl
  args-nil h (x ∷ xs) = cong₂ _∷_ (trans (cong (MkArg (argReg x)) (readsIn-nil h (argVal x))) (arg-eta x)) (args-nil h xs)

  stmtE-nil : ∀ h s → mapStmtE (readsIn mi [] h) s ≡ s
  stmtE-nil h (Assign r e)      = cong (Assign r) (readsIn-nil h e)
  stmtE-nil h (Store a e)       = cong₂ Store (readsIn-nil h a) (readsIn-nil h e)
  stmtE-nil h (Call t c xs rs)  = cong₂ (λ t′ xs′ → Call t′ c xs′ rs) (readsIn-nil h t) (args-nil h xs)
  stmtE-nil h (IfGoto c g)      = cong (λ c′ → IfGoto c′ g) (readsIn-nil h c)
  stmtE-nil h (Switch e ts)     = cong (λ e′ → Switch e′ ts) (readsIn-nil h e)
  stmtE-nil h Ret               = refl
  stmtE-nil h (Goto g)          = refl
  stmtE-nil h (Intrinsic x)     = refl
  stmtE-nil h (Comment x)       = refl
  stmtE-nil h (Todo x r)        = refl

  term-nil : ∀ h t → mapTerm (readsIn mi [] h) t ≡ t
  term-nil h (TRet xs)      = cong TRet (args-nil h xs)
  term-nil h (TIf c g n)    = cong (λ c′ → TIf c′ g n) (readsIn-nil h c)
  term-nil h (TSwitch e ts) = cong (λ e′ → TSwitch e′ ts) (readsIn-nil h e)
  term-nil h (TFall n)      = refl
  term-nil h (TGoto g)      = refl
  term-nil h TEnd           = refl

  cm-nil : ∀ h (xs : List String) → HP.concatMap (λ r → needMerge h (lookupWhole [] r)) xs ≡ []
  cm-nil h []       = refl
  cm-nil h (x ∷ xs) = cm-nil h xs

  syncFor-nil : ∀ h es → fst (syncFor mi [] h es) ≡ []
  syncFor-nil h es = cong (λ (z : List View) → fst (HP.foldl (merge mi) ([] HT., h) z)) (cm-nil h (nubS [] (HP.concatMap (λ e → map regName (regsOf e)) es)))

  sw-nil : ∀ sigs h s (b : Bool) → fst (if b then syncAll mi [] h else syncFor mi [] h (stmtExprs s HP.++ moreReads sigs s)) ≡ []
  sw-nil sigs h s True  = refl
  sw-nil sigs h s False = syncFor-nil h (stmtExprs s HP.++ moreReads sigs s)

  syncs-by : ∀ sigs h s (b : Bool)
           → fst (if b then syncAll mi [] h else syncsWith mi sigs [] h s (syncFor mi [] h (stmtExprs s HP.++ moreReads sigs s))) ≡ []
  syncs-by sigs h s True  = refl
  syncs-by sigs h s False =
    sw-nil sigs h s (staleRead [] (snd (syncFor mi [] h (stmtExprs s HP.++ moreReads sigs s))) (moreReads sigs s))

  stmtS-nil : ∀ (sc : SepCfg) → scMachine sc ≡ mi → ∀ h s → fst (stmtS sc [] h s) ≡ s ∷ []
  stmtS-nil sc refl h s =
    cong₂ (λ x y → x HP.++ (y ∷ [])) (syncs-by (scSigs sc) h s (isOwn s)) (stmtE-nil (snd (syncsOf mi (scSigs sc) [] h s)) s)

mutual
  bodyS-nil : ∀ (sc : SepCfg) h ss → fst (bodyS sc [] h ss) ≡ ss
  bodyS-nil sc h []       = refl
  bodyS-nil sc h (s ∷ ss) = cong₂ HP._++_ (stmtS-nil (scMachine sc) sc refl h s) (bodyS-nil sc (snd (stmtS sc [] h s)) ss)

body-nil : ∀ (sc : SepCfg) h ss t → fst (body sc [] h ss t) ≡ ss
body-nil sc h ss t =
  trans (cong₂ HP._++_ (bodyS-nil sc h ss) (syncFor-nil (scMachine sc) (snd (bodyS sc [] h ss)) (termExprs t))) (++-nil ss)

rb-nil : ∀ (sc : SepCfg) ins b → rewriteB sc [] ins b ≡ b
rb-nil sc ins b =
  trans (cong₂ (MkBlock (bStart b))
           (trans (++-nil _) (body-nil sc (fromMaybe (start sc [] (bStart b) emptyNM) (insAt ins (bStart b))) (bStmts b) (bTerm b)))
           (term-nil (scMachine sc) (snd (body sc [] (fromMaybe (start sc [] (bStart b) emptyNM) (insAt ins (bStart b))) (bStmts b) (bTerm b))) (bTerm b)))
        (block-eta b)

map-rb-nil : ∀ (sc : SepCfg) ins bs → map (rewriteB sc [] ins) bs ≡ bs
map-rb-nil sc ins []       = refl
map-rb-nil sc ins (b ∷ bs) = cong₂ _∷_ (rb-nil sc ins b) (map-rb-nil sc ins bs)

null-nil : ∀ {A : Set} (xs : List A) → HP.null xs ≡ True → xs ≡ []
null-nil [] e = refl

-- What a block asks, of the register model alone: its statements and its
-- end's expressions.
module RetOKs (sc : SepCfg) {cp : ℕ} (F : Floats cp) {cfgO cfgF : LiveCfg} {RFo : RegFile cfgO} {RFf : RegFile cfgF} (M : SepModel sc F cfgO cfgF RFo RFf) where
  open Rels sc F M using (VS)
  open Reads sc F M using (WOK)
  open StmtOKs sc F M using (EOK; StmtOK)

  TermE : Term → Set
  TermE t = ∀ e → In e (termExprs t) → EOK e

  -- A return's registers: each given a value of its width, read and written
  -- at its view's (`WOK`), and none a part whose whole another is (what
  -- the machine returns in a part, then its whole, the variables would not).
  RetApart : List Reg → Set
  RetApart gs = ∀ {g g′ u o p} → In g gs → In g′ gs → u ∈V VS → In (+ o HT., p) (vParts u) → regName g ≡ regName p → ¬ (regName g′ ≡ wn u)

  RetOK : Term → Set
  RetOK (TRet xs)     = (∀ x → In x xs → (argVal x ∶ regW (argReg x)) × WOK (argReg x)) × (RetApart (map argReg xs)
                        × (∀ g → In g (map argReg xs) → RegFile.Fits RFo g))
  RetOK (TFall _)     = ⊤
  RetOK (TGoto _)     = ⊤
  RetOK (TIf _ _ _)   = ⊤
  RetOK (TSwitch _ _) = ⊤
  RetOK TEnd          = ⊤

  TermOK : Term → Set
  TermOK t = TermE t × RetOK t

  BlockOK : Block → Set
  BlockOK b = (∀ s → In s (bStmts b) → StmtOK s) × TermOK (bTerm b)

module SepGraph (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) (ins : Ins) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Reads sc F (SepWorld.model SW) using (WOK; WholeOK)
  open RetOKs sc F (SepWorld.model SW) public
  open Merges sc F SW using (exec-++)
  open SepStmts sc F SW
  open Ends sc F SW using (EndOK; e-τ; e-ex; e-rel; e-next; end-ok; weaken)
  module GO = Graph cfgO F RFo Wo
  module GF = Graph cfgF F RFf Wf

  -- What a block starts from, and what its predecessors' ends sync to.
  Hin : Integer → Held
  Hin a = fromMaybe (start sc VS a emptyNM) (insAt ins a)

  Ns : Integer → Held
  Ns a = fromMaybe emptyNM (insAt ins a)

  nh : ∀ (m : HM.Maybe Held) a {σ τ} → SRel (fromMaybe emptyNM m) σ τ → SRel (fromMaybe (start sc VS a emptyNM) m) σ τ
  nh (HM.Just h) a R = R
  nh HM.Nothing  a R = weaken R (λ iu t → inj₁ refl)

  ns-hin : ∀ a {σ τ} → SRel (Ns a) σ τ → SRel (Hin a) σ τ
  ns-hin a R = nh (insAt ins a) a R

  rw : Block → Block
  rw = rewriteB sc VS ins

  -- -------------------------------------------------------------------------
  -- What a block asks: its statements and its end's expressions


  -- -------------------------------------------------------------------------
  -- The statements

  body-run : ∀ {h σ τ ss σ′ ev} → SRel h σ τ → (∀ s → In s ss → StmtOK s) → RO.Exec σ ss σ′ ev → StOK σ′ τ (bodyS sc VS h ss) ev
  body-run {τ = τ} R ok RO.xNil = record { t-τ = τ ; t-ex = RF.xNil ; t-rel = R }
  body-run {h} R ok (RO.xCons {s = s} {ss = ss} x xs) = record
    { t-τ   = t-τ (body-run (t-rel (stmt-ok R (ok s in-here) x)) (λ s′ t → ok s′ (in-there t)) xs)
    ; t-ex  = exec-++ (t-ex (stmt-ok R (ok s in-here) x)) (t-ex (body-run (t-rel (stmt-ok R (ok s in-here) x)) (λ s′ t → ok s′ (in-there t)) xs))
    ; t-rel = t-rel (body-run (t-rel (stmt-ok R (ok s in-here) x)) (λ s′ t → ok s′ (in-there t)) xs) }

  body-cut : ∀ {h σ τ ss ev} → SRel h σ τ → (∀ s → In s ss → StmtOK s) → RO.ExecCut σ ss ev → RF.ExecCut τ (fst (bodyS sc VS h ss)) ev
  body-cut {h} R ok (RO.cHere {s = s} k) = cut-h (c-ex (stmt-cut R (ok s in-here) k))
  body-cut {h} R ok (RO.cThere {s = s} x xs) =
    exec-cut-h (t-ex (stmt-ok R (ok s in-here) x)) (body-cut (t-rel (stmt-ok R (ok s in-here) x)) (λ s′ t → ok s′ (in-there t)) xs)

  -- -------------------------------------------------------------------------
  -- A block: the statements, the end's merges, the end's syncs

  nexts : Block → List Held
  nexts b = nextsOf ins (bTerm b)

  record BlkOK (σ′ τ : St) (b : Block) (ev : List Event) : Set where
    field
      k-τ    : St
      k-ex   : RF.Exec τ (bStmts (rw b)) k-τ ev
      k-rel  : SRel (snd (body sc VS (Hin (bStart b)) (bStmts b) (bTerm b))) σ′ k-τ
      k-wh   : ∀ e → In e (termExprs (bTerm b)) → ∀ q → q ∈R regsOf e → WholeOK (snd (body sc VS (Hin (bStart b)) (bStmts b) (bTerm b))) q
      k-next : ∀ n → In n (nexts b) → SRel n σ′ k-τ
  open BlkOK public

  ev-nil : ∀ (ev : List Event) → (ev ++ˡ []) ++ˡ [] ≡ ev
  ev-nil ev = trans (++-identityʳ (ev ++ˡ [])) (++-identityʳ ev)

  blk-mk : ∀ {σ′ τ b ev} (Sb : StOK σ′ τ (bodyS sc VS (Hin (bStart b)) (bStmts b)) ev)
         → (Pt : Pre σ′ (t-τ Sb) (termExprs (bTerm b)) (syncFor (scMachine sc) VS (snd (bodyS sc VS (Hin (bStart b)) (bStmts b))) (termExprs (bTerm b))))
         → EndOK σ′ (p-τ Pt) (snd (syncFor (scMachine sc) VS (snd (bodyS sc VS (Hin (bStart b)) (bStmts b))) (termExprs (bTerm b)))) (nexts b)
                 (endSync (scMachine sc) VS (nexts b)
                    (HP.foldl (merge (scMachine sc)) ([] HT., snd (syncFor (scMachine sc) VS (snd (bodyS sc VS (Hin (bStart b)) (bStmts b))) (termExprs (bTerm b))))
                       (HP.filter (liftFor (nexts b) (snd (syncFor (scMachine sc) VS (snd (bodyS sc VS (Hin (bStart b)) (bStmts b))) (termExprs (bTerm b))))) VS)))
         → BlkOK σ′ τ b ev
  blk-mk {τ = τ} {b} {ev} Sb Pt E = record
    { k-τ    = e-τ E
    ; k-ex   = subst (RF.Exec τ (bStmts (rw b)) (e-τ E)) (ev-nil ev) (exec-++ (exec-++ (t-ex Sb) (p-ex Pt)) (e-ex E))
    ; k-rel  = e-rel E
    ; k-wh   = p-wh Pt
    ; k-next = e-next E }

  blk-run : ∀ {σ τ σ′ ev} b → BlockOK b → SRel (Hin (bStart b)) σ τ → RO.Exec σ (bStmts b) σ′ ev → BlkOK σ′ τ b ev
  blk-run b ok R ex =
    blk-mk {b = b} (body-run R (proj₁ ok) ex)
      (pre-for (t-rel (body-run R (proj₁ ok) ex)) (termExprs (bTerm b)))
      (end-ok (p-rel (pre-for (t-rel (body-run R (proj₁ ok) ex)) (termExprs (bTerm b)))) (nexts b))

  -- A block cut inside a call: the separated block is cut alike.
  blk-cut : ∀ {σ τ ev} b → BlockOK b → SRel (Hin (bStart b)) σ τ → RO.ExecCut σ (bStmts b) ev → RF.ExecCut τ (bStmts (rw b)) ev
  blk-cut b ok R c = cut-h (cut-h (body-cut R (proj₁ ok) c))

  -- -------------------------------------------------------------------------
  -- The end goes where the machine's went

  nxMap : Held → Next → Next
  nxMap h (goTo a)   = goTo a
  nxMap h (goRet xs) = goRet (map (rdArg h) xs)
  nxMap h goEnd      = goEnd

  go-sim : ∀ {h σ τ t nx} → SRel h σ τ → TermE t → (∀ e → In e (termExprs t) → ∀ q → q ∈R regsOf e → WholeOK h q)
         → GO.Go σ t nx → GF.Go τ (mapTerm (readsIn (scMachine sc) VS h) t) (nxMap h nx)
  go-sim R ok wh GO.gRet  = GF.gRet
  go-sim R ok wh GO.gEnd  = GF.gEnd
  go-sim R ok wh GO.gFall = GF.gFall
  go-sim R ok wh GO.gGoto = GF.gGoto
  go-sim R ok wh (GO.gIfT {c = c} ev)    = GF.gIfT (rd-v R c (ok c in-here) (wh c in-here) ev)
  go-sim R ok wh (GO.gIfF {c = c} ev)    = GF.gIfF (rd-v R c (ok c in-here) (wh c in-here) ev)
  go-sim R ok wh (GO.gSw {e = e} ev ta)  = GF.gSw (rd-v R e (ok e in-here) (wh e in-here) ev) ta

  go-ret : ∀ {σ t xs} → GO.Go σ t (goRet xs) → t ≡ TRet xs
  go-ret GO.gRet = refl

  -- -------------------------------------------------------------------------
  -- How the runs end: alike

  data SMatch : Final → Final → Set where
    sRet : ∀ {h xs ys σ τ} → SRel h σ τ → RetOK (TRet xs) → (∀ {vs} → RO.evalAll σ (map argVal xs) ≡ just vs → RF.evalAll τ (map argVal ys) ≡ just vs)
         → map argReg ys ≡ map argReg xs → SMatch (fRet xs σ) (fRet ys τ)
    sEnd : ∀ {h σ τ} → SRel h σ τ → SMatch (fEnd σ) (fEnd τ)
    sOut : ∀ {a σ τ} → SRel (Hin a) σ τ → SMatch (fOut a σ) (fOut a τ)
    sCut : SMatch fCut fCut

  rd-regs : ∀ h xs → map argReg (map (rdArg h) xs) ≡ map argReg xs
  rd-regs h []       = refl
  rd-regs h (x ∷ xs) = cong (argReg x ∷_) (rd-regs h xs)

  -- -------------------------------------------------------------------------
  -- The blocks, separated, by address

  module _ (bs : List Block) (oks : ∀ b → In b bs → BlockOK b) where

    bs′ : List Block
    bs′ = map rw bs

    by-eq : byAddr bs′ ≡ keyed bStart rw bs
    by-eq = cong fromListM (map-map (λ b → (bStart b HT., b)) rw bs)

    look-just : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → lookupM a (byAddr bs′) ≡ HM.Just (rw b)
    look-just {a} {b} lk = trans (cong (lookupM a) by-eq) (lookup-keyed-just bStart rw a bs b lk)

    look-none : ∀ {a} → lookupM a (byAddr bs) ≡ HM.Nothing → lookupM a (byAddr bs′) ≡ HM.Nothing
    look-none {a} lk = trans (cong (lookupM a) by-eq) (trans (lookup-keyed bStart rw a bs) (cong (fmapM rw) lk))

    found-at : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → bStart b ≡ a
    found-at {a} {b} lk = lookup-key bStart bs a b lk

    bi-by : ∀ {a b} → Σ Block (λ y → In y bs × (a HT., b) ≡ (bStart y HT., y)) → In b bs
    bi-by (y , t , e) = subst (λ z → In z bs) (sym (proj₂ (pair-inj e))) t

    blk-in : ∀ {a b} → lookupM a (byAddr bs) ≡ HM.Just b → In b bs
    blk-in {a} {b} lk = bi-by (pairs-keyed bStart bs (a HT., b) (lookup-at a (keyed bStart (λ x → x) bs) b lk))

    rel-at : ∀ {a b σ τ} → lookupM a (byAddr bs) ≡ HM.Just b → SRel (Hin a) σ τ → SRel (Hin (bStart b)) σ τ
    rel-at {σ = σ} {τ} lk R = subst (λ z → SRel (Hin z) σ τ) (sym (found-at lk)) R

    next-in : ∀ {σ a} b → GO.Go σ (bTerm b) (goTo a) → In (Ns a) (nexts b)
    next-in {a = a} b go =
      in-mapH (λ s → fromMaybe emptyNM (insAt ins s)) (nubI [] (succsOf (bTerm b)))
        (pred-nub a (succsOf (bTerm b)) (nubI-cover [] (succsOf (bTerm b)) a (go-succ (bTerm b) go)))

    hbOf : Block → Held
    hbOf b = snd (body sc VS (Hin (bStart b)) (bStmts b) (bTerm b))

    ret-ok : ∀ {σ b xs} → BlockOK b → GO.Go σ (bTerm b) (goRet xs) → ∀ e → In e (map argVal xs) → EOK e
    ret-ok {b = b} ok go e te = proj₁ (proj₂ ok) e (subst (λ z → In e (termExprs z)) (sym (go-ret go)) te)

    ret-wh : ∀ {σ′ τ b ev xs} (K : BlkOK σ′ τ b ev) → GO.Go σ′ (bTerm b) (goRet xs)
           → ∀ e → In e (map argVal xs) → ∀ q → q ∈R regsOf e → WholeOK (hbOf b) q
    ret-wh {b = b} K go e te = k-wh K e (subst (λ z → In e (termExprs z)) (sym (go-ret go)) te)

    th-to : ∀ {a τ e fin} → Σ Final (λ f → GF.Runs bs′ a τ e f × SMatch fin f) → Σ Final (λ f → GF.Then bs′ (goTo a) τ e f × SMatch fin f)
    th-to (f , r , m) = f , GF.tTo r , m

    blk-fin : ∀ {a b σ′ τ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → BlockOK b → (K : BlkOK σ′ τ b e) → GO.Go σ′ (bTerm b) nx
            → Σ Final (λ f → GF.Then bs′ (nxMap (hbOf b) nx) (k-τ K) e′ f × SMatch fin f)
            → Σ Final (λ f → GF.Runs bs′ a τ (e ++ˡ e′) f × SMatch fin f)
    blk-fin lk ok K go (f , th , m) = f , GF.rBlock (look-just lk) (k-ex K) (go-sim (k-rel K) (proj₁ (proj₂ ok)) (k-wh K) go) th , m

    mutual
      -- A run from a block whose holders hold is a run of the separated
      -- blocks, with the same calls, ending alike.
      sep-runs : ∀ {a σ τ e fin} → SRel (Hin a) σ τ → GO.Runs bs a σ e fin → Σ Final (λ f → GF.Runs bs′ a τ e f × SMatch fin f)
      sep-runs R GO.rCut = fCut , GF.rCut , sCut
      sep-runs R (GO.rOut lk) = _ , GF.rOut (look-none lk) , sOut R
      sep-runs R (GO.rStopIn {b = b} lk c) = fCut , GF.rStopIn (look-just lk) (blk-cut b (oks b (blk-in lk)) (rel-at lk R) c) , sCut
      sep-runs R (GO.rStop {b = b} lk ex) = fCut , GF.rStop (look-just lk) (k-ex (blk-run b (oks b (blk-in lk)) (rel-at lk R) ex)) , sCut
      sep-runs R (GO.rBlock {b = b} lk ex go th) =
        blk-fin lk (oks b (blk-in lk)) (blk-run b (oks b (blk-in lk)) (rel-at lk R) ex) go
          (sep-then (oks b (blk-in lk)) (blk-run b (oks b (blk-in lk)) (rel-at lk R) ex) go th)

      sep-then : ∀ {b σ′ τ e nx e′ fin} → BlockOK b → (K : BlkOK σ′ τ b e) → GO.Go σ′ (bTerm b) nx → GO.Then bs nx σ′ e′ fin
               → Σ Final (λ f → GF.Then bs′ (nxMap (hbOf b) nx) (k-τ K) e′ f × SMatch fin f)
      sep-then {b} ok K go (GO.tTo {a = a} r) = th-to (sep-runs (ns-hin a (k-next K (Ns a) (next-in b go))) r)
      sep-then {b} ok K go (GO.tRet {xs = xs}) =
        _ , GF.tRet , sRet (k-rel K) (subst RetOK (go-ret go) (proj₂ (proj₂ ok))) (λ ev → args-v (k-rel K) xs (ret-ok {b = b} ok go) (ret-wh {b = b} K go) ev) (rd-regs (hbOf b) xs)
      sep-then ok K go GO.tEnd = _ , GF.tEnd , sEnd (k-rel K)

-- ---------------------------------------------------------------------------
-- The theorem

module Separate (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) (bs : List Block) where
  open SepGraph sc F SW (insOf sc (viewsOf sc) bs) public
  open Rels sc F (SepWorld.model SW)
  open Ends sc F SW using (weaken)

  ins : Ins
  ins = insOf sc (viewsOf sc) bs

  so-by : (oks : ∀ b → In b bs → BlockOK b) → ∀ {a σ τ e fin} → SRel (Hin a) σ τ → GO.Runs bs a σ e fin
        → (c : Bool) → HP.null (viewsOf sc) ≡ c
        → Σ Final (λ f → GF.Runs (if c then bs else map (rewriteB sc (viewsOf sc) ins) bs) a τ e f × SMatch fin f)
  so-by oks R r False c = sep-runs bs oks R r
  so-by oks {a} {σ} {τ} {e} {fin} R r True c =
    subst (λ z → Σ Final (λ f → GF.Runs z a τ e f × SMatch fin f))
          (trans (cong (λ vs → map (rewriteB sc vs ins) bs) (null-nil (viewsOf sc) c)) (map-rb-nil sc ins bs))
          (sep-runs bs oks R r)

  -- Separation refines what the function means: a run on the machine,
  -- from a block whose holders hold, is a run of what Sep.separate gives on
  -- the variables, with the same calls in the same order, and ends alike.
  separate-ok : (oks : ∀ b → In b bs → BlockOK b) → ∀ {a σ τ e fin} → SRel (Hin a) σ τ → GO.Runs bs a σ e fin
              → Σ Final (λ f → GF.Runs (separate sc bs) a τ e f × SMatch fin f)
  separate-ok oks R r = so-by oks R r (HP.null (viewsOf sc)) refl

  -- -------------------------------------------------------------------------
  -- At the entry: the parameters in the variables the signature names

  atE : Held
  atE = atEntry sc (viewsOf sc)

  entry : Integer
  entry = scEntry sc

  ≡ᵇ-refl′ : ∀ m → (m ℕ.≡ᵇ m) ≡ True
  ≡ᵇ-refl′ ℕ.zero    = refl
  ≡ᵇ-refl′ (ℕ.suc m) = ≡ᵇ-refl′ m

  eqI-refl : ∀ a → eqI a a ≡ True
  eqI-refl (+ m)      = ≡ᵇ-refl′ m
  eqI-refl ℤ.-[1+ m ] = ≡ᵇ-refl′ m

  uw-by : ∀ A g n (m : HM.Maybe Holder) → lookupNM n A ≡ m → heldAt A n ≡ InBoth ⊎ heldAt (unionNM A g) n ≡ heldAt A n
  uw-by A g n (HM.Just x) e =
    inj₂ (trans (cong (fromMaybe InBoth) (trans (lookup-union n A g) (cong (HP.maybe (lookupNM n g) HM.Just) e))) (sym (cong (fromMaybe InBoth) e)))
  uw-by A g n HM.Nothing  e = inj₁ (cong (fromMaybe InBoth) e)

  -- What a union adds to holds where the first said nothing.
  union-wk : ∀ A g n → heldAt A n ≡ InBoth ⊎ heldAt (unionNM A g) n ≡ heldAt A n
  union-wk A g n = uw-by A g n (lookupNM n A) refl

  EInv : Ins → Set
  EInv m = ∀ kv → In kv m → eqI (HT.fst kv) entry ≡ True → ∀ h → HT.snd kv ≡ HM.Just h → Σ Held (λ g → h ≡ unionNM atE g)

  just-inj : ∀ {x y : Held} → HM.Just x ≡ HM.Just y → x ≡ y
  just-inj refl = refl

  mi-by : ∀ (f : Block → HM.Maybe Held) → (∀ b → eqI (bStart b) entry ≡ True → ∀ h → f b ≡ HM.Just h → Σ Held (λ g → h ≡ unionNM atE g))
        → ∀ kv → Σ Block (λ b → In b bs × (bStart b HT., f b) ≡ kv) → eqI (HT.fst kv) entry ≡ True → ∀ h → HT.snd kv ≡ HM.Just h
        → Σ Held (λ g → h ≡ unionNM atE g)
  mi-by f ok .(bStart b HT., f b) (b , t , refl) e h eh = ok b e h eh

  map-inv : ∀ (f : Block → HM.Maybe Held) → (∀ b → eqI (bStart b) entry ≡ True → ∀ h → f b ≡ HM.Just h → Σ Held (λ g → h ≡ unionNM atE g))
          → EInv (map (λ b → (bStart b HT., f b)) bs)
  map-inv f ok kv t e h eh = mi-by f ok kv (in-mapH-inv (λ b → (bStart b HT., f b)) bs t) e h eh

  fm-start : ∀ a (X : HM.Maybe Held) → eqI a entry ≡ True → ∀ h → HP.fmap (start sc (viewsOf sc) a) X ≡ HM.Just h → Σ Held (λ g → h ≡ unionNM atE g)
  fm-start a (HM.Just x) e h eh = x , trans (sym (just-inj eh)) (if-T e)

  init-ok : ∀ b → eqI (bStart b) entry ≡ True → ∀ h
          → (if eqI (bStart b) entry then HM.Just (start sc (viewsOf sc) (bStart b) emptyNM) else HM.Nothing) ≡ HM.Just h
          → Σ Held (λ g → h ≡ unionNM atE g)
  init-ok b e h eh = emptyNM , trans (sym (just-inj (trans (sym (if-T e)) eh))) (if-T e)

  step-inv : ∀ m → EInv (stepIns sc (viewsOf sc) bs m)
  step-inv m = map-inv _ (λ b e h eh → fm-start (bStart b) _ e h eh)

  mutual
    settle-inv : ∀ n m → EInv m → EInv (settle sc (viewsOf sc) bs n m)
    settle-inv Done     m I = I
    settle-inv (More n) m I = sb-inv n m (stepIns sc (viewsOf sc) bs m) I (step-inv m) (eqIns (stepIns sc (viewsOf sc) bs m) m) refl

    sb-inv : ∀ n m m2 → EInv m → EInv m2 → (c : Bool) → eqIns m2 m ≡ c → EInv (settleBy sc (viewsOf sc) bs n m m2)
    sb-inv n m m2 I I2 True  c = subst EInv (sym (if-T c)) I
    sb-inv n m m2 I I2 False c = subst EInv (sym (if-F c)) (settle-inv n m2 I2)

  ins-inv : EInv ins
  ins-inv = settle-inv (fuelL (HP.concatMap (λ b → b ∷ HP.concatMap (λ v → b ∷ b ∷ map (λ _ → b) (vParts v)) (viewsOf sc)) bs) (More Done)) _ (map-inv _ init-ok)

  hb-there : ∀ {kv m a h} → Σ (Integer HT.× HM.Maybe Held) (λ kv′ → In kv′ m × eqI (HT.fst kv′) a ≡ True × HT.snd kv′ ≡ HM.Just h)
           → Σ (Integer HT.× HM.Maybe Held) (λ kv′ → In kv′ (kv ∷ m) × eqI (HT.fst kv′) a ≡ True × HT.snd kv′ ≡ HM.Just h)
  hb-there (kv′ , t , c , e) = kv′ , in-there t , c , e

  hit-by : ∀ kv m a h → (c : Bool) → eqI (HT.fst kv) a ≡ c → (if c then HT.snd kv else insAt m a) ≡ HM.Just h
         → (∀ h′ → insAt m a ≡ HM.Just h′ → Σ (Integer HT.× HM.Maybe Held) (λ kv′ → In kv′ m × eqI (HT.fst kv′) a ≡ True × HT.snd kv′ ≡ HM.Just h′))
         → Σ (Integer HT.× HM.Maybe Held) (λ kv′ → In kv′ (kv ∷ m) × eqI (HT.fst kv′) a ≡ True × HT.snd kv′ ≡ HM.Just h)
  hit-by kv m a h True  c e ih = kv , in-here , c , e
  hit-by kv m a h False c e ih = hb-there (ih h e)

  insAt-hit : ∀ m a h → insAt m a ≡ HM.Just h → Σ (Integer HT.× HM.Maybe Held) (λ kv → In kv m × eqI (HT.fst kv) a ≡ True × HT.snd kv ≡ HM.Just h)
  insAt-hit (kv ∷ m) a h e = hit-by kv m a h (eqI (HT.fst kv) a) refl e (insAt-hit m a)

  eh-by : ∀ {h} → Σ (Integer HT.× HM.Maybe Held) (λ kv → In kv ins × eqI (HT.fst kv) entry ≡ True × HT.snd kv ≡ HM.Just h)
        → Σ Held (λ g → h ≡ unionNM atE g)
  eh-by {h} (kv , t , c , e) = ins-inv kv t c h e

  er-u : ∀ {σ τ h} → SRel atE σ τ → Σ Held (λ g → h ≡ unionNM atE g) → SRel h σ τ
  er-u R (g , refl) = weaken R (λ {u} {o} {p} iu t → union-wk atE g (regName p))

  er-by : ∀ {σ τ} → SRel atE σ τ → (m : HM.Maybe Held) → insAt ins entry ≡ m → SRel (fromMaybe (start sc (viewsOf sc) entry emptyNM) m) σ τ
  er-by {σ} {τ} R (HM.Just h) e = er-u R (eh-by (insAt-hit ins entry h e))
  er-by {σ} {τ} R HM.Nothing  e =
    subst (λ z → SRel z σ τ) (sym (if-T (eqI-refl entry))) (weaken R (λ {u} {o} {p} iu t → union-wk atE emptyNM (regName p)))

  -- Each key of the table is a block's address.
  KInv : Ins → Set
  KInv m = ∀ kv → In kv m → Σ Block (λ b → In b bs × HT.fst kv ≡ bStart b)

  ki-by : ∀ (f : Block → HM.Maybe Held) kv → Σ Block (λ b → In b bs × (bStart b HT., f b) ≡ kv) → Σ Block (λ b → In b bs × HT.fst kv ≡ bStart b)
  ki-by f .(bStart b HT., f b) (b , t , refl) = b , t , refl

  map-ki : ∀ (f : Block → HM.Maybe Held) → KInv (map (λ b → (bStart b HT., f b)) bs)
  map-ki f kv t = ki-by f kv (in-mapH-inv (λ b → (bStart b HT., f b)) bs t)

  mutual
    settle-ki : ∀ n m → KInv m → KInv (settle sc (viewsOf sc) bs n m)
    settle-ki Done     m I = I
    settle-ki (More n) m I = sb-ki n m (stepIns sc (viewsOf sc) bs m) I (map-ki _) (eqIns (stepIns sc (viewsOf sc) bs m) m) refl

    sb-ki : ∀ n m m2 → KInv m → KInv m2 → (c : Bool) → eqIns m2 m ≡ c → KInv (settleBy sc (viewsOf sc) bs n m m2)
    sb-ki n m m2 I I2 True  c = subst KInv (sym (if-T c)) I
    sb-ki n m m2 I I2 False c = subst KInv (sym (if-F c)) (settle-ki n m2 I2)

  ins-ki : KInv ins
  ins-ki = settle-ki (fuelL (HP.concatMap (λ b → b ∷ HP.concatMap (λ v → b ∷ b ∷ map (λ _ → b) (vParts v)) (viewsOf sc)) bs) (More Done)) _
    (map-ki (λ b → if eqI (bStart b) (scEntry sc) then HM.Just (start sc (viewsOf sc) (bStart b) emptyNM) else HM.Nothing))

  ik2 : ∀ {a} (kv : Integer HT.× HM.Maybe Held) → Σ Block (λ b → In b bs × HT.fst kv ≡ bStart b) → eqI (HT.fst kv) a ≡ True → Σ Block (λ b → In b bs × eqI (bStart b) a ≡ True)
  ik2 {a} kv (b , tb , eb) c = b , tb , subst (λ z → eqI z a ≡ True) eb c

  ik-by : ∀ {a h} → Σ (Integer HT.× HM.Maybe Held) (λ kv → In kv ins × eqI (HT.fst kv) a ≡ True × HT.snd kv ≡ HM.Just h)
        → Σ Block (λ b → In b bs × eqI (bStart b) a ≡ True)
  ik-by (kv , t , c , _) = ik2 kv (ins-ki kv t) c

  -- What the table holds at an address is a block's.
  ins-key : ∀ a h → insAt ins a ≡ HM.Just h → Σ Block (λ b → In b bs × eqI (bStart b) a ≡ True)
  ins-key a h e = ik-by (insAt-hit ins a h e)

  -- The holders at the entry hold when the parameters' holders do.
  entry-rel : ∀ {σ τ} → SRel atE σ τ → SRel (Hin entry) σ τ
  entry-rel R = er-by R (insAt ins entry) refl

  -- The theorem from the function's entry.
  separate-entry : (oks : ∀ b → In b bs → BlockOK b) → ∀ {σ τ e fin} → SRel atE σ τ → GO.Runs bs entry σ e fin
                 → Σ Final (λ f → GF.Runs (separate sc bs) entry τ e f × SMatch fin f)
  separate-entry oks R r = separate-ok oks (entry-rel R) r
