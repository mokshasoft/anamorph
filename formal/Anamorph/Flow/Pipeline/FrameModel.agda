-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's premises of the model (plan 0.16, section 3): what
-- Pipeline/FrameWhole.agda asks of the register files, from what they
-- are (Pipeline/Model.agda's Files: each function's file the model's
-- rows with the widths of its table, the table its versions', checked
-- by Decompile.hs: Model/Widths's CodeFits).
--
-- fitsV (step 3's link): each region's variable fits its function's
-- file, the versions holding one of its own that names every region
-- (Frame/Slots/Widths.agda's regionsVersion). ovSelf, selfPart (Sp/Link,
-- the files): each name among its own overlaps and parts, the rows'.
-- spKept, sp0Kept (Sp/Link): no call's writes reach the stack pointer or
-- sp0, where the clobbers are the model's clobbersOf and its caller-save
-- registers meet neither (keptOk, Model/Conv). framePassA-model: the
-- code of Frame.hs's configuration is the semantics' (one model).
module Anamorph.Flow.Pipeline.FrameModel where

open import Haskell.Prelude hiding (Eq; _,_; _×_; _,_,_; _×_×_; ⊥; Maybe; Just; Nothing; maybe)
open import Haskell.Prelude as HP using (Maybe; Just; Nothing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Frame.Same using (module FrameSame)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Sem.Params using (in-++ˡ; in-++ʳ)
open import Anamorph.Flow.Control.Targets using (in-map)
open import Anamorph.Flow.Model using (Rows; rowsOk; splitOf; partsOf; overlapsOf; allRegs; regsOfB; regsOfS; regsOfT; widthsOne; clobbersOf; keptOk; convOwn; convKeeps)
open import Anamorph.Flow.Model.Conv using (module Kept; module Selves)
open import Anamorph.Flow.Sem.Prog using (module Clob; SelfPart)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Model.Widths using (in-cm; widthsOf; module CodeFits)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; lcOverlaps; lcClobbers)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Frame.Slots.Types using (Region; rgVar)
open import Anamorph.Flow.Frame.Slots.Widths using (regionsVersion; nameIn; namesIn; sigsIn; retsIn; plainIn; retsPlainIn)
open import Anamorph.Flow.FixCall using (Sigs; sigLookup; isSlot)
open import Anamorph.Flow.Sem using (sigAt)
open import Anamorph.Flow.Sem.Prog using (Func; fRets; Proto; pSp; pLink; pModes)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_)
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Prim.Names.Laws using (eqS; ||-T)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.Prim.Names.Laws using (if-T; if-F)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Tuple as HT

-- Each region's variable is a register of the versions, regionsVersion
-- among them.
region-in : ∀ gs g vs → In g gs → In (rgVar g) (allRegs (regionsVersion gs ∷ vs))
region-in gs g vs i =
  in-cm (concatMap regsOfB) (rgVar g) (regionsVersion gs) (regionsVersion gs ∷ vs) in-here
    (in-cm regsOfB (rgVar g) (MkBlock 0 (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs) TEnd) (regionsVersion gs) in-here
       (in-++ˡ (rgVar g) (concatMap regsOfS (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs)) (regsOfT TEnd)
          (in-cm regsOfS (rgVar g) (Assign (rgVar g) (RegE (rgVar g))) (map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) gs)
             (in-map (λ g′ → Assign (rgVar g′) (RegE (rgVar g′))) g gs i) in-here)))

-- Each function's file (Files' RFo: the model's rows, the widths of its
-- table) where each function's versions pass the check and hold step
-- 3's regions' version: every region's variable fits (fitsV).
module RegionFits (cfg : LiveCfg) (rows : Rows) (machs : List Reg)
  (rok   : rowsOk (lcRegAt cfg) rows ≡ True)
  (split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (machs-all : ∀ n q → lcRegAt cfg n ≡ Just q → In q machs)
  (mach-named : ∀ n q → lcRegAt cfg n ≡ Just q → regName q ≡ n)
  -- each function's step-3 regions and its other versions, checked
  (regsOf : ℕ → List Region) (vsOf : ℕ → List (List Block))
  (ok : ∀ tv → widthsOne (lcRegAt cfg) machs (regionsVersion (regsOf tv) ∷ vsOf tv) ≡ True) where

  RF : ℕ → RegFile cfg
  RF tv = ModelRF.Proved.regFile cfg rows (widthsOf machs (regionsVersion (regsOf tv) ∷ vsOf tv)) rok split parts ov

  fitsV : ∀ tv g → In g (regsOf tv) → RegFile.Fits (RF tv) (rgVar g)
  fitsV tv g i = CodeFits.code-fits cfg rows machs (regionsVersion (regsOf tv) ∷ vsOf tv) machs-all mach-named (ok tv)
                   (rgVar g) (region-in (regsOf tv) g (vsOf tv) i)

-- The configuration's names and calls, of the model's rows and clobbers.
module ConvFacts (cfg : LiveCfg) (rows : Rows) (kept save regs : List String)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (clob  : ∀ c → lcClobbers cfg c ≡ clobbersOf rows kept save regs (convOwn c) (convKeeps c))
  (kok   : keptOk rows kept save ≡ True) where

  ovSelf : ∀ n → n ∈N lcOverlaps cfg n
  ovSelf = Selves.ov-self cfg rows ov

  selfPart : SelfPart cfg
  selfPart = Selves.self-part cfg rows parts

  -- a name among the kept: no call's writes reach it (the stack pointer's
  -- and sp0's, spKept and sp0Kept)
  keptNot : ∀ n → elem n kept ≡ True → ∀ c → Clob.touchB cfg c n ≡ False
  keptNot n e c = Kept.Touch.kept-touch rows kept cfg save regs ov clob kok c n e

-- framePass's code of two configurations of one model (Frame.hs's,
-- liveCfgA of no signatures and no names, and the semantics', the
-- program's: propagation's) is the same: it reads the model's fields
-- alone (Frame/Same.agda).
framePassA-model : ∀ (u : Integer) (dn : Bool) (md : ModelCfg) (p q : FnCfg) cfgD cfgS sc entry offs rs fr bs
                 → FP.framePassA u dn (liveCfgOf md p) cfgD cfgS sc entry offs rs fr bs
                   ≡ FP.framePassA u dn (liveCfgOf md q) cfgD cfgS sc entry offs rs fr bs
framePassA-model u dn md p q = FrameSame.framePassA-same u dn (liveCfgOf md p) (liveCfgOf md q) refl refl refl

-- The names a region may not have, of the program's check (sigsIn,
-- retsIn, Frame/Slots/Widths.agda): step 3's link's sigIn and retIn.
just-inj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
just-inj refl = refl

mutual
  sl-in : ∀ k (sigs : Sigs) ps → sigLookup k sigs ≡ Just ps → Σ Integer (λ j → In (j HT., ps) sigs)
  sl-in k []               ps ()
  sl-in k ((j HT., v) ∷ rest) ps h = sl-b k j v rest ps (k == j) refl h

  sl-b : ∀ k j v rest ps (b : Bool) → (k == j) ≡ b → (if k == j then Just v else sigLookup k rest) ≡ Just ps
       → Σ Integer (λ j′ → In (j′ HT., ps) ((j HT., v) ∷ rest))
  sl-b k j v rest ps True  e h = j , subst (λ z → In (j HT., z) ((j HT., v) ∷ rest)) (just-inj (trans (sym (if-T e)) h)) in-here
  sl-b k j v rest ps False e h = proj₁ (sl-in k rest ps (trans (sym (if-F e)) h)) , in-there (proj₂ (sl-in k rest ps (trans (sym (if-F e)) h)))

-- a name among a list, as elem says
el2 : ∀ (m x : String) (xs : List String) → (m == x) ≡ True ⊎ elem m xs ≡ True → (elem m xs ≡ True → In m xs) → In m (x ∷ xs)
el2 m x xs (inj₁ e) k = subst (λ z → In m (z ∷ xs)) (eqS m x e) in-here
el2 m x xs (inj₂ e) k = in-there (k e)

elem→In : ∀ (m : String) (xs : List String) → elem m xs ≡ True → In m xs
elem→In m (x ∷ xs) h = el2 m x xs (||-T {m == x} h) (elem→In m xs)

or-in : ∀ n ns → nameIn ns n ≡ True → isSlot n ≡ False → In n ns
or-in n ns h s = elem→In n ns (subst (λ b → (b || elem n ns) ≡ True) s h)

sigIn-of : ∀ ns (sigs : Sigs) → sigsIn ns sigs ≡ True
         → ∀ t ps p → sigAt sigs t ≡ Just ps → In p ps → isSlot (regName p) ≡ False → In (regName p) ns
sigIn-of ns sigs ok t ps p h ip s =
  or-in (regName p) ns
    (all-In (nameIn ns) (map regName ps) (regName p)
       (all-In (λ tp → namesIn ns (map regName (HT.snd tp))) sigs (proj₁ (sl-in (+ t) sigs ps h) HT., ps) ok (proj₂ (sl-in (+ t) sigs ps h)))
       (in-map regName p ps ip))
    s

retIn-of : ∀ ns (fs : List Func) → retsIn ns (map fRets fs) ≡ True
         → ∀ f → In f fs → ∀ n → elem n (fRets f) ≡ True → isSlot n ≡ False → In n ns
retIn-of ns fs ok f i n e s =
  or-in n ns (all-In (nameIn ns) (fRets f) n (all-In (namesIn ns) (map fRets fs) (fRets f) ok (in-map fRets f fs i)) (elem→In n (fRets f) e)) s

-- The convention's names (step 3's link's protoIn, Link/Defs.agda's
-- ProtoNm): the stack pointer, the link register, the mode registers,
-- among the names (Program.hs's checkNames lists them after the model's).
protoNames : Proto → List String
protoNames P = regName (pSp P) ∷ (HP.maybe [] (λ l → regName l ∷ []) (pLink P) ++ map (λ m → regName (HT.fst m)) (pModes P))

link-in : ∀ (ml : Maybe Reg) n → HP.maybe ⊥ (λ l → n ≡ regName l) ml → In n (HP.maybe [] (λ l → regName l ∷ []) ml)
link-in Nothing  n ()
link-in (Just l) n refl = in-here

protoIn-of : ∀ (P : Proto) (ns : List String) → (∀ n → In n (protoNames P) → In n ns)
           → ∀ n → (n ≡ regName (pSp P)) ⊎ ((HP.maybe ⊥ (λ l → n ≡ regName l) (pLink P)) ⊎ Σ Reg (λ m → Σ ℕ (λ v → In (m HT., v) (pModes P) × (n ≡ regName m))))
           → In n ns
protoIn-of P ns ext n (inj₁ refl) = ext n in-here
protoIn-of P ns ext n (inj₂ (inj₁ h)) =
  ext n (in-there (in-++ˡ n (HP.maybe [] (λ l → regName l ∷ []) (pLink P)) (map (λ m → regName (HT.fst m)) (pModes P)) (link-in (pLink P) n h)))
protoIn-of P ns ext n (inj₂ (inj₂ (m , v , i , refl))) =
  ext n (in-there (in-++ʳ n (HP.maybe [] (λ l → regName l ∷ []) (pLink P)) (map (λ m′ → regName (HT.fst m′)) (pModes P))
          (in-map (λ m′ → regName (HT.fst m′)) (m HT., v) (pModes P) i)))

framePre-model : ∀ (u : Integer) (dn : Bool) (md : ModelCfg) (p q : FnCfg) cfgD sc entry offs rs bs
               → FP.framePre u dn (liveCfgOf md p) cfgD sc entry offs rs bs ≡ FP.framePre u dn (liveCfgOf md q) cfgD sc entry offs rs bs
framePre-model u dn md p q = FrameSame.framePre-same u dn (liveCfgOf md p) (liveCfgOf md q) refl refl refl

-- Each function's results plain (Frame/Sp/Link.agda's retsPlain), of the
-- program's check (retsPlainIn).
retsPlain-of : ∀ over (fs : List Func) → retsPlainIn over (map fRets fs) ≡ True
             → ∀ f → In f fs → ∀ n → elem n (fRets f) ≡ True → plainIn over n ≡ True
retsPlain-of over fs ok f i n e =
  all-In (plainIn over) (fRets f) n (all-In (all (plainIn over)) (map fRets fs) (fRets f) ok (in-map fRets f fs i)) (elem→In n (fRets f) e)
