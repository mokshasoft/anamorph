-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's head: propagation
-- (Prop.propagateModes, Decompile.hs's bs2p, from framePass's blocks)
-- as a step of the pipeline theorem. Its premises of the configuration
-- are one record (`PropPrem`, PropLink's), and it adds no target to a
-- function (`prop-tgt`), so the premise of the tail calls is of the
-- functions before it.
module Anamorph.Flow.Pipeline.Head where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_)
import Haskell.Prim as HPr
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcAll; lcOverlaps; lcMachine; lcSigs)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile; module RegFile; regs; sigAt)
open import Anamorph.Flow.Sem.Compose using (Back; Good; Pass)
open import Anamorph.Flow.Sem.Graph using (module Graph; fOut)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Tails using (TargetIn; TargetsIn; tgt-refl)
open import Anamorph.Flow.Control.Targets using (SubT)
open import Anamorph.Flow.Pipeline.Targets using (mapTerm-sub)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Prop
  using (PropCfg; pcRegAt; keptFlag; propagateModes; propagateChecked; propagateAll; propGo; propNext; propagateBlock;
         modesReal; pcClobbers; pcVirtual; pcModesAtCalls; pcMachine; State; blockWith; blockFrom; endOut; keepAll; withSplits;
         widthsOK; modesOK; assigned; cleanOut; step; MkBind; flagReg; blockFlags; seedOf; nubI)
  renaming (Env to PEnv)
import Anamorph.Flow.Prop
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Copy using (module Copy)
open import Anamorph.Flow.Prop.Assign using (Links)
open import Anamorph.Flow.Prop.Link using (module PropLink)
open import Anamorph.Prim.Names using (lookupM; AddrMap; unionNM; fromListNM; findWithDefaultM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
import Anamorph.Prim.Names.NameMaps as NM

-- ---------------------------------------------------------------------------
-- Propagation of a function, and its targets.

propOf : PropCfg → (Func → AddrMap PEnv) → Func → Func
propOf pc seedsOf f = MkFunc (fEntry f) (propagateModes pc (fEntry f) (seedsOf f) (fBlocks f)) (fRets f)

Origin : List Block → Block → Set
Origin bs b′ = Σ Block (λ b → In b bs × SubT (bTerm b) (bTerm b′))

there-o : ∀ {x bs b′} → Origin bs b′ → Origin (x ∷ bs) b′
there-o (b , i , s) = b , in-there i , s

with-sub : ∀ cfg b env out → SubT (bTerm b) (bTerm (fst (blockWith cfg b env out)))
with-sub cfg b env out = mapTerm-sub (Anamorph.Flow.Prop.subst cfg (withSplits cfg env)) (bTerm b)

from-sub : ∀ cfg b (s : State) → SubT (bTerm b) (bTerm (fst (blockFrom cfg b s)))
from-sub cfg b s = with-sub cfg b (endOut s (keepAll cfg (fst s) (snd s))) (fst (keepAll cfg (fst s) (snd s)))

blk-sub : ∀ cfg seed b → SubT (bTerm b) (bTerm (fst (propagateBlock cfg seed b)))
blk-sub cfg seed b = from-sub cfg b (foldl (step cfg) (HT._,_ [] (unionNM seed (fromListNM (map (λ k → HT._,_ (regName k) (MkBind k (RegE (flagReg k)))) (blockFlags cfg b))))) (bStmts b))

propGo-origin : ∀ cfg entry seeds preds ends bs b′ → In b′ (propGo cfg entry seeds preds ends bs) → Origin bs b′
propGo-origin cfg entry seeds preds ends (b ∷ rest) _  in-here      = b , in-here , blk-sub cfg (seedOf entry seeds ends (bStart b) (nubI [] (findWithDefaultM [] (bStart b) preds))) b
propGo-origin cfg entry seeds preds ends (b ∷ rest) b′ (in-there i) = there-o {b′ = b′} (propGo-origin cfg entry seeds preds _ rest b′ i)

origin-tgt : ∀ entry bs bs′ → (∀ b′ → In b′ bs′ → Origin bs b′) → TargetsIn entry bs bs′
origin-tgt entry bs bs′ o x (b′ , i , j) = inj₂ (proj₁ (o b′ i) , proj₁ (proj₂ (o b′ i)) , proj₂ (proj₂ (o b′ i)) x j)

all-tgt : ∀ cfg entry seeds bs → TargetsIn entry bs (propagateAll cfg entry seeds bs)
all-tgt cfg entry seeds bs = origin-tgt entry bs _ (λ b′ i → propGo-origin cfg entry seeds _ _ bs b′ i)

okP : PropCfg → Integer → AddrMap PEnv → List Block → Bool
okP cfg entry seeds bs = widthsOK cfg bs && modesOK cfg (assigned cfg bs) entry bs seeds && all (cleanOut cfg (assigned cfg bs)) (propagateAll cfg entry seeds bs)

tgt-if : ∀ (c : Bool) entry bs (A B : List Block) → TargetsIn entry bs A → TargetsIn entry bs B → TargetsIn entry bs (if c then A else B)
tgt-if True  entry bs A B ta tb = ta
tgt-if False entry bs A B ta tb = tb

checked-tgt : ∀ cfg entry seeds bs → TargetsIn entry bs (propagateChecked cfg entry seeds bs)
checked-tgt cfg entry seeds bs = tgt-if (okP cfg entry seeds bs) entry bs (propagateAll cfg entry seeds bs) bs (all-tgt cfg entry seeds bs) (tgt-refl entry bs)

prop-tgt : ∀ pc seedsOf f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (propOf pc seedsOf f))
prop-tgt pc seedsOf f =
  tgt-if (okP pc (fEntry f) (seedsOf f) (fBlocks f)) (fEntry f) (fBlocks f)
         (propagateAll pc (fEntry f) (seedsOf f) (fBlocks f)) (propagateChecked (modesReal pc) (fEntry f) (seedsOf f) (fBlocks f)) (all-tgt pc (fEntry f) (seedsOf f) (fBlocks f)) (checked-tgt (modesReal pc) (fEntry f) (seedsOf f) (fBlocks f))

-- ---------------------------------------------------------------------------
-- Propagation's premises of the configuration (PropLink's, Fun's), and of
-- each function's code.

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP progQ : List Func) (pc : PropCfg)
         (selfPart : SelfPart cfg) (spAll : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
         (FO : FloatsOK cfg F) where
  private
    Fresh : String → Set
    Fresh = Rels.Fresh cfg pc F (RFof 0)
    NF : String → Set
    NF n = Fresh n → HPr.⊥

  record PropPrem : Set where
    field
      flags    : List String
      flagsAll : ∀ k → keptFlag pc k ≡ True → In k flags
      freshOwn : ∀ n m → Fresh m → n ∈N lcOverlaps cfg m → n ≡ m
      flagInj  : ∀ a b → keptFlag pc a ≡ True → Anamorph.Flow.Prop.flagVar a ≡ Anamorph.Flow.Prop.flagVar b → a ≡ b
      flagFit  : ∀ t k q → pcRegAt pc k ≡ HM.Just q → RegFile.Fits (RFof t) (MkReg (Anamorph.Flow.Prop.flagVar k) (regW q))
      spNF     : NF (regName (pSp P))
      linkNF   : ∀ l → pLink P ≡ HM.Just l → NF (regName l)
      modesNF  : ∀ r v → In (r HT., v) (pModes P) → NF (regName r)
      allNF    : ∀ n → n ∈N lcAll cfg → NF n
      pm       : pcMachine pc ≡ lcMachine cfg
      LK       : Links cfg pc
      LK′      : Links cfg (modesReal pc)
      FK0      : ∀ t → Copy.FreshOK cfg pc F (RFof t) (Prog.callsAt cfg F RFof P E progP 0 t)
      FK0′     : ∀ t → Copy.FreshOK cfg (modesReal pc) F (RFof t) (Prog.callsAt cfg F RFof P E progP 0 t)
      n-reg    : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n
      n-rnf    : ∀ n r → pcRegAt pc n ≡ HM.Just r → NF n
      n-rnr    : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg pc F (RFof 0) n
      clobEq   : ∀ c → pcClobbers pc c ≡ lcClobbers cfg c
      clobNF   : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → NF m
      virtClob : ∀ c x m → elem x (lcClobbers cfg c) ≡ True → m ∈N lcOverlaps cfg x → pcVirtual pc m ≡ True → Prog.clobB cfg F RFof P E progP c m ≡ True
      spNVq    : pcVirtual pc (regName (pSp P)) ≡ False
      sp0NVq   : pcVirtual pc sp0Name ≡ False
      sigsNV   : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → (pcVirtual pc (regName p) ≡ False) × NF (regName p)
      modesAt  : ∀ n v r → NM.In (n HT., v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r → In (r HT., mod2 (bits (regW r)) v) (pModes P)
      pvirt    : ∀ n → pVirtual P n ≡ False → pcVirtual pc n ≡ False

  module PropStage (pp : PropPrem) where
    open PropPrem pp
    module L = PropLink cfg F RFof P E progP progQ pc selfPart flags flagsAll freshOwn flagInj flagFit spNF linkNF modesNF allNF spAll spNV
    module Fn = L.Fun FO pm LK LK′ FK0 FK0′ n-reg n-rnf n-rnr clobEq clobNF virtClob spNVq sp0NVq sigsNV modesAt pvirt

    -- each function's code checked, its returns real registers
    FnsOK : Set
    FnsOK = ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → Fn.FnOK (fBlocks f) × Fn.RetsOK (fRets f)

    propPass : ∀ (seedsOf : Func → AddrMap PEnv) → progQ ≡ map (propOf pc seedsOf) progP → FnsOK
             → (∀ {n tv f σ e a σ1} → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f
                → Graph.Runs cfg F (RFof tv) (Prog.callsAt cfg F RFof P E progP n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
                → ∀ m → elem m (fRets f) ≡ True → elem m (Prog.bodyRets cfg F RFof P E progP a) ≡ True)
             → ∀ (G : Good) (B : Back) → (∀ c n → B c n ≡ True → Clob.clobB cfg c n ≡ True) → (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs
                              → Prog.OkAt cfg F RFof P E progP k (regs σ) × (∀ r → NM.In r args → NF (regName r)))
             → Pass G B _ _ _ _
    propPass seedsOf pe fns ts G B hB g = Fn.Whole.asPass seedsOf pe fns (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) G B hB g
