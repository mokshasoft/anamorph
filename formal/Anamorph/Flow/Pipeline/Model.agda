-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline theorem over the model's files:
-- each function's register file the one the rows give
-- (Model.RegFile's `Proved.regFile`, its widths the function's table), in
-- the machine's model and in the flat one (separation's output), so the
-- theorem's laws of the files are theorems: that a state of the machine's
-- file is one of the flat file's (`okOF`), mixing two states (`okMixF`), a
-- flat write changing its own name alone (`wFrameF`), a call's writes in
-- the flat file reaching what it lists (`touchF`, `listedF`), every name a
-- part of itself (`selfPartO`, `selfPartF`); and the floats the
-- simplifier's (Flow.Floats). What is left of them is of
-- the configurations: their views are the rows' (liveCfgA makes them so),
-- the flat one's machine registers the machine's.
module Anamorph.Flow.Pipeline.Model where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Anamorph.IR.Typing using (bits)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (lcAll; lcClobbers; lcMachine; lcOverlaps; lcParts; lcRegAt; lcSplit; LiveCfg; Sigs)
open import Anamorph.Flow.Floats using (guardI; floatsOf; floats-ok)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Model using (Rows; overlapsOf; partsOf; splitOf; rowsOk; keepOne; without; apart; meets; clobbersOf; convOwn; convKeeps)
open import Anamorph.Flow.Bits.Flat using (module FlatFile)
open import Anamorph.Flow.Bits.Step using () renaming (Flat to FlatRF)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Model.Conv using (module Selves; module Flat; flat-of)
open import Anamorph.Flow.Sem using (RegFile; module RegFile; Name; Floats; mach)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Pipeline using (MidCfg; mcLiveR; mcLiveF; mcFold)
open import Anamorph.Flow.Fold using (fcLive)
open import Anamorph.Flow.Sep using (SepCfg)
open import Anamorph.Prim.Names using (NameSet)
open import Anamorph.Flow.Sem.CfgTr using (Names)
open import Anamorph.Flow.Webs using (WebCfg)
open import Anamorph.Flow.Prop using (PropCfg) renaming (Env to PEnv)
open import Anamorph.Flow.Pipeline.Sound using (module MidReal)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; flatOf; res-regs; progFn; midCfgOf; names-prog; fnSigs; mdRows; mdRegAt; mdMach; mdKept; mdSave; mdRegs; mdMachine; fnAll)
open import Anamorph.Prim.Names using (memberN; AddrMap)
open import Anamorph.Prim.Names.Laws using (eqS)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- Booleans

-- What a call clobbers: a caller-save register or a machine register.
in-keep : ∀ (b : Bool) (x : String) r m → In m (keepOne b x r) → In m (x ∷ r)
in-keep True  x r m i = i
in-keep False x r m i = in-there i

in-cons : ∀ {m n : String} {ns r} → (In m r → In m ns) → In m (n ∷ r) → In m (n ∷ ns)
in-cons f in-here      = in-here
in-cons f (in-there i) = in-there (f i)

in-without : ∀ ks ns m → In m (without ks ns) → In m ns
in-without ks (n ∷ ns) m i = in-cons (in-without ks ns m) (in-keep (not (elem n ks)) n (without ks ns) m i)

in-apart : ∀ rs kept ns m → In m (apart rs kept ns) → In m ns
in-apart rs kept (n ∷ ns) m i = in-cons (in-apart rs kept ns m) (in-keep (not (meets rs kept n)) n (apart rs kept ns) m i)

in-clob : ∀ rs kept save regs (o : Bool) ks m → In m (clobbersOf rs kept save regs o ks) → In m save ⊎ In m regs
in-clob rs kept save regs False ks m i = inj₁ (in-without ks save m i)
in-clob rs kept save regs True  ks m i = inj₂ (in-apart rs kept regs m (in-without ks (apart rs kept regs) m i))

or-case : ∀ (a b : Bool) → (a || b) ≡ True → (a ≡ True) ⊎ (b ≡ True)
or-case True  b h = inj₁ refl
or-case False b h = inj₂ h

or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
or-r True  h = refl
or-r False h = h

or-F : ∀ {b : Bool} → (b || False) ≡ True → b ≡ True
or-F {True} h = refl

mem1-b : ∀ m n (b : Bool) → (m == n) ≡ b → (b || False) ≡ True → m ≡ n
mem1-b m n True  e h = eqS m n e

-- (a name among one: that one)
mem1 : ∀ m n → memberN m (n ∷ []) ≡ True → m ≡ n
mem1 m n h = mem1-b m n (m == n) refl h

-- ---------------------------------------------------------------------------
-- The files, and their laws

module Files (cfgO cfgF : LiveCfg) (rowsO : Rows) (Wof : ℕ → String → Maybe ℕ)
  (rokO   : rowsOk (lcRegAt cfgO) rowsO ≡ True)
  (splitO : ∀ n → lcSplit cfgO n ≡ splitOf rowsO (lcRegAt cfgO) n)
  (partsO : ∀ n → lcParts cfgO n ≡ partsOf rowsO n)
  (ovO    : ∀ n → lcOverlaps cfgO n ≡ overlapsOf rowsO n)
  (splitF : ∀ n → lcSplit cfgF n ≡ splitOf [] (lcRegAt cfgF) n)
  (partsF : ∀ n → lcParts cfgF n ≡ partsOf [] n)
  (ovF    : ∀ n → lcOverlaps cfgF n ≡ overlapsOf [] n)
  (regAtOF : ∀ n → lcRegAt cfgF n ≡ lcRegAt cfgO n) where

  RFo : ℕ → RegFile cfgO
  RFo k = ModelRF.Proved.regFile cfgO rowsO (Wof k) rokO splitO partsO ovO

  RFf : ℕ → RegFile cfgF
  RFf k = ModelRF.Proved.regFile cfgF [] (Wof k) refl splitF partsF ovF

  -- a name of the flat file overlaps itself alone
  flatF : ∀ k → FlatRF cfgF (RFf k)
  flatF k = FlatFile.flat cfgF (Wof k) refl splitF partsF ovF

  selfPartO : SelfPart cfgO
  selfPartO = Selves.self-part cfgO rowsO partsO

  selfPartF : SelfPart cfgF
  selfPartF = Selves.self-part cfgF [] partsF

  -- a name's width, the same in both files: the machine's, else the table's
  wOf-same : ∀ k (m : HM.Maybe Reg) x → ModelRF.wOf cfgF [] (Wof k) m x ≡ ModelRF.wOf cfgO rowsO (Wof k) m x
  wOf-same k HM.Nothing  x = refl
  wOf-same k (HM.Just q) x = refl

  nameW-eq : ∀ k n → ModelRF.nameW cfgF [] (Wof k) n ≡ ModelRF.nameW cfgO rowsO (Wof k) n
  nameW-eq k n = trans (wOf-same k (lcRegAt cfgF n) (Wof k n)) (cong (λ m → ModelRF.wOf cfgO rowsO (Wof k) m (Wof k n)) (regAtOF n))

  -- a state of the machine's file is one of the flat file's (which has no parts)
  okOF : ∀ k ρ → RegFile.Ok (RFo k) ρ → RegFile.Ok (RFf k) ρ
  okOF k ρ o = record
    { ok-range = λ n w h → ModelRF.ok-range o n w (trans (sym (nameW-eq k n)) h)
    ; ok-part  = λ n w o′ () }

  -- two states of the flat file, mixed by any names: one (each name overlaps itself alone)
  okMixF : ∀ k (S : Name → Bool) ρ₁ ρ₂ → RegFile.Ok (RFf k) ρ₁ → RegFile.Ok (RFf k) ρ₂ → RegFile.Ok (RFf k) (λ m → DB.if S m then ρ₁ m else ρ₂ m)
  okMixF k S ρ₁ ρ₂ o₁ o₂ =
    ModelRF.ok-mix cfgF [] (Wof k) ovF S ρ₁ ρ₂ (λ n m h → cong S (sym (mem1 m n (subst (λ l → memberN m l ≡ True) (ovF n) h)))) o₁ o₂

  wFrameF : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFf k) r v ρ n ≡ ρ n
  wFrameF k r v ρ n ne = ModelRF.flat-frame cfgF [] (Wof k) refl r v ρ n ne

  touchF : ∀ c n → Clob.touchB cfgF c n ≡ True → elem n (lcClobbers cfgF c) ≡ True
  touchF c n h = Flat.flat-touch cfgF (flat-of cfgF ovF) c n h

  -- in the flat file a name is part of a register only if it is it
  pa-cons : ∀ n r rs → (elem n (lcParts cfgF r) ≡ True) ⊎ (Clob.partOfAny cfgF n rs ≡ True) → (Clob.partOfAny cfgF n rs ≡ True → elem n rs ≡ True)
          → elem n (r ∷ rs) ≡ True
  pa-cons n r rs (inj₁ e) ih = cong (λ z → z || elem n rs) (or-F (subst (λ (l : List String) → elem n l ≡ True) (partsF r) e))
  pa-cons n r rs (inj₂ e) ih = or-r (n == r) (ih e)

  part-any : ∀ n rs → Clob.partOfAny cfgF n rs ≡ True → elem n rs ≡ True
  part-any n (r ∷ rs) h = pa-cons n r rs (or-case (elem n (lcParts cfgF r)) (Clob.partOfAny cfgF n rs) h) (part-any n rs)

  -- a machine register, clobbered, at its name's width
  fit-m : ∀ k (mq : HM.Maybe Reg) x q → mq ≡ HM.Just q → ModelRF.wOf cfgF [] (Wof k) mq x ≡ just (bits (HM.maybe W64 regW mq))
  fit-m k (HM.Just q) x .q refl = refl

  clobFit : ∀ k m q → lcRegAt cfgF m ≡ HM.Just q → RegFile.Fits (RFf k) (MkReg m (HM.maybe W64 regW (lcRegAt cfgF m)))
  clobFit k m q e = fit-m k (lcRegAt cfgF m) (Wof k m) q e

  listed-or : ∀ c n → (elem n (lcClobbers cfgF c) ≡ True) ⊎ (Clob.partOfAny cfgF n (lcClobbers cfgF c) ≡ True) → elem n (lcClobbers cfgF c) ≡ True
  listed-or c n (inj₁ e) = e
  listed-or c n (inj₂ e) = part-any n (lcClobbers cfgF c) e

  listedF : ∀ c n → Clob.clobB cfgF c n ≡ True → elem n (lcClobbers cfgF c) ≡ True
  listedF c n h = listed-or c n (or-case (elem n (lcClobbers cfgF c)) (Clob.partOfAny cfgF n (lcClobbers cfgF c)) h)

-- ---------------------------------------------------------------------------
-- The pipeline theorem of the code that runs (Pipeline.Sound's MidReal)
-- over these files: their laws given, the rest of its premises those of
-- the configurations (allSub; clobOF and clobFitF given by both
-- configurations' clobbers being clobbersOf of the machine's rows) and of
-- the passes.

module MidModel (P : Proto)
  -- the memory's cell (its bits less one; 7, 15 on the C28x)
  (cp : ℕ) (E : Env cp)
  (cfgO cfgF : LiveCfg) (rowsO : Rows) (Wof : ℕ → String → Maybe ℕ)
  (rokO   : rowsOk (lcRegAt cfgO) rowsO ≡ True)
  (splitO : ∀ n → lcSplit cfgO n ≡ splitOf rowsO (lcRegAt cfgO) n)
  (partsO : ∀ n → lcParts cfgO n ≡ partsOf rowsO n)
  (ovO    : ∀ n → lcOverlaps cfgO n ≡ overlapsOf rowsO n)
  (splitF : ∀ n → lcSplit cfgF n ≡ splitOf [] (lcRegAt cfgF) n)
  (partsF : ∀ n → lcParts cfgF n ≡ partsOf [] n)
  (ovF    : ∀ n → lcOverlaps cfgF n ≡ overlapsOf [] n)
  (regAtOF : ∀ n → lcRegAt cfgF n ≡ lcRegAt cfgO n)
  -- the floats: the simplifier's machine's, the guarded one (Flow.Floats),
  -- given the float laws
  (m : MachineI) (mO : lcMachine cfgO ≡ guardI m) (mF : lcMachine cfgF ≡ guardI m)
  (flaws : ∀ σ → FloatLaws (mach (floatsOf cp (guardI m)) σ))
  (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  (wcAt : Integer → List Block → WebCfg) (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer))
  (progLift : List Func) (pc : PropCfg) (seedsOf : Func → AddrMap PEnv) (sigs : Sigs)
  (spMachO : regName (pSp P) ∈N lcAll cfgO) (spMachF : regName (pSp P) ∈N lcAll cfgF)
  (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (raO : ResRegsOf cfgO) (raF : ResRegsOf cfgF) where
  open Files cfgO cfgF rowsO Wof rokO splitO partsO ovO splitF partsF ovF regAtOF public

  F : Floats cp
  F = floatsOf cp (guardI m)

  FOo : FloatsOK cfgO F
  FOo = floats-ok cfgO cp m mO flaws

  FOf : FloatsOK cfgF F
  FOf = floats-ok cfgF cp m mF flaws

  module M = MidReal F P E cfgO cfgF RFo RFf FOo FOf mcAt L lookAt pickAt wcAt bcAt kAt progLift pc seedsOf sigs
                     spMachO spMachF spNV raO raF selfPartO selfPartF

  -- What a call clobbers, of both configurations Model's clobbersOf of the
  -- machine's rows (core: viewMach, which flatModel keeps; test/Regs.hs,
  -- clobOF): machine registers, of the caller-save and the machine's.
  module ClobOf (mrows : Rows) (kept save regs : List String)
              (clobO : ∀ c → lcClobbers cfgO c ≡ clobbersOf mrows kept save regs (convOwn c) (convKeeps c))
              (clobF : ∀ c → lcClobbers cfgF c ≡ clobbersOf mrows kept save regs (convOwn c) (convKeeps c))
              (machS : ∀ m → In m save → Σ Reg (λ q → lcRegAt cfgF m ≡ HM.Just q))
              (machR : ∀ m → In m regs → Σ Reg (λ q → lcRegAt cfgF m ≡ HM.Just q)) where

    clobOF : ∀ c → lcClobbers cfgO c ≡ lcClobbers cfgF c
    clobOF c = trans (clobO c) (sym (clobF c))

    clobMach : ∀ c m → In m (lcClobbers cfgF c) → Σ Reg (λ q → lcRegAt cfgF m ≡ HM.Just q)
    clobMach c m i = [ machS m , machR m ] (in-clob mrows kept save regs (convOwn c) (convKeeps c) m (subst (In m) (clobF c) i))

    clobFitF : ∀ k c m → In m (lcClobbers cfgF c) → RegFile.Fits (RFf k) (MkReg m (HM.maybe W64 regW (lcRegAt cfgF m)))
    clobFitF k c m i = clobFit k m (proj₁ (clobMach c m i)) (proj₂ (clobMach c m i))

  -- what is left of the files' premises: of the configurations
  module Thm (allSub : ∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO)
             (mrows : Rows) (kept save regs : List String)
             (clobO : ∀ c → lcClobbers cfgO c ≡ clobbersOf mrows kept save regs (convOwn c) (convKeeps c))
             (clobF : ∀ c → lcClobbers cfgF c ≡ clobbersOf mrows kept save regs (convOwn c) (convKeeps c))
             (machS : ∀ m → In m save → Σ Reg (λ q → lcRegAt cfgF m ≡ HM.Just q))
             (machR : ∀ m → In m regs → Σ Reg (λ q → lcRegAt cfgF m ≡ HM.Just q)) =
    M.Files okOF okMixF allSub (ClobOf.clobOF mrows kept save regs clobO clobF machS machR) listedF touchF
            (ClobOf.clobFitF mrows kept save regs clobO clobF machS machR) wFrameF touchF flatF

-- ---------------------------------------------------------------------------
-- The two configurations of the model (Model.Cfg, as the code makes them:
-- the machine's rows before storage, none after it): what MidModel asks of
-- them as configurations, from what they are. (A theorem of its own, of
-- few parameters: MidModel is applied to these as a function, not copied
-- with them; a copy of the pipeline's theorem with terms in place of its
-- configuration facts does not end in 4.6 GB.)

module OfModel (md : ModelCfg) (pO pF : FnCfg) (cfgO cfgF : LiveCfg)
  (eO : cfgO ≡ liveCfgOf md pO) (eF : cfgF ≡ liveCfgOf (flatOf md) pF) where

  atO : ∀ {A : Set} (f : LiveCfg → A) → f cfgO ≡ f (liveCfgOf md pO)
  atO f = cong f eO

  atF : ∀ {A : Set} (f : LiveCfg → A) → f cfgF ≡ f (liveCfgOf (flatOf md) pF)
  atF f = cong f eF

  regAtO : lcRegAt cfgO ≡ mdRegAt md
  regAtO = atO lcRegAt

  regAtF : lcRegAt cfgF ≡ mdRegAt md
  regAtF = atF lcRegAt

  rokO : rowsOk (mdRegAt md) (mdRows md) ≡ True → rowsOk (lcRegAt cfgO) (mdRows md) ≡ True
  rokO h = trans (cong (λ r → rowsOk r (mdRows md)) regAtO) h

  splitO : ∀ n → lcSplit cfgO n ≡ splitOf (mdRows md) (lcRegAt cfgO) n
  splitO n = trans (atO (λ c → lcSplit c n)) (cong (λ r → splitOf (mdRows md) r n) (sym regAtO))

  partsO : ∀ n → lcParts cfgO n ≡ partsOf (mdRows md) n
  partsO n = atO (λ c → lcParts c n)

  ovO : ∀ n → lcOverlaps cfgO n ≡ overlapsOf (mdRows md) n
  ovO n = atO (λ c → lcOverlaps c n)

  splitF : ∀ n → lcSplit cfgF n ≡ splitOf [] (lcRegAt cfgF) n
  splitF n = trans (atF (λ c → lcSplit c n)) (cong (λ r → splitOf [] r n) (sym regAtF))

  partsF : ∀ n → lcParts cfgF n ≡ partsOf [] n
  partsF n = atF (λ c → lcParts c n)

  ovF : ∀ n → lcOverlaps cfgF n ≡ overlapsOf [] n
  ovF n = atF (λ c → lcOverlaps c n)

  regAtOF : ∀ n → lcRegAt cfgF n ≡ lcRegAt cfgO n
  regAtOF n = trans (cong (λ r → r n) regAtF) (cong (λ r → r n) (sym regAtO))

  mO : ∀ m → mdMachine md ≡ guardI m → lcMachine cfgO ≡ guardI m
  mO m h = trans (atO lcMachine) h

  mF : ∀ m → mdMachine md ≡ guardI m → lcMachine cfgF ≡ guardI m
  mF m h = trans (atF lcMachine) h

  spO : ∀ n → n ∈N fnAll pO → n ∈N lcAll cfgO
  spO n h = subst (λ c → n ∈N lcAll c) (sym eO) h

  spF : ∀ n → n ∈N fnAll pF → n ∈N lcAll cfgF
  spF n h = subst (λ c → n ∈N lcAll c) (sym eF) h

  allSub : (∀ n → n ∈N fnAll pF → n ∈N fnAll pO) → ∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO
  allSub a n h = spO n (a n (subst (λ c → n ∈N lcAll c) eF h))

  -- what a call clobbers: Model's clobbersOf of the machine's rows, in both
  clobO : ∀ c → lcClobbers cfgO c ≡ clobbersOf (mdMach md) (mdKept md) (mdSave md) (mdRegs md) (convOwn c) (convKeeps c)
  clobO c = atO (λ x → lcClobbers x c)

  clobF : ∀ c → lcClobbers cfgF c ≡ clobbersOf (mdMach md) (mdKept md) (mdSave md) (mdRegs md) (convOwn c) (convKeeps c)
  clobF c = atF (λ x → lcClobbers x c)

  machF : (∀ n → In n (mdSave md) ⊎ In n (mdRegs md) → Σ Reg (λ q → mdRegAt md n ≡ HM.Just q))
       → ∀ n → In n (mdSave md) ⊎ In n (mdRegs md) → Σ Reg (λ q → lcRegAt cfgF n ≡ HM.Just q)
  machF h n i = subst (λ r → Σ Reg (λ q → r n ≡ HM.Just q)) (sym regAtF) (h n i)

  -- a call's results the machine's registers (Model.Cfg: by the making)
  raO : ResRegsOf cfgO
  raO = subst ResRegsOf (sym eO) (res-regs md pO)

  raF : ResRegsOf cfgF
  raF = subst ResRegsOf (sym eF) (res-regs (flatOf md) pF)

  -- Each configuration of the pipeline the code makes of the model
  -- (Model.Cfg's progFn, midCfgOf: Disasm.Decompile) is named as these
  -- (the passes' Names premises), the semantics' having the program's
  -- signatures and unknown code reading no more than the model's names.
  module OfProg (base : NameSet) (sg : Sigs)
              (sO : fnSigs pO ≡ sg) (aO : ∀ n → n ∈N fnAll pO → n ∈N base)
              (sF : fnSigs pF ≡ sg) (aF : ∀ n → n ∈N fnAll pF → n ∈N base) where

    namesO : ∀ q → Names cfgO (liveCfgOf md (progFn base sg q))
    namesO q = subst (λ c → Names c (liveCfgOf md (progFn base sg q))) (sym eO) (names-prog md base sg pO q sO aO)

    namesF : ∀ q → Names cfgF (liveCfgOf (flatOf md) (progFn base sg q))
    namesF q = subst (λ c → Names c (liveCfgOf (flatOf md) (progFn base sg q))) (sym eF) (names-prog (flatOf md) base sg pF q sF aF)

    -- the bound pass's (preVersion's) configuration
    namesB : (bcAt : Integer → List Block → LiveCfg) (pB : Integer → List Block → FnCfg)
           → (∀ e bs → bcAt e bs ≡ liveCfgOf md (progFn base sg (pB e bs))) → ∀ e bs → Names cfgO (bcAt e bs)
    namesB bcAt pB eB e bs = subst (Names cfgO) (sym (eB e bs)) (namesO (pB e bs))

    -- the pipeline's: the machine's, the variables', foldTemps's liveness
    module Mid (mcAt : Integer → MidCfg) (pR : Integer → FnCfg) (sep : Integer → SepCfg) (pFs : Integer → List Block → FnCfg)
               (virt : String → Bool) (inOrd : Expr → List (List Expr) → Bool)
               (eM : ∀ e → mcAt e ≡ midCfgOf md base sg (pR e) (sep e) (pFs e) virt inOrd) where

      namesR : ∀ e → Names cfgO (mcLiveR (mcAt e))
      namesR e = subst (λ m → Names cfgO (mcLiveR m)) (sym (eM e)) (namesO (pR e))

      namesL : ∀ e bs → Names cfgF (mcLiveF (mcAt e) bs)
      namesL e bs = subst (λ m → Names cfgF (mcLiveF m bs)) (sym (eM e)) (namesF (pFs e bs))

      namesFold : ∀ e bs → Names cfgF (fcLive (mcFold (mcAt e) bs))
      namesFold e bs = subst (λ m → Names cfgF (fcLive (mcFold m bs))) (sym (eM e)) (namesF (pFs e bs))
