-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's link, its premises of names (plan 0.16 §3): of a
-- configuration the register model's (cfg ≡ liveCfgOf md p, as
-- Pipeline/Model's OfModel), where the extracted check passes
-- (progSlotsOk: no name of ns a slot's, no region of (1) named as one of
-- ns, ns the model's names and the convention's registers), the link's
-- premises of the regions' names are theorems: ovR, ovV, sigNV, sigNS,
-- pfresh, spNS, lkNS, mdNS, retNV, selfPart, slotNC, clobNV, slotSelf.
-- Left: the signatures' parameters, the convention's registers and each
-- function's results (but slots) among ns (sigIn, protoIn, retIn).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Names (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; elem; filter; List; []; _∷_; _++_; Integer; String; Maybe; Just; Nothing; maybe; fst; snd; _==_; if_then_else_; iEqList; iEqChar; iFoldableList)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Empty using (⊥; ⊥-elim)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM; memberN)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; eqS; eqS-refl; ∈-here; ||-T)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcParts; lcClobbers; lcSigs)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Model using (Rows; rowNames; overlapsOf; partsOf; viewOf; viewParts; clobbersOf; without; keepOne; convOwn; convKeeps) renaming (apart to apartM)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames; mdRows; mdSave; mdRegs; mdMach; mdKept)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (all-in)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp; nt-F)
open import Anamorph.Flow.Live using (lcOverlaps)

-- ---------------------------------------------------------------------------
-- Lists of names

nF : ∀ (b : Bool) → (b ≡ True → ⊥) → b ≡ False
nF True  h = ⊥-elim (h refl)
nF False h = refl

tf : True ≡ False → ⊥
tf ()

in-app-l : ∀ {A : Set} {y : A} (xs ys : List A) → In y xs → In y (xs ++ ys)
in-app-l (x ∷ xs) ys in-here      = in-here
in-app-l (x ∷ xs) ys (in-there i) = in-there (in-app-l xs ys i)

in-app-r : ∀ {A : Set} {y : A} (xs ys : List A) → In y ys → In y (xs ++ ys)
in-app-r []       ys i = i
in-app-r (x ∷ xs) ys i = in-there (in-app-r xs ys i)

in-there⊎ : ∀ {A : Set} {y x : A} {xs ys : List A} → In y xs ⊎ In y ys → In y (x ∷ xs) ⊎ In y ys
in-there⊎ (inj₁ j) = inj₁ (in-there j)
in-there⊎ (inj₂ j) = inj₂ j

in-app : ∀ {A : Set} {y : A} (xs ys : List A) → In y (xs ++ ys) → In y xs ⊎ In y ys
in-app []       ys i            = inj₂ i
in-app (x ∷ xs) ys in-here      = inj₁ in-here
in-app (x ∷ xs) ys (in-there i) = in-there⊎ (in-app xs ys i)

-- a name among a list, as elem says
el2 : ∀ (m x : String) (xs : List String) → (m == x) ≡ True ⊎ elem m xs ≡ True → (elem m xs ≡ True → In m xs) → In m (x ∷ xs)
el2 m x xs (inj₁ e) k = subst (λ z → In m (z ∷ xs)) (eqS m x e) in-here
el2 m x xs (inj₂ e) k = in-there (k e)

elem→In : ∀ (m : String) (xs : List String) → elem m xs ≡ True → In m xs
elem→In m (x ∷ xs) h = el2 m x xs (||-T {m == x} h) (elem→In m xs)

or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
or-r True  h = refl
or-r False h = h

In→elem : ∀ (y : String) (ys : List String) → In y ys → elem y ys ≡ True
In→elem y (z ∷ ys) in-here      = subst (λ b → (b || elem y ys) ≡ True) (sym (eqS-refl y)) refl
In→elem y (z ∷ ys) (in-there i) = or-r (y == z) (In→elem y ys i)

-- not among it: elem False
notIn : ∀ (m : String) (xs : List String) → (In m xs → ⊥) → elem m xs ≡ False
notIn m xs h = nF (elem m xs) (λ e → h (elem→In m xs e))

-- a filter's member: of the list, and passing
fl2 : ∀ {A : Set} (p : A → Bool) (x : A) (xs : List A) {y : A} (b : Bool) → p x ≡ b
    → In y (if b then x ∷ filter p xs else filter p xs) → (In y (filter p xs) → In y xs × p y ≡ True) → In y (x ∷ xs) × p y ≡ True
fl2 p x xs True  e in-here      k = in-here , e
fl2 p x xs True  e (in-there i) k = in-there (proj₁ (k i)) , proj₂ (k i)
fl2 p x xs False e i            k = in-there (proj₁ (k i)) , proj₂ (k i)

in-filter : ∀ {A : Set} (p : A → Bool) (xs : List A) {y : A} → In y (filter p xs) → In y xs × p y ≡ True
in-filter p (x ∷ xs) i = fl2 p x xs (p x) refl i (in-filter p xs)

-- ---------------------------------------------------------------------------
-- The rows' views: of their names

ViewP : Rows → String → Maybe (List String HT.× List String) → Set
ViewP rs n v = ∀ a b → v ≡ Just (a HT., b) → (∀ m → In m a → (m ≡ n) ⊎ In m (rowNames rs)) × (∀ m → In m b → In m (rowNames rs))

up : ∀ w ps rs {m} → In m (rowNames rs) → In m (rowNames ((w HT., ps) ∷ rs))
up w ps rs i = in-there (in-app-r ps (rowNames rs) i)

upv : ∀ w ps rs {m n : String} → (m ≡ n) ⊎ In m (rowNames rs) → (m ≡ n) ⊎ In m (rowNames ((w HT., ps) ∷ rs))
upv w ps rs (inj₁ q) = inj₁ q
upv w ps rs (inj₂ j) = inj₂ (up w ps rs j)

vstep : ∀ w ps rs n (b1 b2 : Bool) → ViewP rs n (viewOf rs n)
      → ViewP ((w HT., ps) ∷ rs) n (if b1 then Just (w ∷ ps HT., ps) else (if b2 then Just (n ∷ w ∷ [] HT., []) else viewOf rs n))
vstep w ps rs n True  b2    ih .(w ∷ ps) .ps refl =
  (λ m i → inj₂ (in-app-l (w ∷ ps) (rowNames rs) i)) , (λ m i → in-there (in-app-l ps (rowNames rs) i))
vstep w ps rs n False True  ih .(n ∷ w ∷ []) .[] refl =
  (λ { m in-here → inj₁ refl ; m (in-there in-here) → inj₂ in-here }) , (λ m ())
vstep w ps rs n False False ih a b e =
  (λ m i → upv w ps rs (proj₁ (ih a b e) m i)) , (λ m i → up w ps rs (proj₂ (ih a b e) m i))

vlem : ∀ rs n → ViewP rs n (viewOf rs n)
vlem []                n a b ()
vlem ((w HT., ps) ∷ rs) n = vstep w ps rs n (n == w) (elem n ps) (vlem rs n)

-- a name of no row: no view
vn2 : ∀ w ps rs n (b1 : Bool) → (n == w) ≡ b1 → (b2 : Bool) → elem n ps ≡ b2
    → (In n (rowNames ((w HT., ps) ∷ rs)) → ⊥) → viewOf rs n ≡ Nothing
    → (if b1 then Just (w ∷ ps HT., ps) else (if b2 then Just (n ∷ w ∷ [] HT., []) else viewOf rs n)) ≡ Nothing
vn2 w ps rs n True  e  b2    e2 h ih = ⊥-elim (h (subst (λ z → In z (rowNames ((w HT., ps) ∷ rs))) (sym (eqS n w e)) in-here))
vn2 w ps rs n False e1 True  e2 h ih = ⊥-elim (h (in-there (in-app-l ps (rowNames rs) (elem→In n ps e2))))
vn2 w ps rs n False e1 False e2 h ih = ih

vnone : ∀ rs n → (In n (rowNames rs) → ⊥) → viewOf rs n ≡ Nothing
vnone []                n h = refl
vnone ((w HT., ps) ∷ rs) n h = vn2 w ps rs n (n == w) refl (elem n ps) refl h (vnone rs n (λ i → h (up w ps rs i)))

-- a register's overlaps: itself, or names of the rows
ov2 : ∀ rs n m (v : Maybe (List String HT.× List String)) → ViewP rs n v → In m (maybe (n ∷ []) HT.fst v) → (m ≡ n) ⊎ In m (rowNames rs)
ov2 rs n m Nothing           P in-here = inj₁ refl
ov2 rs n m (Just (a HT., b)) P i       = proj₁ (P a b refl) m i

ov-sub : ∀ rs n m → In m (overlapsOf rs n) → (m ≡ n) ⊎ In m (rowNames rs)
ov-sub rs n m i = ov2 rs n m (viewOf rs n) (vlem rs n) i

pt2 : ∀ rs n m (v : Maybe (List String HT.× List String)) → ViewP rs n v → In m (maybe [] HT.snd v) → In m (rowNames rs)
pt2 rs n m (Just (a HT., b)) P i = proj₂ (P a b refl) m i

parts-sub : ∀ rs n m → In m (partsOf rs n) → (m ≡ n) ⊎ In m (rowNames rs)
parts-sub rs n m in-here      = inj₁ refl
parts-sub rs n m (in-there i) = inj₂ (pt2 rs n m (viewOf rs n) (vlem rs n) i)

-- of no row: overlapping itself alone
ov3 : ∀ (n m : String) (v : Maybe (List String HT.× List String)) → v ≡ Nothing → In m (maybe (n ∷ []) HT.fst v) → m ≡ n
ov3 n m Nothing refl in-here = refl

ov-none : ∀ rs n m → (In n (rowNames rs) → ⊥) → In m (overlapsOf rs n) → m ≡ n
ov-none rs n m h i = ov3 n m (viewOf rs n) (vnone rs n h) i

-- a call's clobbers: caller-save or machine registers
ko-sub : ∀ (b : Bool) x r {m : String} → In m (keepOne b x r) → (m ≡ x) ⊎ In m r
ko-sub True  x r in-here      = inj₁ refl
ko-sub True  x r (in-there i) = inj₂ i
ko-sub False x r i            = inj₂ i

mapR : ∀ {m x : String} {r s : List String} → (In m r → In m s) → (m ≡ x) ⊎ In m r → (m ≡ x) ⊎ In m s
mapR f (inj₁ q) = inj₁ q
mapR f (inj₂ j) = inj₂ (f j)

kc : ∀ {x m : String} {xs : List String} → (m ≡ x) ⊎ In m xs → In m (x ∷ xs)
kc (inj₁ refl) = in-here
kc (inj₂ i)    = in-there i

without-sub : ∀ ks ns {m} → In m (without ks ns) → In m ns
without-sub ks (n ∷ ns) i = kc (mapR (without-sub ks ns) (ko-sub (not (elem n ks)) n (without ks ns) i))

apart-sub : ∀ rs kept ns {m} → In m (apartM rs kept ns) → In m ns
apart-sub rs kept (n ∷ ns) i = kc (mapR (apart-sub rs kept ns) (ko-sub _ n (apartM rs kept ns) i))

clob-sub : ∀ mach kept save regs (o : Bool) ks {m} → In m (clobbersOf mach kept save regs o ks) → In m (save ++ regs)
clob-sub mach kept save regs False ks i = in-app-l save regs (without-sub ks save i)
clob-sub mach kept save regs True  ks i = in-app-r save regs (apart-sub mach kept regs (without-sub ks (apartM mach kept regs) i))

notT : ∀ {a : Bool} → not a ≡ True → a ≡ False
notT {False} h = refl

orFF : ∀ {a b : Bool} → a ≡ False → b ≡ False → (a || b) ≡ False
orFF refl refl = refl

-- ---------------------------------------------------------------------------
-- The premises

module SlotsNames (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String)
  -- the configuration the register model's, ns its names and others
  (md : ModelCfg) (p : FnCfg) (e : cfg ≡ liveCfgOf md p) (extra : List String) (ens : ns ≡ modelNames md ++ extra) where

  open SlotsComp cfg F RFof P pd E progP sc frOf push ns

  ovE : ∀ n → lcOverlaps cfg n ≡ overlapsOf (mdRows md) n
  ovE n = cong (λ c → lcOverlaps c n) e

  ptE : ∀ n → lcParts cfg n ≡ partsOf (mdRows md) n
  ptE n = cong (λ c → lcParts c n) e

  clE : ∀ c → lcClobbers cfg c ≡ clobbersOf (mdMach md) (mdKept md) (mdSave md) (mdRegs md) (convOwn c) (convKeeps c)
  clE c = cong (λ c′ → lcClobbers c′ c) e

  inRow : ∀ m → In m (rowNames (mdRows md)) → In m ns
  inRow m i = subst (In m) (sym ens) (in-app-l (modelNames md) extra (in-app-l (rowNames (mdRows md)) (mdSave md ++ mdRegs md) i))

  inSR : ∀ m → In m (mdSave md ++ mdRegs md) → In m ns
  inSR m i = subst (In m) (sym ens) (in-app-l (modelNames md) extra (in-app-r (rowNames (mdRows md)) (mdSave md ++ mdRegs md) i))

  -- a clobber of a call: one of ns
  inCl : ∀ c m → In m (lcClobbers cfg c) → In m ns
  inCl c m i = inSR m (clob-sub (mdMach md) (mdKept md) (mdSave md) (mdRegs md) (convOwn c) (convKeeps c) (subst (In m) (clE c) i))

  module OkN (ok : okP ≡ True) where
    open Ok ok
    open SlotsDefs cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C using (C1; case1; mb-just; ProtoNm; module PP)

    clean : ∀ n → In n ns → isSlot n ≡ False
    clean n i = notT (all-in (λ n′ → not (isSlot n′)) ns nsClean i)

    slotNot : ∀ n → isSlot n ≡ True → In n ns → ⊥
    slotNot n hs i = tf (trans (sym hs) (clean n i))

    fresh : ∀ tv r → case1 tv ≡ Just r → ∀ g → In g (HT.fst r) → In (rgName g) ns → ⊥
    fresh tv r e1 g gi i =
      nt-F (elem (rgName g) ns)
        (all-in (λ g′ → not (elem (rgName g′) ns)) (HT.fst r)
          (fresh1 tv r (proj₁ (mb-just (lookupM (+ tv) PP.byEntry) r e1)) e1 (proj₁ (proj₂ (mb-just (lookupM (+ tv) PP.byEntry) r e1)))) gi)
        (In→elem (rgName g) ns i)

    ovR : ∀ tv r → case1 tv ≡ Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x)
    ovR tv r e1 g x gi ne =
      notIn (rgName g) _ (λ i → [ (λ q → ne (sym q)) , (λ j → fresh tv r e1 g gi (inRow (rgName g) j)) ]
        (ov-sub (mdRows md) (regName x) (rgName g) (subst (In (rgName g)) (ovE (regName x)) i)))

    ovV : ∀ tv r → case1 tv ≡ Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g)
    ovV tv r e1 g m gi ne =
      notIn m _ (λ i → ne (ov-none (mdRows md) (rgName g) m (λ j → fresh tv r e1 g gi (inRow (rgName g) j)) (subst (In m) (ovE (rgName g)) i)))

    slotSelf : ∀ s n → isSlot s ≡ True → (n ≡ s → ⊥) → n ∉N lcOverlaps cfg s
    slotSelf s n hs ne = notIn n _ (λ i → ne (ov-none (mdRows md) s n (λ j → slotNot s hs (inRow s j)) (subst (In n) (ovE s) i)))

    selfPart : SelfPart cfg
    selfPart n = subst (λ l → memberN n l ≡ True) (sym (ptE n)) (∈-here n (viewParts (mdRows md) n))

    clobNV : ∀ tv r → case1 tv ≡ Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥
    clobNV tv r e1 g gi c m mi q = fresh tv r e1 g gi (subst (λ z → In z ns) q (inCl c m mi))

    sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ Just ps → In p (params ps) → isSlot (regName p) ≡ False
    sigNS t ps p′ _ pi = notT (proj₂ (in-filter (λ q → not (isSlot (regName q))) ps pi))

    -- what is left of the model: the signatures' parameters, the
    -- convention's registers and each function's results among ns
    module Left
      (sigIn   : ∀ t ps p → sigAt (lcSigs cfg) t ≡ Just ps → In p ps → isSlot (regName p) ≡ False → In (regName p) ns)
      (protoIn : ∀ n → ProtoNm n → In n ns)
      (retIn   : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ Just f → ∀ n → elem n (fRets f) ≡ True → isSlot n ≡ False → In n ns) where

      sigNV : ∀ tv r → case1 tv ≡ Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥)
      sigNV tv r e1 t ps p′ hs pi g gi q =
        fresh tv r e1 g gi (subst (λ z → In z ns) q (sigIn t ps p′ hs (proj₁ (in-filter (λ q′ → not (isSlot (regName q′))) ps pi)) (sigNS t ps p′ hs pi)))

      pfresh : ∀ tv r → case1 tv ≡ Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥
      pfresh tv r e1 g gi pn = fresh tv r e1 g gi (protoIn (rgName g) pn)

      spNS : isSlot (regName (pSp P)) ≡ False
      spNS = clean _ (protoIn _ (inj₁ refl))

      lkNS : ∀ l → pLink P ≡ Just l → isSlot (regName l) ≡ False
      lkNS l el = clean _ (protoIn _ (inj₂ (inj₁ (subst (λ z → HM.maybe ⊥ (λ l′ → regName l ≡ regName l′) z) (sym el) refl))))

      mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False
      mdNS m v i = clean _ (protoIn _ (inj₂ (inj₂ (m , v , i , refl))))

      retNV : ∀ tv r → case1 tv ≡ Just r → ∀ f → lookupM (+ tv) PP.byEntry ≡ Just f
            → ∀ n → HP.elem n (fRets f) ≡ True → isSlot n ≡ False → ∀ gr → In gr (HT.fst r) → n ≡ rgName gr → ⊥
      retNV tv r e1 f hf n en hn gr gi q = fresh tv r e1 gr gi (subst (λ z → In z ns) q (retIn tv f hf n en hn))

      -- a slot is clobbered by no call (no clobber is a slot, nor a part of one)
      partsNo : ∀ n → isSlot n ≡ True → ∀ cl → (∀ r → In r cl → In r ns) → PP.partOfAny n cl ≡ False
      partsNo n hs []       k = refl
      partsNo n hs (r ∷ cl) k =
        orFF (notIn n (lcParts cfg r) (λ i → [ (λ q → slotNot n hs (subst (λ z → In z ns) (sym q) (k r in-here))) , (λ j → slotNot n hs (inRow n j)) ]
               (parts-sub (mdRows md) r n (subst (In n) (ptE r) i))))
             (partsNo n hs cl (λ r′ j → k r′ (in-there j)))

      slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False
      slotNC c n hs = orFF (notIn n (lcClobbers cfg c) (λ i → slotNot n hs (inCl c n i))) (partsNo n hs (lcClobbers cfg c) (inCl c))
