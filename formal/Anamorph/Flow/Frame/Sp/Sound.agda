-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's first step is sound (Anamorph.Flow.Frame.Sp): where its
-- check holds, a run of the function from its entry, and the run of the
-- output from a state that agrees but for the stack pointer (and what
-- overlaps it) and has sp0 the stack pointer's value on entry, make the
-- same calls, each told its depth as one more argument, and end alike: the
-- registers but the stack pointer's the same, the memory the same, and the
-- input's stack pointer sp0 plus a known depth.
--
-- Premises, beyond those of the register file:
--
--  * a call, told its depth, does in the output what it does in the input
--    (where the stack pointer is sp0 plus that depth), and leaves sp0 and
--    the stack pointer as they were: `told`. And it keeps what its
--    convention does not clobber: `keeps`.
--  * the frame does not wrap around the address space: each address
--    sp0 + c the step reads through a widening is below 2^w, w the stack
--    pointer's width (`FrameIn`, for the offsets `spPoints` lists).
--  * the evaluator's float operations are the model's (FloatsOK), as for
--    the simplifier.
module Anamorph.Flow.Frame.Sp.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; _+_; _-_; _≤_; maybe; map)
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (fromMaybe; isJust)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
import Data.Bool.Base as DB
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; _<_; _≤_; _^_)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar; iLawfulEqInteger; iLawfulEqMaybe)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prim.List as HL

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Range using (<W-bits; widthOf-sound; range)
open import Anamorph.IR.EvalI using (MachineI; bitsI; mod2I; signedI)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; ltW-sound; simplifyT-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.Word using (mod2; modulus; add; sub; sext; trunc)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; widen; mod2-signed)
open import Anamorph.Word.Arith using () renaming (mod2-mod2 to mod2-idem)
open import Anamorph.Word.Ring using (addAdd; subSub)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (callVals-cong; storeAt-same)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Prop using (substWith; regsOf; mapStmtE)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; val; Wd; Ty; width-subst; subst-t; module Values)
open import Anamorph.Flow.Cases.Env using (module CEnv)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Sound.Base using (hj-inj; b-&&-l; b-&&-r; in-++l; in-++r; ||-F-l; ||-F-r) renaming (all-in to allB-in)
open import Anamorph.Prim.Names.Laws using (not-T)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Maps using (in-rev; lookup-in; lookup-keyed; lookup-keyed-just; fmapM)
import Anamorph.Prim.Names.NameMaps as NM
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Bound.Sound using (keys-trim)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.Flow.Sem.Eval using (eval-same)
open import Anamorph.Flow.Prop.Rel using (regs-in)
open import Anamorph.Flow.Prop.Block using (all-∈R)
open import Anamorph.Flow.Cases.Sound.Base using (all-in)
open import Anamorph.Prim.Names.NameMaps using (look-other; look-same; lookup-insert)
open import Anamorph.Flow.Frame.Sp
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-trans; sl-args; eval-len)
open import Anamorph.Flow.Sem.Params using (sl-call; sl-len; callRegs-snoc; callVals-snoc)
import Data.Bool.Base as DB
import Data.List.Base as L

-- ---------------------------------------------------------------------------
-- Words

-- A sum's value is that of its operands' values.
m+ : ∀ w (a b : ℤ) → mod2 w (a ℤ.+ + mod2 w b) ≡ mod2 w (a ℤ.+ b)
m+ w a b = trans (cong (λ z → mod2 w (a ℤ.+ + mod2 w z)) (sym (ℤP.+-identityʳ b)))
                 (trans (sym (addAdd w a b (+ 0)))
                        (trans (cong (λ z → mod2 w z) (ℤP.+-identityʳ (+ mod2 w (a ℤ.+ b))))
                               (mod2-idem w (a ℤ.+ b))))

m+′ : ∀ w (a b : ℤ) → mod2 w (+ mod2 w a ℤ.+ b) ≡ mod2 w (a ℤ.+ b)
m+′ w a b = trans (cong (mod2 w) (ℤP.+-comm (+ mod2 w a) b))
                  (trans (m+ w b a) (cong (mod2 w) (ℤP.+-comm b a)))

m- : ∀ w (a b : ℤ) → mod2 w (a ℤ.- + mod2 w b) ≡ mod2 w (a ℤ.- b)
m- w a b = trans (cong (λ z → mod2 w (a ℤ.- + mod2 w z)) (sym (ℤP.+-identityʳ b)))
                 (trans (sym (subSub w a b (+ 0)))
                        (trans (cong (λ z → mod2 w z) (ℤP.+-identityʳ (+ mod2 w (a ℤ.- b))))
                               (mod2-idem w (a ℤ.- b))))

-- ---------------------------------------------------------------------------
-- What the step's functions give, taken apart

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

const-inv : ∀ e {w k} → constOf e ≡ HM.Just (w HT., k) → e ≡ Const w k
const-inv (Const w k) refl = refl

data AddIs (o : BinOp) (c k r : ℤ) : Set where
  isAdd : o ≡ Add → r ≡ c ℤ.+ k → AddIs o c k r
  isSub : o ≡ Sub → r ≡ c ℤ.- k → AddIs o c k r

addConst-inv : ∀ o c k {r} → addConst o c k ≡ HM.Just r → AddIs o c k r
addConst-inv Add c k refl = isAdd refl refl
addConst-inv Sub c k refl = isSub refl refl

record AddK (o : BinOp) (ma : HM.Maybe ℤ) (mb : HM.Maybe (W HT.× ℤ)) (c : ℤ) : Set where
  constructor addk
  field
    ak-c  : ℤ
    ak-w  : W
    ak-k  : ℤ
    ak-a  : ma ≡ HM.Just ak-c
    ak-b  : mb ≡ HM.Just (ak-w HT., ak-k)
    ak-is : AddIs o ak-c (signedI (bitsI ak-w) ak-k) c

addK-inv : ∀ o ma mb {c} → addK o ma mb ≡ HM.Just c → AddK o ma mb c
addK-inv o (HM.Just ca) (HM.Just (w HT., k)) h = addk ca w k refl refl (addConst-inv o ca (signedI (bitsI w) k) h)

if-just : ∀ (b : Bool) {c : ℤ} → (if b then HM.Just (+ 0) else HM.Nothing) ≡ HM.Just c → (b ≡ True) × (c ≡ + 0)
if-just True refl = refl , refl

-- ---------------------------------------------------------------------------
-- The frame pointers' map

lookup-del : ∀ (n m : String) (fr : NameMap ℤ) {k} → lookupNM n (deleteNM m fr) ≡ HM.Just k
           → ((n == m) ≡ False) × (lookupNM n fr ≡ HM.Just k)
del-c : ∀ (n m j : String) (w : ℤ) (fr : NameMap ℤ) {k} (b : Bool) → (j == m) ≡ b
      → lookupNM n (if not b then (j HT., w) ∷ deleteNM m fr else deleteNM m fr) ≡ HM.Just k
      → ((n == m) ≡ False) × (lookupNM n ((j HT., w) ∷ fr) ≡ HM.Just k)
del-k : ∀ (n m j : String) (w : ℤ) (fr : NameMap ℤ) {k} → (j == m) ≡ False → (c : Bool) → (n == j) ≡ c
      → lookupNM n ((j HT., w) ∷ deleteNM m fr) ≡ HM.Just k
      → ((n == m) ≡ False) × (lookupNM n ((j HT., w) ∷ fr) ≡ HM.Just k)

lookup-del n m [] ()
lookup-del n m ((j HT., w) ∷ fr) h = del-c n m j w fr (j == m) refl h

del-c n m j w fr True  e h =
  proj₁ (lookup-del n m fr h) ,
  trans (look-other n j w fr (subst (λ z → (n == z) ≡ False) (sym (equality j m e)) (proj₁ (lookup-del n m fr h))))
        (proj₂ (lookup-del n m fr h))
del-c n m j w fr False e h = del-k n m j w fr e (n == j) refl h

del-k n m j w fr e True  c h =
  subst (λ z → (z == m) ≡ False) (sym (equality n j c)) e ,
  trans (look-same n j w fr c) (trans (sym (look-same n j w (deleteNM m fr) c)) h)
del-k n m j w fr e False c h =
  proj₁ (lookup-del n m fr (trans (sym (look-other n j w (deleteNM m fr) c)) h)) ,
  trans (look-other n j w fr c) (proj₂ (lookup-del n m fr (trans (sym (look-other n j w (deleteNM m fr) c)) h)))

lookup-drop : ∀ (ns : List String) (fr : NameMap ℤ) n {k} → lookupNM n (dropAll ns fr) ≡ HM.Just k
            → (elem n ns ≡ False) × (lookupNM n fr ≡ HM.Just k)
lookup-drop []       fr n h = refl , h
lookup-drop (m ∷ ms) fr n h =
  cong₂ _||_ (proj₁ (lookup-del n m (dropAll ms fr) h)) (proj₁ (lookup-drop ms fr n (proj₂ (lookup-del n m (dropAll ms fr) h)))) ,
  proj₂ (lookup-drop ms fr n (proj₂ (lookup-del n m (dropAll ms fr) h)))

-- Not among a concatenation: not among either; not among a map's
-- concatenation: not among the one of a member.
el-++-l : ∀ (x : String) (xs ys : List String) → elem x (xs ++ ys) ≡ False → elem x xs ≡ False
el-++-l x []       ys h = refl
el-++-l x (y ∷ xs) ys h = cong₂ _||_ (||-F-l (x == y) _ h) (el-++-l x xs ys (||-F-r (x == y) _ h))

el-++-r : ∀ (x : String) (xs ys : List String) → elem x (xs ++ ys) ≡ False → elem x ys ≡ False
el-++-r x []       ys h = h
el-++-r x (y ∷ xs) ys h = el-++-r x xs ys (||-F-r (x == y) _ h)

el-cm : ∀ (f : String → List String) (xs : List String) (n y : String) → elem n (concatMap f xs) ≡ False → In y xs → elem n (f y) ≡ False
el-cm f (x ∷ xs) n .x h in-here      = el-++-l n (f x) (concatMap f xs) h
el-cm f (x ∷ xs) n y  h (in-there i) = el-cm f xs n y (el-++-r n (f x) (concatMap f xs) h) i

in-++-r : ∀ {A : Set} (y : A) (xs ys : List A) → In y ys → In y (xs ++ ys)
in-++-r y []       ys i = i
in-++-r y (x ∷ xs) ys i = in-there (in-++-r y xs ys i)

in-resV : ∀ x (rs : List Res) → In x rs → In (regName (resVar x)) (HL.map (λ y → regName (resVar y)) rs)
in-resV x (y ∷ ys) in-here      = in-here
in-resV x (y ∷ ys) (in-there i) = in-there (in-resV x ys i)

-- A name a call drops is over no result's variable.
gone-res : ∀ cfg c (rs : List Res) n → elem n (callGone cfg c rs) ≡ False → ∀ x → In x rs → elem n (lcOverlaps cfg (regName (resVar x))) ≡ False
gone-res cfg c rs n h x i =
  el-cm (lcOverlaps cfg) (lcClobbers cfg c ++ HL.map (λ y → regName (resVar y)) rs) n (regName (resVar x)) h
        (in-++-r (regName (resVar x)) (lcClobbers cfg c) (HL.map (λ y → regName (resVar y)) rs) (in-resV x rs i))

set-c : ∀ (m n : String) (v : ℤ) (fr : NameMap ℤ) {k} (b : Bool) → (m == n) ≡ b
      → (if b then HM.Just v else lookupNM m fr) ≡ HM.Just k → ((m ≡ n) × (v ≡ k)) ⊎ (lookupNM m fr ≡ HM.Just k)
set-c m n v fr True  e refl = inj₁ (equality m n e , refl)
set-c m n v fr False e h    = inj₂ h

set-j : ∀ {m n : String} {v k : ℤ} {fr : NameMap ℤ} → ((m ≡ n) × (v ≡ k)) ⊎ (lookupNM m fr ≡ HM.Just k)
      → ((m ≡ n) × (HM.Just v ≡ HM.Just k)) ⊎ (lookupNM m fr ≡ HM.Just k)
set-j (inj₁ (e , refl)) = inj₁ (e , refl)
set-j (inj₂ h)          = inj₂ h

lookup-set : ∀ (m n : String) (mk : HM.Maybe ℤ) (fr : NameMap ℤ) {k} → lookupNM m (setFr n mk fr) ≡ HM.Just k
           → ((m ≡ n) × (mk ≡ HM.Just k)) ⊎ (lookupNM m fr ≡ HM.Just k)
lookup-set m n HM.Nothing  fr h = inj₂ h
lookup-set m n (HM.Just v) fr h =
  set-j {fr = fr} (set-c m n v fr (m == n) refl (trans (sym (lookup-insert m n v fr)) h))


-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- Keys

ff0 : ∀ {A : Set} → False ≡ True → A
ff0 ()

lookup-pair-if : ∀ {A : Set} (a j : Integer) (w : A) (ps : AddrMap A) (v : A) (b : Bool) → (a == j) ≡ b
               → (lookupM a ps ≡ HM.Just v → Σ Integer (λ i → In (i HT., v) ps × ((a == i) ≡ True)))
               → (if b then HM.Just w else lookupM a ps) ≡ HM.Just v → Σ Integer (λ i → In (i HT., v) ((j HT., w) ∷ ps) × ((a == i) ≡ True))
lookup-pair-if a j w ps v True e ih refl = j , in-here , e
lookup-pair-if a j w ps v False e ih h = proj₁ (ih h) , in-there (proj₁ (proj₂ (ih h))) , proj₂ (proj₂ (ih h))

lookup-pair : ∀ {A : Set} (a : Integer) (ps : AddrMap A) (v : A) → lookupM a ps ≡ HM.Just v → Σ Integer (λ i → In (i HT., v) ps × ((a == i) ≡ True))
lookup-pair a [] v ()
lookup-pair a ((j HT., w) ∷ ps) v h = lookup-pair-if a j w ps v (a == j) refl (lookup-pair a ps v) h

pair-key : ∀ {A : Set} (k : A → Integer) (xs : List A) i v → In (i HT., v) (HL.map (λ y → (k y HT., y)) xs) → i ≡ k v
pair-key k (x ∷ xs) i v in-here      = refl
pair-key k (x ∷ xs) i v (in-there h) = pair-key k xs i v h

un-l : ∀ {A : Set} {x : A} {ys} → In x [] ⊎ In x ys → In x ys
un-l (inj₁ ())
un-l (inj₂ h) = h

key-of2 : ∀ (bs : List Block) a b → Σ Integer (λ i → In (i HT., b) (byAddr bs) × ((a == i) ≡ True)) → bStart b ≡ a
key-of2 bs a b (i , hi , e) =
  sym (trans (equality a i e) (pair-key bStart bs i b (un-l (in-rev (i HT., b) [] (HL.map (λ y → (bStart y HT., y)) bs) hi))))

-- A block found at an address starts there.
key-of : ∀ (bs : List Block) a b → lookupM a (byAddr bs) ≡ HM.Just b → bStart b ≡ a
key-of bs a b h = key-of2 bs a b (lookup-pair a (byAddr bs) b h)

allN-in : ∀ {A : Set} (P : A → Bool) (xs : List A) x → all P xs ≡ True → In x xs → P x ≡ True
allN-in P (y ∷ xs) x h in-here      = b-&&-l (P y) (all P xs) h
allN-in P (y ∷ xs) x h (in-there i) = allN-in P xs x (b-&&-r (P y) (all P xs) h) i

-- Of the frame pointers a block starts with, each is one before it.
sub-fr : ∀ small big n k → subFr small big ≡ True → lookupNM n small ≡ HM.Just k → lookupNM n big ≡ HM.Just k
sub-fr small big n k h hk =
  equality (lookupNM n big) (HM.Just k)
    (allN-in (λ p → lookupNM (HT.fst p) big == HM.Just (HT.snd p)) small (n HT., k) h (NM.lookup-in n small k hk))

entry-m : (m : HM.Maybe SpAt) → HM.maybe False (λ sa → (HT.fst sa == 0) && null (toListNM (HT.snd sa))) m ≡ True
        → m ≡ HM.Just (+ 0 HT., [])
entry-m (HM.Just (o HT., [])) h      = cong (λ q → HM.Just (q HT., [])) (equality o 0 (b-&&-l (o == 0) True h))
entry-m (HM.Just (o HT., (p ∷ ps))) h = ff0 (b-&&-r (o == 0) False h)
entry-m HM.Nothing ()

-- ---------------------------------------------------------------------------
-- The two states, of no world: alike but for the stack pointer

module SpRels (cfg : LiveCfg) (RF : RegFile cfg) (sc : SpCfg) where
  open RegFile RF

  wsp : W
  wsp = regW (scSp sc)

  B : ℕ
  B = bits wsp

  spN : String
  spN = regName (scSp sc)

  -- A name the output has as the input does.
  plainN : String → Bool
  plainN n = not (elem n (scOver sc) || n == sp0Name)

  -- What the step tells a call: its depth, as the argument's value.
  depthV : ℤ → ℕ
  depthV o = mod2 64 (mod2I 64 o)

  -- Two states alike but for the stack pointer, which is sp0 + o.
  record SpRel0 (s0 : ℕ) (o : ℤ) (σ τ : St) : Set where
    constructor rel0
    field
      z-regs : ∀ n → plainN n ≡ True → regs τ n ≡ regs σ n
      z-mem  : SameMem σ τ
      z-sp   : mod2 B (regs σ spN) ≡ mod2 B (+ s0 ℤ.+ o)
      z-sp0  : mod2 B (regs τ sp0Name) ≡ s0
      -- the output's stack pointer is kept where it starts
      z-spq  : mod2 B (regs τ spN) ≡ s0
      -- both states can be
      z-ok   : Ok (regs σ)
      z-okq  : Ok (regs τ)
  open SpRel0 public

  -- The register the depth is passed in.
  spArgR : Reg
  spArgR = MkReg "@sp" W64

  -- A call's arguments: none the depth's.
  NoSp : List Reg → Set
  NoSp gs = all (λ g → not (regName g == "@sp")) gs ≡ True

  -- What a call gives has none either: a signature's parameters are no
  -- slot (Flow.FixCall.params), "@sp" one; its slots are among the
  -- arguments.
  and-T : ∀ (a b : Bool) → a ≡ True → b ≡ True → (a && b) ≡ True
  and-T True b refl e = e

  nsp-p2 : ∀ (p : Reg) (ps : List Reg) (b : Bool) → isSlot (regName p) ≡ b
         → NoSp (filter (λ q → not (isSlot (regName q))) ps)
         → all (λ g → not (regName g == "@sp")) (if not b then p ∷ filter (λ q → not (isSlot (regName q))) ps else filter (λ q → not (isSlot (regName q))) ps) ≡ True
  nsp-p2 p ps True  e h = h
  nsp-p2 p ps False e h = and-T (not (regName p == "@sp")) _ (cong not (||-F-l (regName p == "@sp") _ e)) h

  nsp-params : ∀ ps → NoSp (params ps)
  nsp-params []       = refl
  nsp-params (p ∷ ps) = nsp-p2 p ps (isSlot (regName p)) refl (nsp-params ps)

  nsp-sl2 : ∀ (g : Reg) (gs : List Reg) (P : List Reg) (b : Bool) → NoSp (g ∷ gs) → NoSp P → NoSp (DB.if_then_else_ b (g ∷ P) P)
  nsp-sl2 g gs P True  h r = and-T _ _ (b-&&-l (not (regName g == "@sp")) _ h) r
  nsp-sl2 g gs P False h r = r

  nsp-slots : ∀ (gs : List Reg) (vs : List ℕ) → NoSp gs → NoSp (slotRegs gs vs)
  nsp-slots []       vs       h = refl
  nsp-slots (g ∷ gs) []       h = refl
  nsp-slots (g ∷ gs) (v ∷ vs) h =
    nsp-sl2 g gs (slotRegs gs vs) (isSlot (regName g)) h (nsp-slots gs vs (b-&&-r (not (regName g == "@sp")) _ h))

  nsp-app : ∀ (xs ys : List Reg) → NoSp xs → NoSp ys → NoSp (xs ++ˡ ys)
  nsp-app []       ys hx hy = hy
  nsp-app (x ∷ xs) ys hx hy = and-T _ _ (b-&&-l (not (regName x == "@sp")) _ hx) (nsp-app xs ys (b-&&-r (not (regName x == "@sp")) _ hx) hy)

  nsp-call : ∀ sig (gs : List Reg) (vs : List ℕ) → NoSp gs → NoSp (callRegs sig gs vs)
  nsp-call HM.Nothing   gs vs h = h
  nsp-call (HM.Just ps) gs vs h = nsp-app (params ps) (slotRegs gs vs) (nsp-params ps) (nsp-slots gs vs h)

  -- An offset c whose address sp0 + c is in the address space.
  InFrame : ℕ → ℤ → Set
  InFrame s0 c = Σ ℕ (λ n → (+ s0 ℤ.+ c ≡ + n) × (n < 2 ^ B))

  -- The offsets read through a widening, along an address's chain.
  chainZ : Expr → List ℤ
  chainZ (ZExt w a)    = HM.maybe [] (λ c → c ∷ []) (slotOff sc a) ++ chainZ a
  chainZ (Bin o a b)   = chainZ a
  chainZ (Const _ _)   = []
  chainZ (RegE _)      = []
  chainZ (MemE _ _)    = []
  chainZ (Shift _ _ _) = []
  chainZ (Rel _ _ _)   = []
  chainZ (Logic _ _ _) = []
  chainZ (Not _)       = []
  chainZ (Un _ _)      = []
  chainZ (SExt _ _)    = []
  chainZ (Trunc _ _)   = []
  chainZ (Sel _ _ _)   = []
  chainZ (Unk _ _)     = []

  -- The offsets canon reads through a widening, node by node, in mapE's
  -- order (each node after its operands are written).
  pointsM : Expr → List ℤ
  pointsM (Const w k)   = []
  pointsM (RegE r)      = []
  pointsM (MemE w a)    = pointsM a ++ chainZ (MemE w (mapE (canon sc) a))
  pointsM (Bin o a b)   = pointsM a ++ pointsM b ++ chainZ (Bin o (mapE (canon sc) a) (mapE (canon sc) b))
  pointsM (Shift o a b) = pointsM a ++ pointsM b
  pointsM (Rel o a b)   = pointsM a ++ pointsM b
  pointsM (Logic o a b) = pointsM a ++ pointsM b
  pointsM (Not a)       = pointsM a
  pointsM (Un o a)      = pointsM a
  pointsM (ZExt w a)    = pointsM a ++ chainZ (ZExt w (mapE (canon sc) a))
  pointsM (SExt w a)    = pointsM a
  pointsM (Trunc w a)   = pointsM a
  pointsM (Sel c a b)   = pointsM c ++ pointsM a ++ pointsM b
  pointsM (Unk w t)     = []

  -- An expression at a point, with what is known put in, simplified.
  Sx : SpAt → Expr → Expr
  Sx sa e = simplifyT (scMachine sc) (substWith (held sc sa) e)

  -- The offsets the step reads through a widening, statement by statement
  -- as it runs (FrameIn is about these).
  ptsL : SpAt → List Expr → List ℤ
  ptsL sa []       = []
  ptsL sa (x ∷ xs) = pointsM (Sx sa x) ++ ptsL sa xs

  valPts : SpAt → Stmt → List ℤ
  valPts sa (Assign r e)     = chainZ (Sx sa e)
  valPts sa (Store _ _)      = []
  valPts sa (Call _ _ _ _)   = []
  valPts sa Ret              = []
  valPts sa (Goto _)         = []
  valPts sa (IfGoto _ _)     = []
  valPts sa (Switch _ _)     = []
  valPts sa (Intrinsic _)    = []
  valPts sa (Comment _)      = []
  valPts sa (Todo _ _)       = []

  stmtPts : SpAt → Stmt → List ℤ
  stmtPts sa s = ptsL sa (stmtExprs s) ++ valPts sa s

  termPts : SpAt → Term → List ℤ
  termPts sa (TIf c _ _)    = pointsM (Sx sa c)
  termPts sa (TSwitch e _)  = pointsM (Sx sa e)
  termPts sa (TRet _)       = []
  termPts sa (TFall _)      = []
  termPts sa (TGoto _)      = []
  termPts sa TEnd           = []

  stmtsPts : SpAt → List Stmt → Term → List ℤ
  stmtsPts sa []       t = termPts sa t
  stmtsPts sa (s ∷ ss) t = stmtPts sa s ++ HM.maybe [] (λ sa2 → stmtsPts sa2 ss t) (spStep cfg sc sa s)

  blockPts : AddrMap SpAt → Block → List ℤ
  blockPts offs b = HM.maybe [] (λ sa0 → stmtsPts sa0 (bStmts b) (bTerm b)) (lookupM (bStart b) offs)

  spPoints : AddrMap SpAt → List Block → List ℤ
  spPoints offs []       = []
  spPoints offs (b ∷ bs) = blockPts offs b ++ spPoints offs bs

module SpSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wld Wld′ : World) (FO : FloatsOK cfg F)
               (sc : SpCfg) (mi≡ : scMachine sc ≡ lcMachine cfg) (ov≡ : scOver sc ≡ lcOverlaps cfg (regName (scSp sc)))
               -- a signature's parameters are none of the stack pointer's
               -- names, nor sp0 (what a call gives, of a register its
               -- annotation lacks, is the same in the output)
               (sigPlain : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps)
                         → not (elem (regName p) (scOver sc) || regName p == sp0Name) ≡ True) where
  open RegFile RF
  open SpRels cfg RF sc public
  open Run cfg F RF Wld
  open Graph cfg F RF Wld
  module O  = Run cfg F RF Wld′
  module OG = Graph cfg F RF Wld′
  open CEnv cfg F RF Wld FO using (MI; CA)

  -- An address in the frame is at least as wide as the stack pointer.
  slot-wide : ∀ e {w c} → e ∶ w → slotOff sc e ≡ HM.Just c → B ≤ bits w
  slot-wide (RegE r) tReg h =
    NP.≤-reflexive (cong bits (sym (eqW-sound (regW r) wsp (b-&&-r _ _ (proj₁ (if-just (isSp0 sc r) h))))))
  slot-wide (Bin o a b) (tBin ta tb) h = slot-wide a ta (AddK.ak-a (addK-inv o (slotOff sc a) (constOf b) h))
  slot-wide (ZExt v a) (tZExt p ta) h = NP.≤-trans (slot-wide a ta h) (NP.<⇒≤ (<W-bits p))

  module At (τ : St) (s0 : ℕ) (s0< : s0 < 2 ^ B) (sp0≡ : mod2 B (regs τ sp0Name) ≡ s0) where

    module E = Meaning (mach F τ)

    sp0-val : evalS τ (RegE (sp0Of sc)) ≡ just s0
    sp0-val = cong just sp0≡

    sgm : ∀ w n → n < 2 ^ bits w → mod2 (bits w) (signedI (bitsI w) (+ n)) ≡ mod2 (bits w) (+ n)
    sgm w n p = trans (cong (mod2 (bits w)) (signedI-okW w n p)) (mod2-signed {bits w} {bits w} NP.≤-refl n)

    add-eq : ∀ W (S ca sg : ℤ) n → mod2 W sg ≡ mod2 W (+ n)
           → mod2 W (+ mod2 W (S ℤ.+ ca) ℤ.+ + mod2 W (+ n)) ≡ mod2 W (S ℤ.+ (ca ℤ.+ sg))
    add-eq W S ca sg n e =
      trans (m+′ W (S ℤ.+ ca) (+ mod2 W (+ n)))
        (trans (cong (λ z → mod2 W ((S ℤ.+ ca) ℤ.+ + z)) (sym e))
          (trans (m+ W (S ℤ.+ ca) sg) (cong (mod2 W) (ℤP.+-assoc S ca sg))))

    sub-eq : ∀ W (S ca sg : ℤ) n → mod2 W sg ≡ mod2 W (+ n)
           → mod2 W (+ mod2 W (S ℤ.+ ca) ℤ.- + mod2 W (+ n)) ≡ mod2 W (S ℤ.+ (ca ℤ.- sg))
    sub-eq W S ca sg n e =
      trans (m+′ W (S ℤ.+ ca) (ℤ.- + mod2 W (+ n)))
        (trans (cong (λ z → mod2 W ((S ℤ.+ ca) ℤ.- + z)) (sym e))
          (trans (m- W (S ℤ.+ ca) sg) (cong (mod2 W) (ℤP.+-assoc S ca (ℤ.- sg)))))

    bin-val : ∀ o a {w c} ca n → a ∶ w → n < 2 ^ bits w → evalS τ a ≡ just (mod2 (bits w) (+ s0 ℤ.+ ca))
            → AddIs o ca (signedI (bitsI w) (+ n)) c → evalS τ (Bin o a (Const w (+ n))) ≡ just (mod2 (bits w) (+ s0 ℤ.+ c))
    bin-val .Add a {w} ca n ta p iha (isAdd refl refl) =
      trans (cong (λ q → q >>= λ x → E.binOp Add (bits (widthOf a)) x (mod2 (bits w) (+ n))) iha)
        (trans (cong (λ u → E.binOp Add (bits u) (mod2 (bits w) (+ s0 ℤ.+ ca)) (mod2 (bits w) (+ n))) (widthOf-sound ta))
          (cong just (add-eq (bits w) (+ s0) ca (signedI (bitsI w) (+ n)) n (sgm w n p))))
    bin-val .Sub a {w} ca n ta p iha (isSub refl refl) =
      trans (cong (λ q → q >>= λ x → E.binOp Sub (bits (widthOf a)) x (mod2 (bits w) (+ n))) iha)
        (trans (cong (λ u → E.binOp Sub (bits u) (mod2 (bits w) (+ s0 ℤ.+ ca)) (mod2 (bits w) (+ n))) (widthOf-sound ta))
          (cong just (sub-eq (bits w) (+ s0) ca (signedI (bitsI w) (+ n)) n (sgm w n p))))

    bin-c : ∀ o a b {w c} ca wk k → a ∶ w → b ∶ w → b ≡ Const wk k → evalS τ a ≡ just (mod2 (bits w) (+ s0 ℤ.+ ca))
          → AddIs o ca (signedI (bitsI wk) k) c → evalS τ (Bin o a b) ≡ just (mod2 (bits w) (+ s0 ℤ.+ c))
    bin-c o a .(Const _ (+ _)) ca _ _ ta (tConst p) refl iha is = bin-val o a ca _ ta p iha is

    zext-val : ∀ v a {u c} → u <W v → a ∶ u → InFrame s0 c → B ≤ bits u → evalS τ a ≡ just (mod2 (bits u) (+ s0 ℤ.+ c))
             → evalS τ (ZExt v a) ≡ just (mod2 (bits v) (+ s0 ℤ.+ c))
    zext-val v a {u} p ta (n , e , n<) bu iha =
      trans iha (cong just (trans (cong (mod2 (bits u)) e) (trans (mod2-id (bits u) (widen bu n<))
        (sym (trans (cong (mod2 (bits v)) e) (mod2-id (bits v) (widen (NP.≤-trans bu (NP.<⇒≤ (<W-bits p))) n<)))))))

    -- sp0 + c, along its chain.
    slot-val : ∀ e {w c} → e ∶ w → slotOff sc e ≡ HM.Just c → (∀ x → In x (chainZ e) → InFrame s0 x)
             → evalS τ e ≡ just (mod2 (bits w) (+ s0 ℤ.+ c))
    bin-k : ∀ o a b {w c} → a ∶ w → b ∶ w → (∀ x → In x (chainZ a) → InFrame s0 x) → AddK o (slotOff sc a) (constOf b) c
          → evalS τ (Bin o a b) ≡ just (mod2 (bits w) (+ s0 ℤ.+ c))

    slot-val (RegE r) {c = c} tReg h fz =
      trans (cong (λ q → just (mod2 (bits (regW r)) (regs τ q))) (equality (regName r) sp0Name (b-&&-l _ _ (proj₁ (if-just (isSp0 sc r) h)))))
        (cong just (trans (cong (λ u → mod2 (bits u) (regs τ sp0Name)) (eqW-sound (regW r) wsp (b-&&-r (regName r == sp0Name) (eqW (regW r) wsp) (proj₁ (if-just (isSp0 sc r) h)))))
          (trans sp0≡ (trans (sym (mod2-id B s0<))
            (trans (cong (λ u → mod2 (bits u) (+ s0)) (sym (eqW-sound (regW r) wsp (b-&&-r (regName r == sp0Name) (eqW (regW r) wsp) (proj₁ (if-just (isSp0 sc r) h))))))
              (cong (λ k → mod2 (bits (regW r)) k) (trans (sym (ℤP.+-identityʳ (+ s0))) (cong (λ k → + s0 ℤ.+ k) (sym (proj₂ (if-just (isSp0 sc r) h)))))))))))
    slot-val (Bin o a b) (tBin ta tb) h fz = bin-k o a b ta tb fz (addK-inv o (slotOff sc a) (constOf b) h)
    slot-val (ZExt v a) {w} {c} (tZExt p ta) h fz =
      zext-val v a {c = c} p ta (fz c (subst (λ m → In c (HM.maybe [] (λ x → x ∷ []) m ++ chainZ a)) (sym h) in-here))
        (slot-wide a ta h)
        (slot-val a ta h (λ x i → fz x (in-++r (HM.maybe [] (λ y → y ∷ []) (slotOff sc a)) (chainZ a) i)))

    bin-k o a b ta tb fz (addk ca wk k ha hb is) = bin-c o a b ca wk k ta tb (const-inv b hb) (slot-val a ta ha fz) is

    -- -----------------------------------------------------------------------
    -- sp0 + k, as the step writes it

    const-t : ∀ w k → Const w (mod2I (bitsI w) k) ∶ w
    const-t w k = subst (λ z → Const w z ∶ w) (sym (mod2I-okW w k)) (tConst (mod2-< (bits w) k))

    plus-k : ∀ w (k : ℤ) → mod2 (bits w) (+ s0 ℤ.+ + mod2 (bits w) (mod2I (bitsI w) k)) ≡ mod2 (bits w) (+ s0 ℤ.+ k)
    plus-k w k = trans (cong (λ z → mod2 (bits w) (+ s0 ℤ.+ + mod2 (bits w) z)) (mod2I-okW w k))
                   (trans (cong (λ z → mod2 (bits w) (+ s0 ℤ.+ + z)) (mod2-idem (bits w) k)) (m+ (bits w) (+ s0) k))

    simp-ok : ∀ e {w v} → e ∶ w → evalS τ e ≡ just v → evalS τ (simplifyT (scMachine sc) e) ≡ just v
    simp-ok e {w} {v} te ev = subst (λ m → evalS τ (simplifyT m e) ≡ just v) (sym mi≡) (run (V.simplifyT-ok (mach F τ) (fl FO τ) MI (CA τ) e te) ev)

    simp-t : ∀ e {w} → e ∶ w → simplifyT (scMachine sc) e ∶ w
    simp-t e {w} te = subst (λ m → simplifyT m e ∶ w) (sym mi≡) (simplifyT-t (mach F τ) MI (CA τ) e te)

    at-val : ∀ k → evalS τ (atSp sc k) ≡ just (mod2 B (+ s0 ℤ.+ k))
    at-val k =
      simp-ok (Bin Add (RegE (sp0Of sc)) (Const wsp (mod2I (bitsI wsp) k))) (tBin tReg (const-t wsp k))
        (trans (cong (λ q → q >>= λ x → just (add B x (mod2 B (mod2I (bitsI wsp) k)))) sp0-val) (cong just (plus-k wsp k)))

    at-t : ∀ k → atSp sc k ∶ wsp
    at-t k = simp-t (Bin Add (RegE (sp0Of sc)) (Const wsp (mod2I (bitsI wsp) k))) (tBin tReg (const-t wsp k))

    wide-val : ∀ v k → wsp <W v → evalS τ (atWide sc v k) ≡ just (mod2 (bits v) (+ s0 ℤ.+ k))
    wide-val v k p =
      simp-ok (Bin Add (ZExt v (RegE (sp0Of sc))) (Const v (mod2I (bitsI v) k))) (tBin (tZExt p tReg) (const-t v k))
        (trans (cong (λ q → q >>= λ x → just (add (bits v) x (mod2 (bits v) (mod2I (bitsI v) k)))) sp0-val) (cong just (plus-k v k)))

    wide-t : ∀ v k → wsp <W v → atWide sc v k ∶ v
    wide-t v k p = simp-t (Bin Add (ZExt v (RegE (sp0Of sc))) (Const v (mod2I (bitsI v) k))) (tBin (tZExt p tReg) (const-t v k))

    record AtW (v : W) (k : ℤ) (x : Expr) : Set where
      constructor atw
      field
        aw-v : evalS τ x ≡ just (mod2 (bits v) (+ s0 ℤ.+ k))
        aw-t : x ∶ v
    open AtW public

    atW-c : ∀ v k {x} (b1 b2 : Bool) → eqW v wsp ≡ b1 → ltW wsp v ≡ b2
          → (if b1 then HM.Just (atSp sc k) else (if b2 then HM.Just (atWide sc v k) else HM.Nothing)) ≡ HM.Just x → AtW v k x
    atW-c v k True  b2    e1 e2 refl =
      subst (λ u → AtW u k (atSp sc k)) (sym (eqW-sound v wsp e1)) (atw (at-val k) (at-t k))
    atW-c v k False True  e1 e2 refl = atw (wide-val v k (ltW-sound wsp v e2)) (wide-t v k (ltW-sound wsp v e2))

    atW-ok : ∀ v k {x} → atW sc v k ≡ HM.Just x → AtW v k x
    atW-ok v k h = atW-c v k (eqW v wsp) (ltW wsp v) refl refl h

    -- -----------------------------------------------------------------------
    -- An address in the frame, written sp0 + c: the same value

    canon-a : ∀ e {w c} → e ∶ w → slotOff sc e ≡ HM.Just c → (∀ x → In x (chainZ e) → InFrame s0 x)
            → (mx : HM.Maybe Expr) → atW sc (widthOf e) c ≡ mx → (evalS τ (fromMaybe e mx) ≡ evalS τ e) × (fromMaybe e mx ∶ w)
    canon-a e te h fz HM.Nothing  hx = refl , te
    canon-a e {w} {c} te h fz (HM.Just x) hx =
      trans (aw-v (atW-ok (widthOf e) c hx)) (sym (trans (slot-val e te h fz) (cong (λ u → just (mod2 (bits u) (+ s0 ℤ.+ c))) (sym (widthOf-sound te))))) ,
      subst (λ u → x ∶ u) (widthOf-sound te) (aw-t (atW-ok (widthOf e) c hx))

    canon-c : ∀ e {w} → e ∶ w → (∀ x → In x (chainZ e) → InFrame s0 x) → (m : HM.Maybe ℤ) → slotOff sc e ≡ m
            → (evalS τ (HM.maybe e (λ c → fromMaybe e (atW sc (widthOf e) c)) m) ≡ evalS τ e)
              × (HM.maybe e (λ c → fromMaybe e (atW sc (widthOf e) c)) m ∶ w)
    canon-c e te fz HM.Nothing  h = refl , te
    canon-c e te fz (HM.Just c) h = canon-a e te h fz (atW sc (widthOf e) c) refl

    canonAt-ok : ∀ e {w} → e ∶ w → (∀ x → In x (chainZ e) → InFrame s0 x) → (evalS τ (canonAt sc e) ≡ evalS τ e) × (canonAt sc e ∶ w)
    canonAt-ok e te fz = canon-c e te fz (slotOff sc e) refl

    canon-ok : ∀ e {w} → e ∶ w → (∀ x → In x (chainZ e) → InFrame s0 x) → (evalS τ (canon sc e) ≡ evalS τ e) × (canon sc e ∶ w)
    canon-ok (RegE r)      te fz = refl , te
    canon-ok (Const w k)   te fz = canonAt-ok (Const w k) te fz
    canon-ok (MemE w a)    te fz = canonAt-ok (MemE w a) te fz
    canon-ok (Bin o a b)   te fz = canonAt-ok (Bin o a b) te fz
    canon-ok (Shift o a b) te fz = canonAt-ok (Shift o a b) te fz
    canon-ok (Rel o a b)   te fz = canonAt-ok (Rel o a b) te fz
    canon-ok (Logic o a b) te fz = canonAt-ok (Logic o a b) te fz
    canon-ok (Not a)       te fz = canonAt-ok (Not a) te fz
    canon-ok (Un o a)      te fz = canonAt-ok (Un o a) te fz
    canon-ok (ZExt w a)    te fz = canonAt-ok (ZExt w a) te fz
    canon-ok (SExt w a)    te fz = canonAt-ok (SExt w a) te fz
    canon-ok (Trunc w a)   te fz = canonAt-ok (Trunc w a) te fz
    canon-ok (Sel c a b)   te fz = canonAt-ok (Sel c a b) te fz
    canon-ok (Unk w t)     te fz = canonAt-ok (Unk w t) te fz

    -- -----------------------------------------------------------------------
    -- An expression's value, by its operands'


    pts-l : ∀ xs ys {P : ℤ → Set} → (∀ x → In x (xs ++ ys) → P x) → ∀ x → In x xs → P x
    pts-l xs ys h x i = h x (in-++l xs ys i)

    pts-r : ∀ xs ys {P : ℤ → Set} → (∀ x → In x (xs ++ ys) → P x) → ∀ x → In x ys → P x
    pts-r xs ys h x i = h x (in-++r xs ys i)

    w≡ : ∀ {a a′ w} → a ∶ w → a′ ∶ w → widthOf a′ ≡ widthOf a
    w≡ ta ta′ = trans (widthOf-sound ta′) (sym (widthOf-sound ta))

    -- a node written: its value the input node's
    node-k : ∀ N N′ {w} → evalS τ N′ ≡ evalS τ N → N′ ∶ w → (∀ x → In x (chainZ N′) → InFrame s0 x)
           → (evalS τ (canon sc N′) ≡ evalS τ N) × (canon sc N′ ∶ w)
    node-k N N′ eq tN fz = trans (proj₁ (canon-ok N′ tN fz)) eq , proj₂ (canon-ok N′ tN fz)

    M : Expr → Expr
    M = mapE (canon sc)

    mapE-ok : ∀ e {w} → e ∶ w → (∀ x → In x (pointsM e) → InFrame s0 x)
            → (evalS τ (M e) ≡ evalS τ e) × (M e ∶ w)
    mapE-ok (Const w k) te fz = canon-ok (Const w k) te (λ x ())
    mapE-ok (RegE r) te fz = refl , te
    mapE-ok (MemE w a) (tMem ta) fz =
      node-k (MemE w a) (MemE w (M a))
        (cong (map (λ x → mod2 (bits w) (E.load (bits w) x))) (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz))))
        (tMem (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz)))) (pts-r (pointsM a) _ fz)
    mapE-ok (Bin o a b) (tBin ta tb) fz =
      node-k (Bin o a b) (Bin o (M a) (M b))
        (trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E.binOp o (bits (widthOf (M a))) x y)
                      (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz)))
                      (proj₁ (mapE-ok b tb (pts-l (pointsM b) _ (pts-r (pointsM a) _ fz)))))
               (cong (λ u → E.eval a >>= λ x → E.eval b >>= λ y → E.binOp o (bits u) x y)
                     (w≡ ta (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))))))
        (tBin (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₂ (mapE-ok b tb (pts-l (pointsM b) _ (pts-r (pointsM a) _ fz)))))
        (pts-r (pointsM b) _ (pts-r (pointsM a) _ fz))
    mapE-ok (Shift o a c) (tShift ta tc) fz =
      node-k (Shift o a c) (Shift o (M a) (M c))
        (trans (cong₂ (λ p q → p >>= λ x → map (E.shOp o (bits (widthOf (M a))) x) q)
                      (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz)))
                      (proj₁ (mapE-ok c tc (pts-r (pointsM a) _ fz))))
               (cong (λ u → E.eval a >>= λ x → map (E.shOp o (bits u) x) (E.eval c))
                     (w≡ ta (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))))))
        (tShift (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₂ (mapE-ok c tc (pts-r (pointsM a) _ fz))))
        (λ x ())
    mapE-ok (Rel o a b) (tRel ta tb) fz =
      node-k (Rel o a b) (Rel o (M a) (M b))
        (trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E.bool (E.relOp o (bits (widthOf (M a))) x y))
                      (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz)))
                      (proj₁ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
               (cong (λ u → E.eval a >>= λ x → E.eval b >>= λ y → map E.bool (E.relOp o (bits u) x y))
                     (w≡ ta (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))))))
        (tRel (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₂ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
        (λ x ())
    mapE-ok (Logic LAnd a b) (tLogic ta tb) fz =
      node-k (Logic LAnd a b) (Logic LAnd (M a) (M b))
        (cong₂ (λ p q → p >>= λ x → DB.if_then_else_ (E.nonzero x) (map (λ y → E.bool (E.nonzero y)) q) (just 0))
               (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₁ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
        (tLogic (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₂ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
        (λ x ())
    mapE-ok (Logic LOr a b) (tLogic ta tb) fz =
      node-k (Logic LOr a b) (Logic LOr (M a) (M b))
        (cong₂ (λ p q → p >>= λ x → DB.if_then_else_ (E.nonzero x) (just 1) (map (λ y → E.bool (E.nonzero y)) q))
               (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₁ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
        (tLogic (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz))) (proj₂ (mapE-ok b tb (pts-r (pointsM a) _ fz))))
        (λ x ())
    mapE-ok (Not a) (tNot ta) fz =
      node-k (Not a) (Not (M a)) (cong (map (λ x → E.bool (ℕ._≡ᵇ_ x 0))) (proj₁ (mapE-ok a ta fz)))
        (tNot (proj₂ (mapE-ok a ta fz))) (λ x ())
    mapE-ok (Un o a) (tUn ta) fz =
      node-k (Un o a) (Un o (M a))
        (trans (cong (λ p → p >>= E.unOp o (bits (widthOf (M a)))) (proj₁ (mapE-ok a ta fz)))
               (cong (λ u → E.eval a >>= E.unOp o (bits u)) (w≡ ta (proj₂ (mapE-ok a ta fz)))))
        (tUn (proj₂ (mapE-ok a ta fz))) (λ x ())
    mapE-ok (ZExt w a) (tZExt p ta) fz =
      node-k (ZExt w a) (ZExt w (M a)) (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ fz)))
        (tZExt p (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ fz)))) (pts-r (pointsM a) _ fz)
    mapE-ok (SExt w a) (tSExt p ta) fz =
      node-k (SExt w a) (SExt w (M a))
        (trans (cong (map (sext (bits (widthOf (M a))) (bits w))) (proj₁ (mapE-ok a ta fz)))
               (cong (λ u → map (sext (bits u) (bits w)) (E.eval a)) (w≡ ta (proj₂ (mapE-ok a ta fz)))))
        (tSExt p (proj₂ (mapE-ok a ta fz))) (λ x ())
    mapE-ok (Trunc w a) (tTrunc p ta) fz =
      node-k (Trunc w a) (Trunc w (M a))
        (trans (cong (map (trunc (bits (widthOf (M a))) (bits w))) (proj₁ (mapE-ok a ta fz)))
               (cong (λ u → map (trunc (bits u) (bits w)) (E.eval a)) (w≡ ta (proj₂ (mapE-ok a ta fz)))))
        (tTrunc p (proj₂ (mapE-ok a ta fz))) (λ x ())
    mapE-ok (Sel c a b) (tSel tc ta tb) fz =
      node-k (Sel c a b) (Sel (M c) (M a) (M b))
        (trans (cong (λ p → p >>= λ v → DB.if_then_else_ (E.nonzero v) (E.eval (M a)) (E.eval (M b)))
                     (proj₁ (mapE-ok c tc (pts-l (pointsM c) _ fz))))
               (cong₂ (λ p q → E.eval c >>= λ v → DB.if_then_else_ (E.nonzero v) p q)
                      (proj₁ (mapE-ok a ta (pts-l (pointsM a) _ (pts-r (pointsM c) _ fz))))
                      (proj₁ (mapE-ok b tb (pts-r (pointsM a) _ (pts-r (pointsM c) _ fz))))))
        (tSel (proj₂ (mapE-ok c tc (pts-l (pointsM c) _ fz)))
              (proj₂ (mapE-ok a ta (pts-l (pointsM a) _ (pts-r (pointsM c) _ fz))))
              (proj₂ (mapE-ok b tb (pts-r (pointsM a) _ (pts-r (pointsM c) _ fz)))))
        (λ x ())
    mapE-ok (Unk w t) te fz = canon-ok (Unk w t) te (λ x ())

  -- -------------------------------------------------------------------------
  -- The two runs

  -- What a call is assumed to do. Told its depth, done in the output's
  -- world it does what it does in the input's, where the stack pointer is
  -- sp0 plus that depth, the same events; and cut alike. It keeps the
  -- registers its convention does not clobber and that are not its results.
  -- (Not a record: Agda normalises a constructor's field types, and the
  -- proof in mod2 64 that 2^64 is not 0 is huge.)
  Told : Conv → Set
  Told c = ∀ {s0 o tv gs avs σ τ σ′ ev} → NoSp gs → SameLen gs avs → SpRel0 s0 o σ τ → done Wld tv gs avs c σ σ′ ev
         → Σ St (λ τ′ → done Wld′ tv (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (depthV o ∷ [])) c τ τ′ ev × SpRel0 s0 o σ′ τ′)

  ToldCut : Conv → Set
  ToldCut c = ∀ {s0 o tv gs avs σ τ ev} → NoSp gs → SameLen gs avs → SpRel0 s0 o σ τ → cut Wld tv gs avs c σ ev
            → cut Wld′ tv (gs ++ˡ (spArgR ∷ [])) (avs ++ˡ (depthV o ∷ [])) c τ ev

  Keeps : Conv → List Res → Set
  Keeps c rs = ∀ {tv gs avs σ σ′ ev} → done Wld tv gs avs c σ σ′ ev → ∀ n → elem n (callGone cfg c rs) ≡ False → regs σ′ n ≡ regs σ n

  OkC : Conv → Set
  OkC c = ∀ {tv gs avs σ σ′ ev} → done Wld tv gs avs c σ σ′ ev → Ok (regs σ) → Ok (regs σ′)

  CallFrame : Conv → List Res → Set
  CallFrame c rs = Σ (Told c) (λ _ → Σ (ToldCut c) (λ _ → Σ (Keeps c rs) (λ _ → OkC c)))

  AllFrame : List Stmt → Set
  AllFrame []                     = ⊤
  AllFrame (Call _ c args rs ∷ ss) = (NoSp (HL.map argReg args) × CallFrame c rs) × AllFrame ss
  AllFrame (Assign _ _ ∷ ss)      = AllFrame ss
  AllFrame (Store _ _ ∷ ss)       = AllFrame ss
  AllFrame (Ret ∷ ss)             = AllFrame ss
  AllFrame (Goto _ ∷ ss)          = AllFrame ss
  AllFrame (IfGoto _ _ ∷ ss)      = AllFrame ss
  AllFrame (Switch _ _ ∷ ss)      = AllFrame ss
  AllFrame (Intrinsic _ ∷ ss)     = AllFrame ss
  AllFrame (Comment _ ∷ ss)       = AllFrame ss
  AllFrame (Todo _ _ ∷ ss)        = AllFrame ss

  -- The calls the output makes: the input's, each with its depth too.
  -- The events, the same (a call's are the world's: the same, Told).
  EvSp : List Event → List Event → Set
  EvSp a b = a ≡ b

  ev-[] : EvSp [] []
  ev-[] = refl

  ev-++ : ∀ {a a′ b b′} → EvSp a a′ → EvSp b b′ → EvSp (a ++ˡ b) (a′ ++ˡ b′)
  ev-++ p q = cong₂ _++ˡ_ p q

  -- How a run ends, the same: the input's stack pointer s0 plus some
  -- offset, the registers that are not the stack pointer's equal, the same
  -- memory; a return's values the same.
  data FinSp (s0 : ℕ) : Final → Final → Set where
    f-cut : FinSp s0 fCut fCut
    f-out : ∀ {a σ τ} → SpRel0 s0 (+ 0) σ τ → FinSp s0 (fOut a σ) (fOut a τ)
    f-end : ∀ {σ τ} o → SpRel0 s0 o σ τ → FinSp s0 (fEnd σ) (fEnd τ)
    f-ret : ∀ {xs σ τ} o → SpRel0 s0 o σ τ → (∀ x → In x xs → evalS σ (argVal x) ≡ evalS τ (argVal x))
          → FinSp s0 (fRet xs σ) (fRet xs τ)

  go-in : ∀ {σ t a} → Go σ t (goTo a) → In a (succsOf t)
  go-in gFall      = in-here
  go-in gGoto      = in-here
  go-in (gIfT _)   = in-here
  go-in (gIfF _)   = in-there in-here
  go-in (gSw {cs = cs} {v = v} {a = a} _ k) = case-in cs (+ v) a k

  module Sim (ws : Widths) (offs : AddrMap SpAt) (s0 : ℕ) (s0< : s0 < 2 ^ B) where

    record SpR (sa : SpAt) (σ τ : St) : Set where
      constructor rel
      field
        r-regs : ∀ n → plainN n ≡ True → regs τ n ≡ regs σ n
        r-mem  : SameMem σ τ
        r-sp   : mod2 B (regs σ spN) ≡ mod2 B (+ s0 ℤ.+ HT.fst sa)
        r-fr   : ∀ n k w → lookupNM n (HT.snd sa) ≡ HM.Just k → lookupNM n ws ≡ HM.Just w
               → mod2 (bits w) (regs σ n) ≡ mod2 (bits w) (+ s0 ℤ.+ k)
        r-frov : ∀ n k → lookupNM n (HT.snd sa) ≡ HM.Just k → elem n (scOver sc) ≡ False
        r-sp0  : mod2 B (regs τ sp0Name) ≡ s0
        r-spq  : mod2 B (regs τ spN) ≡ s0
        r-okq  : Ok (regs τ)
    open SpR public

    module A (τ : St) (R0 : mod2 B (regs τ sp0Name) ≡ s0) = At τ s0 s0< R0

    -- A register, as the step gives it: its value at τ is the input's.
    record HeldOK (σ τ : St) (r : Reg) (x : Expr) : Set where
      constructor heldok
      field
        h-v : evalS τ x ≡ evalS σ (RegE r)
        h-t : x ∶ regW r
    open HeldOK public

    plain-v : ∀ {sa σ τ} → SpR sa σ τ → ∀ r → plainR sc r ≡ True → HeldOK σ τ r (RegE r)
    plain-v R r h = heldok (cong (λ z → just (mod2 (bits (regW r)) z)) (r-regs R (regName r) h)) tReg

    held-w : ∀ {sa σ τ} → SpR sa σ τ → ∀ r k {x} → lookupNM (regName r) (HT.snd sa) ≡ HM.Just k → atW sc (regW r) k ≡ HM.Just x
           → (mw : HM.Maybe W) → lookupNM (regName r) ws ≡ mw → HM.maybe False (eqW (regW r)) mw ≡ True → HeldOK σ τ r x
    held-w {sa} {σ} {τ} R r k hk hx (HM.Just w) e hw =
      heldok (trans (A.aw-v (A.atW-ok τ (r-sp0 R) (regW r) k hx))
                 (cong just (sym (subst (λ u → mod2 (bits u) (regs σ (regName r)) ≡ mod2 (bits u) (+ s0 ℤ.+ k))
                                        (sym (eqW-sound (regW r) w hw)) (r-fr R (regName r) k w hk e)))))
          (A.aw-t (A.atW-ok τ (r-sp0 R) (regW r) k hx))

    held-fr : ∀ {sa σ τ} → SpR sa σ τ → ∀ r {x} (mk : HM.Maybe ℤ) → lookupNM (regName r) (HT.snd sa) ≡ mk
            → HM.maybe HM.Nothing (atW sc (regW r)) mk ≡ HM.Just x → HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws) ≡ True
            → HeldOK σ τ r x
    held-fr R r (HM.Just k) hk hx hw = held-w R r k hk hx (lookupNM (regName r) ws) refl hw

    held-sp : ∀ {sa σ τ} → SpR sa σ τ → ∀ r {x} → isSpR sc r ≡ True → atW sc (regW r) (HT.fst sa) ≡ HM.Just x
            → eqW (regW r) wsp ≡ True → HeldOK σ τ r x
    held-sp {sa} {σ} {τ} R r isp hx hw =
      heldok (trans (A.aw-v (A.atW-ok τ (r-sp0 R) (regW r) (HT.fst sa) hx))
                 (cong just (sym (trans (cong (λ q → mod2 (bits (regW r)) (regs σ q)) (equality (regName r) spN isp))
                                        (subst (λ u → mod2 (bits u) (regs σ spN) ≡ mod2 (bits u) (+ s0 ℤ.+ HT.fst sa))
                                               (sym (eqW-sound (regW r) wsp hw)) (r-sp R))))))
          (A.aw-t (A.atW-ok τ (r-sp0 R) (regW r) (HT.fst sa) hx))

    held-b : ∀ {sa σ τ} → SpR sa σ τ → ∀ r {x} (b : Bool) → isSpR sc r ≡ b
           → (if b then atW sc (regW r) (HT.fst sa) else HM.maybe HM.Nothing (atW sc (regW r)) (lookupNM (regName r) (HT.snd sa))) ≡ HM.Just x
           → (if b then eqW (regW r) wsp else HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws)) ≡ True
           → HeldOK σ τ r x
    held-b R r True  e hx hw = held-sp R r e hx hw
    held-b {sa} R r False e hx hw = held-fr R r (lookupNM (regName r) (HT.snd sa)) refl hx hw

    held-m : ∀ {sa σ τ} → SpR sa σ τ → ∀ r (m : HM.Maybe Expr) → held sc sa r ≡ m
           → HM.maybe (plainR sc r) (λ _ → heldOk sc ws r) m ≡ True → HeldOK σ τ r (fromMaybe (RegE r) m)
    held-m R r HM.Nothing  hm h = plain-v R r h
    held-m R r (HM.Just x) hm h = held-b R r (isSpR sc r) refl hm h

    held-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ r → regOk sc ws sa r ≡ True → HeldOK σ τ r (val (held sc sa) r)
    held-ok {sa} R r h = held-m R r (held sc sa r) refl h

    -- What is known put in: the input's value, at τ.
    subst-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ e → all (regOk sc ws sa) (regsOf e) ≡ True
             → evalS τ (substWith (held sc sa) e) ≡ evalS σ e
    subst-ok {sa} {σ} {τ} R e h =
      Values.eval-subst (held sc sa) F σ τ (r-mem R) e
        (λ r i → widthOf-sound (h-t (held-ok R r (all-∈R (regOk sc ws sa) (regsOf e) r h i))))
        (λ r i → h-v (held-ok R r (all-∈R (regOk sc ws sa) (regsOf e) r h i)))

    subst-ty : ∀ {sa σ τ} → SpR sa σ τ → ∀ e {w} → e ∶ w → all (regOk sc ws sa) (regsOf e) ≡ True
             → substWith (held sc sa) e ∶ w
    subst-ty {sa} R e te h = subst-t (held sc sa) e te (λ r i → h-t (held-ok R r (all-∈R (regOk sc ws sa) (regsOf e) r h i)))

    -- An expression at a point, rewritten: the input's value, at τ.
    record SubOK (σ τ : St) (sa : SpAt) (e : Expr) (v : ℕ) : Set where
      constructor subok
      field
        s-v : evalS τ (Sx sa e) ≡ just v
        s-t : Sx sa e ∶ widthOf e
    open SubOK public

    sub-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ e {v} → exprOk sc ws sa e ≡ True → evalS σ e ≡ just v → SubOK σ τ sa e v
    sub-ok {sa} {σ} {τ} R e h ev =
      subok (A.simp-ok τ (r-sp0 R) (substWith (held sc sa) e)
                        (subst-ty R e (typedE-ok e (b-&&-l _ _ h)) (b-&&-r _ _ h))
                        (trans (subst-ok R e (b-&&-r _ _ h)) ev))
            (A.simp-t τ (r-sp0 R) (substWith (held sc sa) e) (subst-ty R e (typedE-ok e (b-&&-l _ _ h)) (b-&&-r _ _ h)))

    spSubst-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ e {v} → exprOk sc ws sa e ≡ True
               → (∀ x → In x (pointsM (Sx sa e)) → InFrame s0 x) → evalS σ e ≡ just v
               → (evalS τ (spSubst sc sa e) ≡ just v) × (spSubst sc sa e ∶ widthOf e)
    spSubst-ok {sa} {σ} {τ} R e h fz ev =
      trans (proj₁ (A.mapE-ok τ (r-sp0 R) (Sx sa e) (s-t (sub-ok R e h ev)) fz)) (s-v (sub-ok R e h ev)) ,
      proj₂ (A.mapE-ok τ (r-sp0 R) (Sx sa e) (s-t (sub-ok R e h ev)) fz)

    -- A value known as an address in the frame: sp0 + c.
    valAt-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ e {v c} → exprOk sc ws sa e ≡ True → valAt sc sa e ≡ HM.Just c
             → (∀ x → In x (chainZ (Sx sa e)) → InFrame s0 x) → evalS σ e ≡ just v
             → v ≡ mod2 (bits (widthOf e)) (+ s0 ℤ.+ c)
    valAt-ok {sa} {σ} {τ} R e h hc fz ev =
      just-inj (trans (sym (s-v (sub-ok R e h ev))) (A.slot-val τ (r-sp0 R) (Sx sa e) (s-t (sub-ok R e h ev)) hc fz))

    -- -----------------------------------------------------------------------
    -- A statement's step keeps the relation

    if-c : ∀ (b : Bool) {x y : Bool} → b ≡ True → (if b then x else y) ≡ True → x ≡ True
    if-c True refl h = h

    if-d : ∀ (b : Bool) {x y : Bool} → b ≡ False → (if b then x else y) ≡ True → y ≡ True
    if-d False refl h = h

    plain-ov : ∀ n → plainN n ≡ True → elem n (scOver sc) ≡ False
    plain-ov n p = ||-F-l _ _ (not-T p)

    -- the stack pointer written
    sp-ov : ∀ r n → regName r ≡ spN → elem n (scOver sc) ≡ False → n ∉N lcOverlaps cfg (regName r)
    sp-ov r n hn h = subst (λ (q : List String) → elem n q ≡ False) (trans ov≡ (cong (lcOverlaps cfg) (sym hn))) h

    rel-spset : ∀ {sa σ τ} → SpR sa σ τ → Ok (regs σ) → ∀ r e {v o} → isSpR sc r ≡ True → writeOk cfg sc ws r ≡ True
              → eqW (widthOf e) (regW r) ≡ True → exprOk sc ws sa e ≡ True → valAt sc sa e ≡ HM.Just o
              → (∀ x → In x (chainZ (Sx sa e)) → InFrame s0 x) → evalS σ e ≡ just v → Fits r
              → SpR (o HT., HT.snd sa) (setReg r v σ) τ
    rel-spset {sa} {σ} {τ} R ok r e {v} {o} isp wok hwe hok hc fz ev fit =
      rel (λ n p → trans (r-regs R n p) (sym (frame r v (regs σ) n (sp-ov r n (equality (regName r) spN isp) (plain-ov n p)))))
          (r-mem R)
          (trans (cong (λ q → mod2 B (write r v (regs σ) q)) (sym (equality (regName r) spN isp)))
            (trans (cong (λ u → mod2 (bits u) (write r v (regs σ) (regName r))) (sym (eqW-sound _ _ (if-c (isSpR sc r) isp (b-&&-l _ _ wok)))))
              (trans (write-read r v (regs σ) ok fit (subst (λ (u : W) → v < 2 ^ bits u) (eqW-sound _ _ hwe) (range (mach F σ) (typedE-ok e (b-&&-l _ _ hok)) ev)))
                (trans (valAt-ok R e hok hc fz ev)
                  (cong (λ u → mod2 (bits u) (+ s0 ℤ.+ o)) (trans (eqW-sound _ _ hwe) (eqW-sound _ _ (if-c (isSpR sc r) isp (b-&&-l _ _ wok)))))))))
          (λ n k w hk hw2 → trans (cong (mod2 (bits w)) (frame r v (regs σ) n (sp-ov r n (equality (regName r) spN isp) (r-frov R n k hk))))
                                  (r-fr R n k w hk hw2))
          (r-frov R)
          (r-sp0 R) (r-spq R) (r-okq R)

    -- another register written
    record NonSp (r : Reg) : Set where
      constructor nonsp
      field
        x-ov  : elem (regName r) (scOver sc) ≡ False
        x-sp  : spN ∉N lcOverlaps cfg (regName r)
        x-w   : HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws) ≡ True
        x-sp0 : sp0Name ∉N lcOverlaps cfg (regName r)
    open NonSp public

    record NonSpB (a b c f : Bool) : Set where
      constructor nsb
      field
        nb-a : a ≡ True
        nb-b : b ≡ True
        nb-c : c ≡ True
        nb-f : f ≡ True

    non-b : ∀ r (b : Bool) → b ≡ False
          → ((if b then eqW (regW r) wsp
              else not (elem (regName r) (scOver sc)) && not (elem spN (lcOverlaps cfg (regName r)))
                   && HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws))
             && not (regName r == sp0Name) && not (elem sp0Name (lcOverlaps cfg (regName r)))) ≡ True
          → NonSp r
    and5 : ∀ a b c d f → ((a && b && c) && d && f) ≡ True → NonSpB a b c f
    nsb-to : ∀ r → NonSpB (not (elem (regName r) (scOver sc))) (not (elem spN (lcOverlaps cfg (regName r))))
                          (HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws)) (not (elem sp0Name (lcOverlaps cfg (regName r))))
           → NonSp r
    nsb-to r (nsb a b c f) = nonsp (not-T a) (not-T b) c (not-T f)

    non-b r .False refl h =
      nsb-to r (and5 (not (elem (regName r) (scOver sc))) (not (elem spN (lcOverlaps cfg (regName r))))
                     (HM.maybe False (eqW (regW r)) (lookupNM (regName r) ws)) (not (regName r == sp0Name))
                     (not (elem sp0Name (lcOverlaps cfg (regName r)))) h)

    non-sp : ∀ r → isSpR sc r ≡ False → writeOk cfg sc ws r ≡ True → NonSp r
    non-sp r nsp wok = non-b r (isSpR sc r) nsp wok

    and5 True True True True True refl = nsb refl refl refl refl

    w-of : ∀ r w → HM.maybe False (eqW (regW r)) (HM.Just w) ≡ True → regW r ≡ w
    w-of r w h = eqW-sound (regW r) w h

    -- the register itself, now sp0 + k
    fr-new : ∀ {σ} r e {v k w m} → m ≡ regName r → lookupNM m ws ≡ HM.Just w → NonSp r → Ok (regs σ)
           → eqW (widthOf e) (regW r) ≡ True → e ∶ widthOf e → evalS σ e ≡ just v → Fits r
           → v ≡ mod2 (bits (widthOf e)) (+ s0 ℤ.+ k) → mod2 (bits w) (write r v (regs σ) m) ≡ mod2 (bits w) (+ s0 ℤ.+ k)
    fr-new {σ} r e {v} {k} {w} {m} refl hw2 X ok hwe te ev fit vk =
      subst (λ u → mod2 (bits u) (write r v (regs σ) (regName r)) ≡ mod2 (bits u) (+ s0 ℤ.+ k))
            (w-of r w (subst (λ q → HM.maybe False (eqW (regW r)) q ≡ True) hw2 (x-w X)))
            (trans (write-read r v (regs σ) ok fit (subst (λ (u : W) → v < 2 ^ bits u) (eqW-sound _ _ hwe) (range (mach F σ) te ev)))
                   (trans vk (cong (λ u → mod2 (bits u) (+ s0 ℤ.+ k)) (eqW-sound _ _ hwe))))

    fr-set : ∀ {sa σ τ} → SpR sa σ τ → Ok (regs σ) → ∀ r e {v} → NonSp r → eqW (widthOf e) (regW r) ≡ True
           → exprOk sc ws sa e ≡ True → (∀ x → In x (chainZ (Sx sa e)) → InFrame s0 x) → evalS σ e ≡ just v → Fits r
           → ∀ m k w → ((m ≡ regName r) × (valAt sc sa e ≡ HM.Just k)) ⊎ (lookupNM m (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa)) ≡ HM.Just k)
           → lookupNM m ws ≡ HM.Just w → mod2 (bits w) (write r v (regs σ) m) ≡ mod2 (bits w) (+ s0 ℤ.+ k)
    fr-set R ok r e X hwe hok fz ev fit m k w (inj₁ (hm , hc)) hw2 =
      fr-new r e {k = k} {w = w} hm hw2 X ok hwe (typedE-ok e (b-&&-l _ _ hok)) ev fit (valAt-ok R e {c = k} hok hc fz ev)
    fr-set {sa} {σ} R ok r e {v} X hwe hok fz ev fit m k w (inj₂ hd) hw2 =
      trans (cong (mod2 (bits w)) (frame r v (regs σ) m (proj₁ (lookup-drop (lcOverlaps cfg (regName r)) (HT.snd sa) m hd))))
            (r-fr R m k w (proj₂ (lookup-drop (lcOverlaps cfg (regName r)) (HT.snd sa) m hd)) hw2)

    frov-set : ∀ {sa σ τ} → SpR sa σ τ → ∀ r {mk} → NonSp r → ∀ m k
             → ((m ≡ regName r) × (mk ≡ HM.Just k)) ⊎ (lookupNM m (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa)) ≡ HM.Just k)
             → elem m (scOver sc) ≡ False
    frov-set R r X m k (inj₁ (refl , _)) = x-ov X
    frov-set {sa} R r X m k (inj₂ hd) = r-frov R m k (proj₂ (lookup-drop (lcOverlaps cfg (regName r)) (HT.snd sa) m hd))

    rel-set : ∀ {sa σ τ} → SpR sa σ τ → Ok (regs σ) → ∀ r e {v} → isSpR sc r ≡ False → writeOk cfg sc ws r ≡ True
            → eqW (widthOf e) (regW r) ≡ True → exprOk sc ws sa e ≡ True
            → (∀ x → In x (chainZ (Sx sa e)) → InFrame s0 x) → evalS σ e ≡ just v → Fits r
            → SpR (HT.fst sa HT., setFr (regName r) (valAt sc sa e) (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa))) (setReg r v σ) (setReg r v τ)
    rel-set {sa} {σ} {τ} R ok r e {v} nsp wok hwe hok fz ev fit =
      rel (λ m p → local r v (regs τ) (regs σ) m (r-regs R m p))
          (r-mem R)
          (trans (cong (mod2 B) (frame r v (regs σ) spN (x-sp (non-sp r nsp wok)))) (r-sp R))
          (λ m k w hk hw2 → fr-set R ok r e (non-sp r nsp wok) hwe hok fz ev fit m k w
                                   (lookup-set m (regName r) (valAt sc sa e) (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa)) hk) hw2)
          (λ m k hk → frov-set R r (non-sp r nsp wok) m k
                                   (lookup-set m (regName r) (valAt sc sa e) (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa)) hk))
          (trans (cong (mod2 B) (frame r v (regs τ) sp0Name (x-sp0 (non-sp r nsp wok)))) (r-sp0 R))
          (trans (cong (mod2 B) (frame r v (regs τ) spN (x-sp (non-sp r nsp wok)))) (r-spq R))
          (write-ok r v (regs τ) (r-okq R))

    rel-store : ∀ {sa σ τ} → SpR sa σ τ → ∀ w x v → SpR sa (st (regs σ) (storeAt cp w x v (bytes σ))) (st (regs τ) (storeAt cp w x v (bytes τ)))
    rel-store {sa} {σ} {τ} R w x v =
      rel (r-regs R) (λ a → storeAt-same cp (bytes σ) (bytes τ) (r-mem R) w x v a) (r-sp R) (r-fr R) (r-frov R) (r-sp0 R) (r-spq R) (r-okq R)

    rel-callZ : ∀ {sa σ τ σ′ τ′ c rs tv gs avs ev} → SpR sa σ τ → Keeps c rs → done Wld tv gs avs c σ σ′ ev → SpRel0 s0 (HT.fst sa) σ′ τ′
              → SpR (HT.fst sa HT., dropAll (callGone cfg c rs) (HT.snd sa)) σ′ τ′
    rel-callZ {sa} {σ} {c = c} {rs} R kp d Z =
      rel (z-regs Z) (z-mem Z) (z-sp Z)
          (λ m k w hk hw → trans (cong (mod2 (bits w)) (kp d m (proj₁ (lookup-drop (callGone cfg c rs) (HT.snd sa) m hk))))
                                 (r-fr R m k w (proj₂ (lookup-drop (callGone cfg c rs) (HT.snd sa) m hk)) hw))
          (λ m k hk → r-frov R m k (proj₂ (lookup-drop (callGone cfg c rs) (HT.snd sa) m hk)))
          (z-sp0 Z) (z-spq Z) (z-okq Z)

    -- The results set after a call, alike in both: read from plain
    -- registers, into variables over no name the step holds.
    ResOKs : List Res → Set
    ResOKs rs = ∀ x → In x rs → resOk cfg sc x ≡ True

    ro-plain : ∀ rs → ResOKs rs → ∀ x → In x rs → plainN (regName (resReg x)) ≡ True
    ro-plain rs ok x i = b-&&-l (plainR sc (resReg x)) _ (ok x i)

    ro-sp : ∀ rs → ResOKs rs → ∀ x → In x rs → elem spN (lcOverlaps cfg (regName (resVar x))) ≡ False
    ro-sp rs ok x i = not-T (b-&&-l (not (elem spN (lcOverlaps cfg (regName (resVar x))))) _ (b-&&-r (plainR sc (resReg x)) _ (ok x i)))

    ro-sp0 : ∀ rs → ResOKs rs → ∀ x → In x rs → elem sp0Name (lcOverlaps cfg (regName (resVar x))) ≡ False
    ro-sp0 rs ok x i =
      not-T (b-&&-r (not (elem spN (lcOverlaps cfg (regName (resVar x))))) _ (b-&&-r (plainR sc (resReg x)) _ (ok x i)))

    rel-after : ∀ {sa σ τ} c rs → ResOKs rs → SpR (HT.fst sa HT., dropAll (callGone cfg c rs) (HT.snd sa)) σ τ
              → SpR (HT.fst sa HT., dropAll (callGone cfg c rs) (HT.snd sa)) (afterCall rs σ) (afterCall rs τ)
    rel-after {sa} {σ} {τ} c rs ok R =
      rel (λ m p → put-same (λ n → plainN n ≡ True) τ σ rs τ σ (λ x i → r-regs R (regName (resReg x)) (ro-plain rs ok x i)) (r-regs R) m p)
          (λ a → trans (cong (λ b → b a) (put-bytes σ rs σ)) (trans (r-mem R a) (sym (cong (λ b → b a) (put-bytes τ rs τ)))))
          (trans (cong (mod2 B) (put-frame σ rs σ spN (ro-sp rs ok))) (r-sp R))
          (λ m k w hk hw → trans (cong (mod2 (bits w)) (put-frame σ rs σ m (gone-res cfg c rs m (proj₁ (lookup-drop (callGone cfg c rs) (HT.snd sa) m hk)))))
                                 (r-fr R m k w hk hw))
          (r-frov R)
          (trans (cong (mod2 B) (put-frame τ rs τ sp0Name (ro-sp0 rs ok))) (r-sp0 R))
          (trans (cong (mod2 B) (put-frame τ rs τ spN (ro-sp rs ok))) (r-spq R))
          (put-ok τ rs τ (r-okq R))

    -- -----------------------------------------------------------------------
    -- A statement

    Fz : List ℤ → Set
    Fz xs = ∀ x → In x xs → InFrame s0 x

    fz-l : ∀ xs ys → Fz (xs ++ ys) → Fz xs
    fz-l xs ys h x i = h x (in-++l xs ys i)

    fz-r : ∀ xs ys → Fz (xs ++ ys) → Fz ys
    fz-r xs ys h x i = h x (in-++r xs ys i)

    ff : ∀ {A : Set} → False ≡ True → A
    ff ()

    if-T : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ True → (if b then x else y) ≡ x
    if-T True refl = refl

    if-F : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ False → (if b then x else y) ≡ y
    if-F False refl = refl

    argS : SpAt → List Arg → List Arg
    argS sa args = HL.map (λ a → MkArg (argReg a) (spSubst sc sa (argVal a))) args

    -- The depth's argument evaluates to the depth.
    sp-eval : ∀ τ o → evalAll τ (HL.map argVal (atSpArg o ∷ [])) ≡ just (depthV o ∷ [])
    sp-eval τ o = refl

    args-ok : ∀ {sa σ τ} → SpR sa σ τ → ∀ (args extra : List Arg) {avs ex} → all (λ a → exprOk sc ws sa (argVal a)) args ≡ True
            → Fz (ptsL sa (HL.map argVal args)) → evalAll σ (HL.map argVal args) ≡ just avs
            → evalAll τ (HL.map argVal extra) ≡ just ex
            → evalAll τ (HL.map argVal (argS sa args ++ extra)) ≡ just (avs ++ˡ ex)
    args-c : ∀ {sa σ τ} → SpR sa σ τ → ∀ (a : Arg) (args extra : List Arg) {avs ex}
           → (exprOk sc ws sa (argVal a) && all (λ a → exprOk sc ws sa (argVal a)) args) ≡ True
           → Fz (pointsM (Sx sa (argVal a)) ++ ptsL sa (HL.map argVal args))
           → (m : Maybe ℕ) → evalS σ (argVal a) ≡ m → (ms : Maybe (List ℕ)) → evalAll σ (HL.map argVal args) ≡ ms
           → (m >>= λ v → ms >>= λ vs → just (v ∷ vs)) ≡ just avs
           → evalAll τ (HL.map argVal extra) ≡ just ex
           → evalAll τ (HL.map argVal (argS sa (a ∷ args) ++ extra)) ≡ just (avs ++ˡ ex)
    args-ok R [] extra hok fz refl hx = hx
    args-ok {sa} {σ} R (a ∷ args) extra hok fz ev hx =
      args-c R a args extra hok fz (evalS σ (argVal a)) refl (evalAll σ (HL.map argVal args)) refl ev hx
    args-c {sa} {σ} {τ} R a args extra {ex = ex} hok fz (just v) e1 (just vs) e2 refl hx =
      trans (cong (λ m → m >>= λ v′ → evalAll τ (HL.map argVal (argS sa args ++ extra)) >>= λ vs′ → just (v′ ∷ vs′))
                  (proj₁ (spSubst-ok R (argVal a) (b-&&-l (exprOk sc ws sa (argVal a)) (all (λ a → exprOk sc ws sa (argVal a)) args) hok) (fz-l (pointsM (Sx sa (argVal a))) _ fz) e1)))
            (cong (λ ms → ms >>= λ vs′ → just (v ∷ vs′))
                  (args-ok R args extra (b-&&-r (exprOk sc ws sa (argVal a)) (all (λ a → exprOk sc ws sa (argVal a)) args) hok) (fz-r (pointsM (Sx sa (argVal a))) _ fz) e2 hx))
    args-c R a args extra hok fz (just v) e1 nothing e2 () hx
    args-c R a args extra hok fz nothing e1 ms e2 () hx

    record Out1 (sa2 : SpAt) (σ′ τ : St) (s′ : Stmt) (ev : List Event) : Set where
      constructor out1
      field
        o-τ  : St
        o-ev : List Event
        o-x  : O.Exec1 τ s′ o-τ o-ev
        o-e  : EvSp ev o-ev
        o-r  : SpR sa2 σ′ o-τ
    open Out1 public

    step-ns : ∀ sa r e → isSpR sc r ≡ False
            → spStep cfg sc sa (Assign r e) ≡ HM.Just (HT.fst sa HT., setFr (regName r) (valAt sc sa e) (dropAll (lcOverlaps cfg (regName r)) (HT.snd sa)))
    step-ns sa r e h = if-F (isSpR sc r) h

    sim-store : ∀ {sa σ τ} → SpR sa σ τ → ∀ a e x v
              → (evalS τ (spSubst sc sa a) ≡ just x) × (spSubst sc sa a ∶ widthOf a)
              → (evalS τ (spSubst sc sa e) ≡ just v) × (spSubst sc sa e ∶ widthOf e)
              → Out1 sa (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) τ (Store (spSubst sc sa a) (spSubst sc sa e)) []
    sim-store {sa} {σ} {τ} R a e x v SA SE =
      out1 (st (regs τ) (storeAt cp (bits (widthOf (spSubst sc sa e))) x v (bytes τ))) []
           (xStore (proj₁ SA) (proj₁ SE))
           ev-[]
           (subst (λ u → SpR sa (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) (st (regs τ) (storeAt cp (bits u) x v (bytes τ))))
                  (sym (widthOf-sound (proj₂ SE)))
                  (rel-store R (bits (widthOf e)) x v))

    -- Where each argument goes: the same, and the depth's.
    argRegs-sp : ∀ sa (args : List Arg) x → HL.map argReg (argS sa args ++ (x ∷ [])) ≡ HL.map argReg args ++ˡ (argReg x ∷ [])
    argRegs-sp sa []       x = refl
    argRegs-sp sa (a ∷ as) x = cong (argReg a ∷_) (argRegs-sp sa as x)

    -- What the output's call gives: what the input's does, and the depth.
    gs-out : ∀ sa tv (args : List Arg) avs x → L.length avs ≡ L.length (HL.map argReg args)
           → callGs cfg tv (argS sa args ++ (atSpArg (HT.fst sa) ∷ [])) (avs ++ˡ (x ∷ [])) ≡ callGs cfg tv args avs ++ˡ (spArgR ∷ [])
    gs-out sa tv args avs x len =
      trans (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z (avs ++ˡ (x ∷ []))) (argRegs-sp sa args (atSpArg (HT.fst sa))))
            (callRegs-snoc (sigAt (lcSigs cfg) tv) (HL.map argReg args) avs spArgR x refl len)

    gv-out : ∀ {sa σ τ} → SpR sa σ τ → ∀ tv (args : List Arg) avs x → L.length avs ≡ L.length (HL.map argReg args)
           → callGv cfg (regs τ) tv (argS sa args ++ (atSpArg (HT.fst sa) ∷ [])) (avs ++ˡ (x ∷ [])) ≡ callGv cfg (regs σ) tv args avs ++ˡ (x ∷ [])
    gv-out {sa} {σ} {τ} R tv args avs x len =
      trans (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs τ) z (avs ++ˡ (x ∷ []))) (argRegs-sp sa args (atSpArg (HT.fst sa))))
        (trans (callVals-snoc (sigAt (lcSigs cfg) tv) (regs τ) (HL.map argReg args) avs spArgR x refl len)
               (cong (_++ˡ (x ∷ [])) (callVals-cong (sigAt (lcSigs cfg) tv) (regs τ) (regs σ) (HL.map argReg args) avs
                                        (λ ps e p i _ → cong (mod2 (bits (regW p))) (r-regs R (regName p) (sigPlain tv ps p e i))))))

    -- A call, told its depth (any x: its value stays folded).
    call-out : ∀ {sa σ τ σ′ t c args rs tv avs ev x} → SpR sa σ τ → Keeps c rs → ResOKs rs
             → O.evalS τ (spSubst sc sa t) ≡ just tv
             → O.evalAll τ (HL.map argVal (argS sa args ++ (atSpArg (HT.fst sa) ∷ []))) ≡ just (avs ++ˡ (x ∷ []))
             → L.length avs ≡ L.length (HL.map argReg args)
             → done Wld tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev → (∀ y → In y rs → Fits (resVar y))
             → Σ St (λ τ′ → done Wld′ tv (callGs cfg tv args avs ++ˡ (spArgR ∷ [])) (callGv cfg (regs σ) tv args avs ++ˡ (x ∷ [])) c τ τ′ ev
                            × SpRel0 s0 (HT.fst sa) σ′ τ′)
             → Out1 (HT.fst sa HT., dropAll (callGone cfg c rs) (HT.snd sa)) (afterCall rs σ′) τ (Call (spSubst sc sa t) c (argS sa args ++ (atSpArg (HT.fst sa) ∷ [])) rs) ev
    call-out {sa} {σ} {τ} {c = c} {args} {rs} {tv = tv} {avs} {ev} {x} R kp ok et ea len d fr (τ′ , d₂ , Z) =
      out1 (afterCall rs τ′) ev
           (xCall et ea (subst₂ (λ g v → done Wld′ tv g v c τ τ′ ev) (sym (gs-out sa tv args avs x len)) (sym (gv-out R tv args avs x len)) d₂) fr)
           refl (rel-after c rs ok (rel-callZ R kp d Z))

    -- A call cut inside, told its depth: cut alike.
    call-cut2 : ∀ {sa σ τ t c args tv avs ev x} → SpR sa σ τ
              → O.evalS τ (spSubst sc sa t) ≡ just tv
              → O.evalAll τ (HL.map argVal (argS sa args ++ (atSpArg (HT.fst sa) ∷ []))) ≡ just (avs ++ˡ (x ∷ []))
              → L.length avs ≡ L.length (HL.map argReg args)
              → cut Wld′ tv (callGs cfg tv args avs ++ˡ (spArgR ∷ [])) (callGv cfg (regs σ) tv args avs ++ˡ (x ∷ [])) c τ ev
              → ∀ rs → O.Cut1 τ (Call (spSubst sc sa t) c (argS sa args ++ (atSpArg (HT.fst sa) ∷ [])) rs) ev
    call-cut2 {sa} {σ} {τ} {t} {c} {args} {tv} {avs} {ev} {x} R et ea len k rs =
      xCallCut et ea (subst₂ (λ g v → cut Wld′ tv g v c τ ev) (sym (gs-out sa tv args avs x len)) (sym (gv-out R tv args avs x len)) k)

    call-cut : ∀ {sa σ τ t c args rs ev} → SpR sa σ τ → Ok (regs σ) → stmtOk cfg sc ws sa (Call t c args rs) ≡ True → Fz (stmtPts sa (Call t c args rs))
             → NoSp (HL.map argReg args) → ToldCut c → Cut1 σ (Call t c args rs) ev
             → O.Cut1 τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) (Call t c args rs))) ev
    call-cut {sa} {σ} {τ} {t} {c} {args} {rs} {ev} R ok hok′ fz nsp tc (xCallCut {tv = tv} {avs = avs} et ea k) =
      call-cut2 {sa} {σ} {τ} {t} {c} {args} {x = depthV (HT.fst sa)} R
        (proj₁ (spSubst-ok R t (b-&&-l (exprOk sc ws sa t) (all (λ a → exprOk sc ws sa (argVal a)) args) (b-&&-l (exprOk sc ws sa t && all (λ a → exprOk sc ws sa (argVal a)) args) (all (resOk cfg sc) rs) hok′)) (fz-l (pointsM (Sx sa t)) _ (fz-l (ptsL sa (t ∷ HL.map argVal args)) [] fz)) et))
        (args-ok R args (atSpArg (HT.fst sa) ∷ []) (b-&&-r (exprOk sc ws sa t) (all (λ a → exprOk sc ws sa (argVal a)) args) (b-&&-l (exprOk sc ws sa t && all (λ a → exprOk sc ws sa (argVal a)) args) (all (resOk cfg sc) rs) hok′))
                 (fz-r (pointsM (Sx sa t)) _ (fz-l (ptsL sa (t ∷ HL.map argVal args)) [] fz)) ea (sp-eval τ (HT.fst sa)))
        (sl-len (sl-trans (sl-args args) (eval-len cfg F RF Wld σ (HL.map argVal args) avs ea)))
        (tc {s0 = s0} {o = HT.fst sa} (nsp-call (sigAt (lcSigs cfg) tv) (HL.map argReg args) avs nsp)
            (sl-call (sigAt (lcSigs cfg) tv) (regs σ) (HL.map argReg args) avs (sl-trans (sl-args args) (eval-len cfg F RF Wld σ (HL.map argVal args) avs ea)))
            (rel0 (r-regs R) (r-mem R) (r-sp R) (r-sp0 R) (r-spq R) ok (r-okq R)) k) rs

    sim-ns : ∀ {sa σ τ σ′ ev} s ss → SpR sa σ τ → Ok (regs σ) → isSpSet sc s ≡ False → stmtOk cfg sc ws sa s ≡ True
           → Fz (stmtPts sa s) → AllFrame (s ∷ ss) → Exec1 σ s σ′ ev
           → Out1 (fromMaybe sa (spStep cfg sc sa s)) σ′ τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) ev
    sim-ns {sa} {σ} {τ} (Assign r e) ss R ok nsp hok fz af (xAssign {v = v} ev fit) =
      subst (λ q → Out1 (fromMaybe sa q) (setReg r v σ) τ (Assign r (spSubst sc sa e)) [])
            (sym (step-ns sa r e nsp))
            (out1 (setReg r v τ) []
                  (xAssign (proj₁ (spSubst-ok R e (b-&&-l (exprOk sc ws sa e) (eqW (widthOf e) (regW r)) (b-&&-r (writeOk cfg sc ws r) _ hok))
                                     (fz-l (pointsM (Sx sa e)) [] (fz-l (ptsL sa (e ∷ [])) (chainZ (Sx sa e)) fz)) ev)) fit)
                  ev-[]
                  (rel-set R ok r e nsp (b-&&-l (writeOk cfg sc ws r) _ hok) (b-&&-r (exprOk sc ws sa e) (eqW (widthOf e) (regW r)) (b-&&-r (writeOk cfg sc ws r) _ hok)) (b-&&-l (exprOk sc ws sa e) (eqW (widthOf e) (regW r)) (b-&&-r (writeOk cfg sc ws r) _ hok))
                           (fz-r (ptsL sa (e ∷ [])) (chainZ (Sx sa e)) fz) ev fit))
    sim-ns {sa} {σ} {τ} (Store a e) ss R ok nsp hok fz af (xStore {x = x} {v = v} ea ee) =
      sim-store R a e x v
        (spSubst-ok R a (b-&&-l (exprOk sc ws sa a) (exprOk sc ws sa e) hok) (fz-l (pointsM (Sx sa a)) _ (fz-l (ptsL sa (a ∷ e ∷ [])) [] fz)) ea)
        (spSubst-ok R e (b-&&-r (exprOk sc ws sa a) (exprOk sc ws sa e) hok) (fz-l (pointsM (Sx sa e)) [] (fz-r (pointsM (Sx sa a)) _ (fz-l (ptsL sa (a ∷ e ∷ [])) [] fz))) ee)
    sim-ns {sa} {σ} {τ} (Call t c args rs) ss R ok nsp hok′ fz ((nsa , cf) , _) (xCall {tv = tv} {avs = avs} et ea d fr) =
      call-out {sa} {σ} {τ} {t = t} {c = c} {args = args} {rs = rs} {tv = tv} {avs = avs} {x = depthV (HT.fst sa)} R (proj₁ (proj₂ (proj₂ cf))) (allB-in (resOk cfg sc) rs (b-&&-r (exprOk sc ws sa t && all (λ a → exprOk sc ws sa (argVal a)) args) (all (resOk cfg sc) rs) hok′))
        (proj₁ (spSubst-ok R t (b-&&-l (exprOk sc ws sa t) (all (λ a → exprOk sc ws sa (argVal a)) args) (b-&&-l (exprOk sc ws sa t && all (λ a → exprOk sc ws sa (argVal a)) args) (all (resOk cfg sc) rs) hok′)) (fz-l (pointsM (Sx sa t)) _ (fz-l (ptsL sa (t ∷ HL.map argVal args)) [] fz)) et))
        (args-ok R args (atSpArg (HT.fst sa) ∷ []) (b-&&-r (exprOk sc ws sa t) (all (λ a → exprOk sc ws sa (argVal a)) args) (b-&&-l (exprOk sc ws sa t && all (λ a → exprOk sc ws sa (argVal a)) args) (all (resOk cfg sc) rs) hok′))
                 (fz-r (pointsM (Sx sa t)) _ (fz-l (ptsL sa (t ∷ HL.map argVal args)) [] fz)) ea (sp-eval τ (HT.fst sa)))
        (sl-len (sl-trans (sl-args args) (eval-len cfg F RF Wld σ (HL.map argVal args) avs ea)))
        d fr (proj₁ cf {s0 = s0} {o = HT.fst sa} (nsp-call (sigAt (lcSigs cfg) tv) (HL.map argReg args) avs nsa)
             (sl-call (sigAt (lcSigs cfg) tv) (regs σ) (HL.map argReg args) avs (sl-trans (sl-args args) (eval-len cfg F RF Wld σ (HL.map argVal args) avs ea)))
             (rel0 (r-regs R) (r-mem R) (r-sp R) (r-sp0 R) (r-spq R) ok (r-okq R)) d)
    sim-ns (Comment _) ss R ok nsp hok fz af xComment = out1 _ [] xComment ev-[] R
    sim-ns (Intrinsic _) ss R ok nsp hok fz af xIntrinsic = out1 _ [] xIntrinsic ev-[] R

    -- the stack pointer's write: dropped, its value now known
    fmap-j : ∀ (sa : SpAt) (m : HM.Maybe ℤ) {sa2} → fmap (λ o → (o HT., HT.snd sa)) m ≡ HM.Just sa2
           → Σ ℤ (λ o → (m ≡ HM.Just o) × (sa2 ≡ (o HT., HT.snd sa)))
    fmap-j sa (HM.Just o) refl = o , refl , refl

    sim-sp2 : ∀ {sa σ τ sa2} → SpR sa σ τ → Ok (regs σ) → ∀ r e {v} → isSpR sc r ≡ True
            → (writeOk cfg sc ws r && exprOk sc ws sa e && eqW (widthOf e) (regW r)) ≡ True
            → Fz (stmtPts sa (Assign r e)) → Σ ℤ (λ o → (valAt sc sa e ≡ HM.Just o) × (sa2 ≡ (o HT., HT.snd sa)))
            → evalS σ e ≡ just v → Fits r → SpR sa2 (setReg r v σ) τ × (_≡_ {A = List Event} [] [])
    sim-sp2 {sa} R ok r e isp hok fz (o , hc , refl) ev fit =
      rel-spset R ok r e isp (b-&&-l (writeOk cfg sc ws r) _ hok)
                (b-&&-r (exprOk sc ws sa e) (eqW (widthOf e) (regW r)) (b-&&-r (writeOk cfg sc ws r) _ hok))
                (b-&&-l (exprOk sc ws sa e) (eqW (widthOf e) (regW r)) (b-&&-r (writeOk cfg sc ws r) _ hok))
                hc (fz-r (ptsL sa (e ∷ [])) (chainZ (Sx sa e)) fz) ev fit ,
      refl

    sim-sp : ∀ {sa σ τ σ′ ev sa2} s → SpR sa σ τ → Ok (regs σ) → isSpSet sc s ≡ True → stmtOk cfg sc ws sa s ≡ True
           → Fz (stmtPts sa s) → spStep cfg sc sa s ≡ HM.Just sa2 → Exec1 σ s σ′ ev
           → SpR sa2 σ′ τ × (ev ≡ [])
    sim-sp {sa} {σ} {τ} (Assign r e) R ok isp hok fz hs (xAssign ev fit) =
      sim-sp2 R ok r e isp hok fz (fmap-j sa (valAt sc sa e) (trans (sym (if-T (isSpR sc r) isp)) hs)) ev fit
    sim-sp (Store _ _) R ok () hok fz hs x
    sim-sp (Call _ _ _ _) R ok () hok fz hs x
    sim-sp (Comment _) R ok () hok fz hs x
    sim-sp (Intrinsic _) R ok () hok fz hs x

    -- the registers stay a register file's
    ok-step : ∀ {σ σ′ ev} s ss → AllFrame (s ∷ ss) → Ok (regs σ) → Exec1 σ s σ′ ev → Ok (regs σ′)
    ok-step {σ} (Assign r e) ss af ok (xAssign {v = v} _ _) = write-ok r v (regs σ) ok
    ok-step (Store _ _) ss af ok (xStore _ _) = ok
    ok-step {σ} (Call _ _ _ rs) ss ((_ , cf) , _) ok (xCall {σ′ = σc} _ _ d _) = put-ok σc rs σc (proj₂ (proj₂ (proj₂ cf)) d ok)
    ok-step (Comment _) ss af ok xComment = ok
    ok-step (Intrinsic _) ss af ok xIntrinsic = ok

    af-tail : ∀ s ss → AllFrame (s ∷ ss) → AllFrame ss
    af-tail (Assign _ _) ss af       = af
    af-tail (Store _ _) ss af        = af
    af-tail (Call _ _ _ _) ss (_ , af) = af
    af-tail Ret ss af                = af
    af-tail (Goto _) ss af           = af
    af-tail (IfGoto _ _) ss af       = af
    af-tail (Switch _ _) ss af       = af
    af-tail (Intrinsic _) ss af      = af
    af-tail (Comment _) ss af        = af
    af-tail (Todo _ _) ss af         = af

    -- -----------------------------------------------------------------------
    -- A block's statements

    record OutS (t : Term) (p : List Stmt HT.× SpAt) (σ′ τ : St) (ev : List Event) : Set where
      constructor outs
      field
        s-τ   : St
        s-ev  : List Event
        s-x   : O.Exec τ (HT.fst p) s-τ s-ev
        s-e   : EvSp ev s-ev
        s-r   : SpR (HT.snd p) σ′ s-τ
        s-ok  : Ok (regs σ′)
        s-tok : stmtsOk cfg sc ws offs (HT.snd p) [] t ≡ True
        s-fz  : Fz (termPts (HT.snd p) t)
    open OutS public

    stmts-sim : ∀ ss t {sa σ τ σ′ ev} → SpR sa σ τ → Ok (regs σ) → stmtsOk cfg sc ws offs sa ss t ≡ True
              → Fz (stmtsPts sa ss t) → AllFrame ss → Exec σ ss σ′ ev
              → OutS t (rewriteStmts cfg sc sa ss) σ′ τ ev
    stmts-m : ∀ s ss t {sa σ τ σ′ σ″ e e′} (m : HM.Maybe SpAt) → spStep cfg sc sa s ≡ m → SpR sa σ τ → Ok (regs σ)
            → (stmtOk cfg sc ws sa s && HM.maybe False (λ sa2 → stmtsOk cfg sc ws offs sa2 ss t) m) ≡ True
            → Fz (stmtPts sa s ++ HM.maybe [] (λ sa2 → stmtsPts sa2 ss t) m) → AllFrame (s ∷ ss)
            → Exec1 σ s σ′ e → Exec σ′ ss σ″ e′
            → OutS t (rewriteStmts cfg sc sa (s ∷ ss)) σ″ τ (e ++ˡ e′)
    stmts-b : ∀ s ss t {sa σ τ σ′ σ″ e e′} sa2 → spStep cfg sc sa s ≡ HM.Just sa2 → (b : Bool) → isSpSet sc s ≡ b
            → SpR sa σ τ → Ok (regs σ) → stmtOk cfg sc ws sa s ≡ True → stmtsOk cfg sc ws offs sa2 ss t ≡ True
            → Fz (stmtPts sa s) → Fz (stmtsPts sa2 ss t) → AllFrame (s ∷ ss)
            → Exec1 σ s σ′ e → Exec σ′ ss σ″ e′
            → OutS t (rewriteStmts cfg sc sa (s ∷ ss)) σ″ τ (e ++ˡ e′)

    stmts-t : ∀ s ss t {σ′ τ σ″ e e′} sa2 → SpR sa2 σ′ τ × (e ≡ []) → Ok (regs σ′) → stmtsOk cfg sc ws offs sa2 ss t ≡ True
            → Fz (stmtsPts sa2 ss t) → AllFrame ss → Exec σ′ ss σ″ e′
            → OutS t (rewriteStmts cfg sc sa2 ss) σ″ τ (e ++ˡ e′)
    stmts-t s ss t sa2 (R2 , refl) ok h2 f2 af xs = stmts-sim ss t R2 ok h2 f2 af xs

    stmts-n2 : ∀ {t ss sa2 σ′ τ σ″ e e′ s′} → (O : Out1 sa2 σ′ τ s′ e) → OutS t (rewriteStmts cfg sc sa2 ss) σ″ (o-τ O) e′
             → OutS t (consS s′ (rewriteStmts cfg sc sa2 ss)) σ″ τ (e ++ˡ e′)
    stmts-n2 O Q = outs (s-τ Q) (o-ev O ++ˡ s-ev Q) (xCons (o-x O) (s-x Q)) (ev-++ (o-e O) (s-e Q)) (s-r Q) (s-ok Q) (s-tok Q) (s-fz Q)

    stmts-n : ∀ s ss t {sa σ′ τ σ″ e e′} sa2 → Out1 sa2 σ′ τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) e
            → Ok (regs σ′) → stmtsOk cfg sc ws offs sa2 ss t ≡ True
            → Fz (stmtsPts sa2 ss t) → AllFrame ss → Exec σ′ ss σ″ e′
            → OutS t (consS (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) (rewriteStmts cfg sc sa2 ss)) σ″ τ (e ++ˡ e′)
    stmts-n s ss t {sa} sa2 O ok h2 f2 af xs = stmts-n2 {t} {ss} {sa2} O (stmts-sim ss t (o-r O) ok h2 f2 af xs)

    stmts-sim [] t {sa} {σ} {τ} R ok hok fz af xNil = outs τ [] xNil ev-[] R ok hok fz
    stmts-sim (s ∷ ss) t {sa} R ok hok fz af (xCons x1 xs) =
      stmts-m s ss t (spStep cfg sc sa s) refl R ok hok fz af x1 xs

    stmts-m s ss t HM.Nothing hm R ok hok fz af x1 xs =
      ff (b-&&-r (stmtOk cfg sc ws _ s) False hok)
    stmts-m s ss t {sa} (HM.Just sa2) hm R ok hok fz af x1 xs =
      stmts-b s ss t sa2 hm (isSpSet sc s) refl R ok
              (b-&&-l (stmtOk cfg sc ws sa s) (stmtsOk cfg sc ws offs sa2 ss t) hok)
              (b-&&-r (stmtOk cfg sc ws sa s) (stmtsOk cfg sc ws offs sa2 ss t) hok)
              (fz-l (stmtPts sa s) (stmtsPts sa2 ss t) fz) (fz-r (stmtPts sa s) (stmtsPts sa2 ss t) fz) af x1 xs

    stmts-b s ss t {sa} {σ} {τ} {σ′} {σ″} {e} {e′} sa2 hs True hb R ok h1 h2 f1 f2 af x1 xs =
      subst (λ p → OutS t p σ″ τ (e ++ˡ e′))
            (sym (trans (if-T (isSpSet sc s) hb) (cong (λ q → rewriteStmts cfg sc (fromMaybe sa q) ss) hs)))
            (stmts-t s ss t sa2 (sim-sp s R ok hb h1 f1 hs x1) (ok-step s ss af ok x1) h2 f2 (af-tail s ss af) xs)
    stmts-b s ss t {sa} {σ} {τ} {σ′} {σ″} {e} {e′} sa2 hs False hb R ok h1 h2 f1 f2 af x1 xs =
      subst (λ p → OutS t p σ″ τ (e ++ˡ e′))
            (sym (trans (if-F (isSpSet sc s) hb)
                        (cong (λ q → consS (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) (rewriteStmts cfg sc (fromMaybe sa q) ss)) hs)))
            (stmts-n s ss t {sa} sa2
                     (subst (λ q → Out1 (fromMaybe sa q) σ′ τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) e) hs
                            (sim-ns s ss R ok hb h1 f1 af x1))
                     (ok-step s ss af ok x1) h2 f2 (af-tail s ss af) xs)

    -- -----------------------------------------------------------------------
    -- A block's statements, cut inside a call

    CutS : (List Stmt HT.× SpAt) → St → List Event → Set
    CutS p τ ev = O.ExecCut τ (HT.fst p) ev

    sp-call : ∀ {t c args rs} → isSpSet sc (Call t c args rs) ≡ True → ∀ {A : Set} → A
    sp-call ()

    sp-nocut : ∀ {σ s ev} → isSpSet sc s ≡ True → Cut1 σ s ev → ∀ {A : Set} → A
    sp-nocut h (xCallCut {t = t} {c} {args} {rs} et ea k) = sp-call {t} {c} {args} {rs} h

    ns-cut : ∀ {sa σ τ ev} s ss → SpR sa σ τ → Ok (regs σ) → stmtOk cfg sc ws sa s ≡ True → Fz (stmtPts sa s) → AllFrame (s ∷ ss) → Cut1 σ s ev
           → O.Cut1 τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) ev
    ns-cut (Call t c args rs) ss R ok h f ((nsa , cf) , _) k = call-cut R ok h f nsa (proj₁ (proj₂ cf)) k
    ns-cut (Assign _ _) ss R ok h f af ()
    ns-cut (Store _ _) ss R ok h f af ()
    ns-cut (Comment _) ss R ok h f af ()
    ns-cut (Intrinsic _) ss R ok h f af ()

    here-c : ∀ {τ s′ ev} (p : List Stmt HT.× SpAt) → O.Cut1 τ s′ ev → CutS (consS s′ p) τ ev
    here-c (ss′ HT., sa′) k = cHere k

    cons-c : ∀ {sa2 σ′ τ s′ e e′} (p : List Stmt HT.× SpAt) (Q : Out1 sa2 σ′ τ s′ e) → CutS p (o-τ Q) e′ → CutS (consS s′ p) τ (e ++ˡ e′)
    cons-c {τ = τ} {s′} {e′ = e′} (ss′ HT., sa′) Q c = subst (λ z → O.ExecCut τ (s′ ∷ ss′) (z ++ˡ e′)) (sym (o-e Q)) (cThere (o-x Q) c)

    mutual
      stmts-cut : ∀ ss t {sa σ τ ev} → SpR sa σ τ → Ok (regs σ) → stmtsOk cfg sc ws offs sa ss t ≡ True
                → Fz (stmtsPts sa ss t) → AllFrame ss → ExecCut σ ss ev → CutS (rewriteStmts cfg sc sa ss) τ ev
      stmts-cut (s ∷ ss) t {sa} R ok hok fz af c = stmts-mc s ss t (spStep cfg sc sa s) refl R ok hok fz af c

      stmts-mc : ∀ s ss t {sa σ τ ev} (m : HM.Maybe SpAt) → spStep cfg sc sa s ≡ m → SpR sa σ τ → Ok (regs σ)
               → (stmtOk cfg sc ws sa s && HM.maybe False (λ sa2 → stmtsOk cfg sc ws offs sa2 ss t) m) ≡ True
               → Fz (stmtPts sa s ++ HM.maybe [] (λ sa2 → stmtsPts sa2 ss t) m) → AllFrame (s ∷ ss)
               → ExecCut σ (s ∷ ss) ev → CutS (rewriteStmts cfg sc sa (s ∷ ss)) τ ev
      stmts-mc s ss t HM.Nothing hm R ok hok fz af c = ff (b-&&-r (stmtOk cfg sc ws _ s) False hok)
      stmts-mc s ss t {sa} (HM.Just sa2) hm R ok hok fz af c =
        stmts-bc s ss t sa2 hm (isSpSet sc s) refl R ok
                 (b-&&-l (stmtOk cfg sc ws sa s) (stmtsOk cfg sc ws offs sa2 ss t) hok)
                 (b-&&-r (stmtOk cfg sc ws sa s) (stmtsOk cfg sc ws offs sa2 ss t) hok)
                 (fz-l (stmtPts sa s) (stmtsPts sa2 ss t) fz) (fz-r (stmtPts sa s) (stmtsPts sa2 ss t) fz) af c

      stmts-bc : ∀ s ss t {sa σ τ ev} sa2 → spStep cfg sc sa s ≡ HM.Just sa2 → (b : Bool) → isSpSet sc s ≡ b
               → SpR sa σ τ → Ok (regs σ) → stmtOk cfg sc ws sa s ≡ True → stmtsOk cfg sc ws offs sa2 ss t ≡ True
               → Fz (stmtPts sa s) → Fz (stmtsPts sa2 ss t) → AllFrame (s ∷ ss)
               → ExecCut σ (s ∷ ss) ev → CutS (rewriteStmts cfg sc sa (s ∷ ss)) τ ev
      stmts-bc s ss t sa2 hs True hb R ok h1 h2 f1 f2 af (cHere k) = sp-nocut hb k
      stmts-bc s ss t {sa} {σ} {τ} {ev} sa2 hs True hb R ok h1 h2 f1 f2 af (cThere x1 xs) =
        subst (λ p → CutS p τ ev)
              (sym (trans (if-T (isSpSet sc s) hb) (cong (λ q → rewriteStmts cfg sc (fromMaybe sa q) ss) hs)))
              (stmts-tc ss t sa2 (sim-sp s R ok hb h1 f1 hs x1) (ok-step s ss af ok x1) h2 f2 (af-tail s ss af) xs)
      stmts-bc s ss t {sa} {σ} {τ} {ev} sa2 hs False hb R ok h1 h2 f1 f2 af (cHere k) =
        subst (λ p → CutS p τ ev)
              (sym (trans (if-F (isSpSet sc s) hb)
                          (cong (λ q → consS (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) (rewriteStmts cfg sc (fromMaybe sa q) ss)) hs)))
              (here-c (rewriteStmts cfg sc sa2 ss) (ns-cut s ss R ok h1 f1 af k))
      stmts-bc s ss t {sa} {σ} {τ} {ev} sa2 hs False hb R ok h1 h2 f1 f2 af (cThere {σ′ = σ′} {e = e} x1 xs) =
        subst (λ p → CutS p τ ev)
              (sym (trans (if-F (isSpSet sc s) hb)
                          (cong (λ q → consS (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) (rewriteStmts cfg sc (fromMaybe sa q) ss)) hs)))
              (stmts-nc ss t sa2
                        (subst (λ q → Out1 (fromMaybe sa q) σ′ τ (withDepth (HT.fst sa) (mapStmtE (spSubst sc sa) s)) e) hs
                               (sim-ns s ss R ok hb h1 f1 af x1))
                        (ok-step s ss af ok x1) h2 f2 (af-tail s ss af) xs)

      stmts-tc : ∀ ss t {σ′ τ e e′} sa2 → SpR sa2 σ′ τ × (e ≡ []) → Ok (regs σ′) → stmtsOk cfg sc ws offs sa2 ss t ≡ True
               → Fz (stmtsPts sa2 ss t) → AllFrame ss → ExecCut σ′ ss e′ → CutS (rewriteStmts cfg sc sa2 ss) τ (e ++ˡ e′)
      stmts-tc ss t sa2 (R2 , refl) ok h2 f2 af xs = stmts-cut ss t R2 ok h2 f2 af xs

      stmts-nc : ∀ ss t {σ′ τ e e′ s′} sa2 → (Q : Out1 sa2 σ′ τ s′ e) → Ok (regs σ′) → stmtsOk cfg sc ws offs sa2 ss t ≡ True
               → Fz (stmtsPts sa2 ss t) → AllFrame ss → ExecCut σ′ ss e′ → CutS (consS s′ (rewriteStmts cfg sc sa2 ss)) τ (e ++ˡ e′)
      stmts-nc ss t sa2 Q ok h2 f2 af xs = cons-c (rewriteStmts cfg sc sa2 ss) Q (stmts-cut ss t (o-r Q) ok h2 f2 af xs)

    -- -----------------------------------------------------------------------
    -- A block's end

    go-sim : ∀ {sa σ τ nx} t → SpR sa σ τ → termOk sc ws sa t ≡ True → Fz (termPts sa t) → Go σ t nx → OG.Go τ (rewriteTerm sc sa t) nx
    go-sim (TRet _) R h fz gRet          = gRet
    go-sim TEnd R h fz gEnd              = gEnd
    go-sim (TFall _) R h fz gFall        = gFall
    go-sim (TGoto _) R h fz gGoto        = gGoto
    go-sim (TIf c _ _) R h fz (gIfT ev)  = gIfT (proj₁ (spSubst-ok R c h fz ev))
    go-sim (TIf c _ _) R h fz (gIfF ev)  = gIfF (proj₁ (spSubst-ok R c h fz ev))
    go-sim (TSwitch e _) R h fz (gSw ev k) = gSw (proj₁ (spSubst-ok R e h fz ev)) k

    to0 : ∀ {sa σ τ} → SpR sa σ τ → Ok (regs σ) → SpRel0 s0 (HT.fst sa) σ τ
    to0 R ok = rel0 (r-regs R) (r-mem R) (r-sp R) (r-sp0 R) (r-spq R) ok (r-okq R)

    -- what a block starts with: fewer frame pointers, the same offset
    weaken : ∀ {sa sa2 σ τ} → SpR sa σ τ → HT.fst sa2 ≡ HT.fst sa → subFr (HT.snd sa2) (HT.snd sa) ≡ True → SpR sa2 σ τ
    weaken {sa} {sa2} R e h =
      rel (r-regs R) (r-mem R) (trans (r-sp R) (cong (λ o → mod2 B (+ s0 ℤ.+ o)) (sym e)))
          (λ n k w hk hw → r-fr R n k w (sub-fr (HT.snd sa2) (HT.snd sa) n k h hk) hw)
          (λ n k hk → r-frov R n k (sub-fr (HT.snd sa2) (HT.snd sa) n k h hk))
          (r-sp0 R) (r-spq R) (r-okq R)

    AtInv : Integer → St → St → Set
    AtInv a σ τ = Σ SpAt (λ sa → (lookupM a offs ≡ HM.Just sa) × SpR sa σ τ)

    starts-m : ∀ {sa σ τ} x → SpR sa σ τ → (m : HM.Maybe SpAt) → lookupM x offs ≡ m
             → HM.maybe False (λ sa2 → (HT.fst sa2 == HT.fst sa) && subFr (HT.snd sa2) (HT.snd sa)) m ≡ True → AtInv x σ τ
    starts-m {sa} x R (HM.Just sa2) hm h =
      sa2 , hm , weaken R (equality (HT.fst sa2) (HT.fst sa) (b-&&-l (HT.fst sa2 == HT.fst sa) (subFr (HT.snd sa2) (HT.snd sa)) h))
                          (b-&&-r (HT.fst sa2 == HT.fst sa) (subFr (HT.snd sa2) (HT.snd sa)) h)
    starts-m x R HM.Nothing hm ()

    starts-inv : ∀ {sa σ τ} x → SpR sa σ τ → startsOk offs sa x ≡ True → AtInv x σ τ
    starts-inv x R h = starts-m x R (lookupM x offs) refl h

    -- a return's values read registers that are not the stack pointer's
    plain-n2 : ∀ e n → all (plainR sc) (regsOf e) ≡ True → Σ Reg (λ r → (r ∈R regsOf e) × (regName r ≡ n)) → plainN n ≡ True
    plain-n2 e n h (r , ri , refl) = all-∈R (plainR sc) (regsOf e) r h ri

    plain-n : ∀ e n → all (plainR sc) (regsOf e) ≡ True → n ∈N namesE e → plainN n ≡ True
    plain-n e n h i = plain-n2 e n h (regs-in e n i)

    ret-eq : ∀ {sa σ τ} → SpR sa σ τ → ∀ e → plainOk sc e ≡ True → evalS σ e ≡ evalS τ e
    ret-eq {sa} {σ} {τ} R e h =
      eval-same F σ τ (r-mem R) e (λ n i → sym (r-regs R n (plain-n e n (b-&&-r (typedE e) (all (plainR sc) (regsOf e)) h) i)))

    -- -----------------------------------------------------------------------
    -- A function's blocks

    module Blocks (bs : List Block) (oks : all (blockOk cfg sc ws offs) bs ≡ True) (outs : outsOk offs bs ≡ True)
                  (afs : ∀ b → In b bs → AllFrame (bStmts b)) (fzs : Fz (spPoints offs bs)) where

      byB : AddrMap Block
      byB = byAddr bs

      us : List Block
      us = HL.map (rewriteBlock cfg sc offs) bs

      rb-m : ∀ b (m : HM.Maybe SpAt) → bStart (HM.maybe b (λ sa0 → rewriteAt cfg sc sa0 b) m) ≡ bStart b
      rb-m b HM.Nothing  = refl
      rb-m b (HM.Just _) = refl

      rb-start : ∀ b → bStart (rewriteBlock cfg sc offs b) ≡ bStart b
      rb-start b = rb-m b (lookupM (bStart b) offs)

      found : ∀ a b → lookupM a byB ≡ HM.Just b → lookupM a (byAddr us) ≡ HM.Just (rewriteBlock cfg sc offs b)
      found a b h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim (rewriteBlock cfg sc offs) rb-start bs))
                          (lookup-keyed-just bStart (rewriteBlock cfg sc offs) a bs b h)

      missing : ∀ a → lookupM a byB ≡ HM.Nothing → lookupM a (byAddr us) ≡ HM.Nothing
      missing a h = trans (cong (λ m → lookupM a (fromListM m)) (keys-trim (rewriteBlock cfg sc offs) rb-start bs))
                          (trans (lookup-keyed bStart (rewriteBlock cfg sc offs) a bs) (cong (fmapM (rewriteBlock cfg sc offs)) h))

      at-b : ∀ a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa → lookupM (bStart b) offs ≡ HM.Just sa
      at-b a b sa h hs = trans (cong (λ x → lookupM x offs) (key-of bs a b h)) hs

      found-at : ∀ a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa
               → lookupM a (byAddr us) ≡ HM.Just (rewriteAt cfg sc sa b)
      found-at a b sa h hs = trans (found a b h) (cong (λ m → HM.Just (HM.maybe b (λ sa0 → rewriteAt cfg sc sa0 b) m)) (at-b a b sa h hs))

      blk-ok : ∀ a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa → stmtsOk cfg sc ws offs sa (bStmts b) (bTerm b) ≡ True
      blk-ok a b sa h hs =
        subst (λ m → HM.maybe True (λ sa0 → stmtsOk cfg sc ws offs sa0 (bStmts b) (bTerm b)) m ≡ True) (at-b a b sa h hs)
              (all-in (blockOk cfg sc ws offs) bs oks b (lookup-in bStart a bs b h))

      pts-in : ∀ cs b → In b cs → Fz (spPoints offs cs) → Fz (blockPts offs b)
      pts-in (c ∷ cs) b in-here h      = fz-l (blockPts offs c) (spPoints offs cs) h
      pts-in (c ∷ cs) b (in-there i) h = pts-in cs b i (fz-r (blockPts offs c) (spPoints offs cs) h)

      blk-fz : ∀ a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa → Fz (stmtsPts sa (bStmts b) (bTerm b))
      blk-fz a b sa h hs =
        subst (λ m → Fz (HM.maybe [] (λ sa0 → stmtsPts sa0 (bStmts b) (bTerm b)) m)) (at-b a b sa h hs)
              (pts-in bs b (lookup-in bStart a bs b h) fzs)

      blk-af : ∀ a b → lookupM a byB ≡ HM.Just b → AllFrame (bStmts b)
      blk-af a b h = afs b (lookup-in bStart a bs b h)

      -- a jump out of the function: at the entry's depth
      OutZ : Integer → SpAt → Set
      OutZ a sa = lookupM a byB ≡ HM.Nothing → HT.fst sa ≡ 0

      -- where a run of the blocks is: the step's relation, and at the
      -- entry's depth if it is out of the function
      AtB : Integer → St → St → Set
      AtB a σ τ = Σ SpAt (λ sa → (lookupM a offs ≡ HM.Just sa) × (SpR sa σ τ × OutZ a sa))

      nj0 : ∀ {A : Set} {k : Block} → HM.Nothing ≡ HM.Just k → A
      nj0 ()

      out-m : ∀ x sa (j : HM.Maybe Block) → lookupM x byB ≡ j → (isJust j || HM.maybe False (λ st → HT.fst st == 0) (lookupM x offs)) ≡ True
            → lookupM x offs ≡ HM.Just sa → OutZ x sa
      out-m x sa HM.Nothing  hj o hs _ = equality (HT.fst sa) 0 (subst (λ m → HM.maybe False (λ st → HT.fst st == 0) m ≡ True) hs o)
      out-m x sa (HM.Just b) hj o hs h = nj0 (trans (sym h) hj)

      out-at : ∀ x sa → outAt offs bs x ≡ True → lookupM x offs ≡ HM.Just sa → OutZ x sa
      out-at x sa o hs = out-m x sa (lookupM x byB) refl o hs

      outs-b : ∀ a b → lookupM a byB ≡ HM.Just b → ∀ x → In x (succsOf (bTerm b)) → outAt offs bs x ≡ True
      outs-b a b h x i =
        all-in (outAt offs bs) (succsOf (bTerm b)) (all-in (λ c → all (outAt offs bs) (succsOf (bTerm c))) bs outs b (lookup-in bStart a bs b h)) x i

      at-b2 : ∀ {σ τ} x → outAt offs bs x ≡ True → AtInv x σ τ → AtB x σ τ
      at-b2 x o (sa , hs , R) = sa , hs , R , out-at x sa o hs

      record OutR (a : Integer) (τ : St) (ev : List Event) (fin : Final) : Set where
        constructor outr
        field
          q-ev  : List Event
          q-fin : Final
          q-run : OG.Runs us a τ q-ev q-fin
          q-evs : EvSp ev q-ev
          q-fs  : FinSp s0 fin q-fin
      open OutR public

      record OutT (nx : Next) (τ : St) (ev : List Event) (fin : Final) : Set where
        constructor outt
        field
          t-ev  : List Event
          t-fin : Final
          t-th  : OG.Then us nx τ t-ev t-fin
          t-evs : EvSp ev t-ev
          t-fs  : FinSp s0 fin t-fin
      open OutT public

      sim-to : ∀ {a τ e fin} → OutR a τ e fin → OutT (goTo a) τ e fin
      sim-to Q = outt (q-ev Q) (q-fin Q) (tTo (q-run Q)) (q-evs Q) (q-fs Q)

      sim-stop : ∀ {τ σ′ e} a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa
               → OutS (bTerm b) (rewriteStmts cfg sc sa (bStmts b)) σ′ τ e → OutR a τ e fCut
      sim-stop a b sa h hs O = outr (s-ev O) fCut (rStop (found-at a b sa h hs) (s-x O)) (s-e O) f-cut

      sim-blk2 : ∀ {τ σ′ e e′ nx fin} a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa
               → (O : OutS (bTerm b) (rewriteStmts cfg sc sa (bStmts b)) σ′ τ e)
               → OG.Go (s-τ O) (rewriteTerm sc (HT.snd (rewriteStmts cfg sc sa (bStmts b))) (bTerm b)) nx
               → OutT nx (s-τ O) e′ fin → OutR a τ (e ++ˡ e′) fin
      sim-blk2 a b sa h hs O G T =
        outr (s-ev O ++ˡ t-ev T) (t-fin T) (rBlock (found-at a b sa h hs) (s-x O) G (t-th T)) (ev-++ (s-e O) (t-evs T)) (t-fs T)

      mutual
        sim : ∀ {a σ τ e fin} → AtB a σ τ → Ok (regs σ) → Runs bs a σ e fin → OutR a τ e fin
        sim (sa , hs , R , oz) ok rCut = outr [] fCut rCut ev-[] f-cut
        sim {a} {σ} {τ} (sa , hs , R , oz) ok (rOut h) = outr [] (fOut a τ) (rOut (missing a h)) ev-[] (f-out (subst (λ o → SpRel0 s0 o σ τ) (oz h) (to0 R ok)))
        sim {a} (sa , hs , R , oz) ok (rStop {b = b} h x) =
          sim-stop a b sa h hs (stmts-sim (bStmts b) (bTerm b) R ok (blk-ok a b sa h hs) (blk-fz a b sa h hs) (blk-af a b h) x)
        sim {a} {τ = τ} {e} (sa , hs , R , oz) ok (rStopIn {b = b} h c) =
          outr e fCut (rStopIn (found-at a b sa h hs) (stmts-cut (bStmts b) (bTerm b) R ok (blk-ok a b sa h hs) (blk-fz a b sa h hs) (blk-af a b h) c)) refl f-cut
        sim {a} (sa , hs , R , oz) ok (rBlock {b = b} h x gb th) =
          sim-blk a b sa h hs gb th (stmts-sim (bStmts b) (bTerm b) R ok (blk-ok a b sa h hs) (blk-fz a b sa h hs) (blk-af a b h) x)

        sim-blk : ∀ {τ σ′ e e′ nx fin} a b sa → lookupM a byB ≡ HM.Just b → lookupM a offs ≡ HM.Just sa
                → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
                → OutS (bTerm b) (rewriteStmts cfg sc sa (bStmts b)) σ′ τ e → OutR a τ (e ++ˡ e′) fin
        sim-blk a b sa h hs gb th O =
          sim-blk2 a b sa h hs O
            (go-sim (bTerm b) (s-r O)
                    (b-&&-l (termOk sc ws (HT.snd (rewriteStmts cfg sc sa (bStmts b))) (bTerm b)) _ (s-tok O)) (s-fz O) gb)
            (sim-then (bTerm b) (s-r O) (s-ok O) (s-tok O) (outs-b a b h) gb th)

        sim-then : ∀ {sa σ τ nx e fin} t → SpR sa σ τ → Ok (regs σ) → stmtsOk cfg sc ws offs sa [] t ≡ True
                 → (∀ x → In x (succsOf t) → outAt offs bs x ≡ True)
                 → Go σ t nx → Then bs nx σ e fin → OutT nx τ e fin
        sim-then {sa} t R ok h os g (tTo {a = a2} r) =
          sim-to (sim (at-b2 a2 (os a2 (go-in g)) (starts-inv a2 R (all-in (startsOk offs sa) (succsOf t) (b-&&-r (termOk sc ws sa t) _ h) a2 (go-in g)))) ok r)
        sim-then {sa} {σ} {τ} (TRet xs) R ok h os gRet tRet =
          outt [] (fRet xs τ) tRet ev-[]
               (f-ret (HT.fst sa) (to0 R ok)
                      (λ x i → ret-eq R (argVal x) (all-in (λ a → plainOk sc (argVal a)) xs (b-&&-l _ (all (startsOk offs sa) []) h) x i)))
        sim-then {sa} {σ} {τ} TEnd R ok h os gEnd tEnd = outt [] (fEnd τ) tEnd ev-[] (f-end (HT.fst sa) (to0 R ok))

  -- -------------------------------------------------------------------------
  -- The step

  nj : ∀ {A B : Set} {k : A} → HM.Nothing ≡ HM.Just k → B
  nj ()

  rw-b : ∀ {A : Set} (b : Bool) {x us : A} → (if b then HM.Just x else HM.Nothing) ≡ HM.Just us → (b ≡ True) × (us ≡ x)
  rw-b True refl = refl , refl

  module Top (entry : Integer) (offs : AddrMap SpAt) (bs : List Block) (hok : spOk cfg sc entry offs bs ≡ True)
             (afs : ∀ b → In b bs → AllFrame (bStmts b))
             (s0 : ℕ) (s0< : s0 < 2 ^ B) (fzs : ∀ x → In x (spPoints offs bs) → InFrame s0 x) where
    open Sim (widthsOf (concatMap regsIn bs)) offs s0 s0<
    blocksOk : (all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs && (outsOk offs bs && argsOk bs)) ≡ True
    blocksOk = b-&&-r (entryOk offs entry) (all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs && (outsOk offs bs && argsOk bs)) hok

    open Blocks bs (b-&&-l (all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs) (outsOk offs bs && argsOk bs) blocksOk)
                   (b-&&-l (outsOk offs bs) (argsOk bs) (b-&&-r (all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs) (outsOk offs bs && argsOk bs) blocksOk)) afs fzs

    Ran : St → List Event → Final → Set
    Ran τ e fin = Σ (List Event) (λ e′ → Σ Final (λ fin′ → OG.Runs us entry τ e′ fin′ × (EvSp e e′ × FinSp s0 fin fin′)))

    out : ∀ {τ e fin} → OutR entry τ e fin → Ran τ e fin
    out (outr e′ f′ r ev fs) = e′ , f′ , r , ev , fs

    top : ∀ {σ τ e fin} → SpRel0 s0 (+ 0) σ τ → Ok (regs σ) → Runs bs entry σ e fin → Ran τ e fin
    top Z ok r =
      out (sim ((+ 0 HT., []) ,
                entry-m (lookupM entry offs) (b-&&-l (entryOk offs entry) _ hok) ,
                rel (z-regs Z) (z-mem Z) (z-sp Z) (λ n k w hk hw → nj hk) (λ n k hk → nj hk) (z-sp0 Z) (z-spq Z) (z-okq Z) ,
                (λ _ → refl))
               ok r)

  -- framePass's first step, the stack pointer as sp0 plus an offset, is
  -- sound: where the check passes, a run of the blocks from the entry, the
  -- stack pointer at s0, is matched by a run of the blocks rewritten from a
  -- state where sp0 is s0: the same calls in the same order, each told its
  -- depth, and the same end. Premises: what calls do (CallFrame), and that
  -- the frame does not wrap (the offsets read through a widening, at s0, in
  -- the stack pointer's range).
  sp-sound : ∀ entry offs bs us → spRewrite cfg sc entry offs bs ≡ HM.Just us
           → (∀ b → In b bs → AllFrame (bStmts b))
           → ∀ s0 (s0< : s0 < 2 ^ B) → (∀ x → In x (spPoints offs bs) → InFrame s0 x)
           → ∀ {σ τ e fin} → SpRel0 s0 (+ 0) σ τ → Ok (regs σ) → Runs bs entry σ e fin
           → Σ (List Event) (λ e′ → Σ Final (λ fin′ → OG.Runs us entry τ e′ fin′ × (EvSp e e′ × FinSp s0 fin fin′)))
  sp-sound2 : ∀ entry offs bs us → (spOk cfg sc entry offs bs ≡ True) × (us ≡ HL.map (rewriteBlock cfg sc offs) bs)
            → (∀ b → In b bs → AllFrame (bStmts b))
            → ∀ s0 (s0< : s0 < 2 ^ B) → (∀ x → In x (spPoints offs bs) → InFrame s0 x)
            → ∀ {σ τ e fin} → SpRel0 s0 (+ 0) σ τ → Ok (regs σ) → Runs bs entry σ e fin
            → Σ (List Event) (λ e′ → Σ Final (λ fin′ → OG.Runs us entry τ e′ fin′ × (EvSp e e′ × FinSp s0 fin fin′)))
  sp-sound entry offs bs us h = sp-sound2 entry offs bs us (rw-b (spOk cfg sc entry offs bs) h)
  sp-sound2 entry offs bs _ (hok , refl) afs s0 s0< fzs Z ok r = Top.top entry offs bs hok afs s0 s0< fzs Z ok r
