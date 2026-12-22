-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- What a value or a test in x says (plan 0.16, section 3): where
-- Anamorph.Flow.Cases's toXE and toXC give an XE or an XC of an
-- expression, the XE at x's value is the expression's value, and the XC
-- at it is the test's.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.Flow.Cases.XSem (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; T) renaming (if_then_else_ to bif_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

open import Haskell.Prim using (if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI; boolI; nonzeroI)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW; bitsI-ok; not-same)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; self)
import Anamorph.IR.Simplify.Value.Base as VB
open import Anamorph.Prim using (eqI; ltI; leI; addI; subI)
open import Anamorph.Word using (mod2; signed; ult; ule; slt; sle; sext; add; sub)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Arith using (mod2-+ʳ; mod2--ʳ)
open import Anamorph.Flow.Cases
open import Anamorph.Flow.Cases.Points using (evalN; WF; xi)
open import Anamorph.Flow.Cases.Conds using (WFC)

open Meaning M

-- ---------------------------------------------------------------------------
-- Small things

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

hj-inj : ∀ {A : Set} {a b : A} → HM.Just a ≡ HM.Just b → a ≡ b
hj-inj refl = refl

boolI-ok : ∀ b → boolI b ≡ + bool b
boolI-ok true  = refl
boolI-ok false = refl

nonzeroI-ok : ∀ n → nonzeroI (+ n) ≡ nonzero n
nonzeroI-ok n = not-same (n ≡ᵇ 0)

constOf-ok : ∀ b {w k} → constOf b ≡ HM.Just (w HT., k) → b ≡ Const w k
constOf-ok (Const w k)   refl = refl
constOf-ok (RegE _)      ()
constOf-ok (MemE _ _)    ()
constOf-ok (Bin _ _ _)   ()
constOf-ok (Shift _ _ _) ()
constOf-ok (Rel _ _ _)   ()
constOf-ok (Logic _ _ _) ()
constOf-ok (Not _)       ()
constOf-ok (Un _ _)      ()
constOf-ok (ZExt _ _)    ()
constOf-ok (SExt _ _)    ()
constOf-ok (Trunc _ _)   ()
constOf-ok (Sel _ _ _)   ()
constOf-ok (Unk _ _)     ()

leI-ok : ∀ u w → leI (bitsI u) (bitsI w) ≡ true → bits u ≤ bits w
leI-ok u w h =
  ℤP.drop‿+≤+ (ℤP.≤ᵇ⇒≤ (subst T (sym (trans (sym (cong₂ leI (bitsI-ok u) (bitsI-ok w))) h)) tt))

-- The widths in an addition by a constant.
record AddOf (wa : W) (mq : HM.Maybe XE) (mk : HM.Maybe (W HT.× ℤ)) (s : Bool) (q : XE) : Set where
  constructor addOf-is
  field
    aq : XE
    aw : W
    ak : ℤ
    aqE : mq ≡ HM.Just aq
    akE : mk ≡ HM.Just (aw HT., ak)
    awE : wa ≡ aw
    aE  : q ≡ XAdd aq aw (if s then ak else subI (+ 0) ak)

addOf-if : ∀ wa qa w k s {q} (b : Bool) → eqW wa w ≡ b
         → (if b then HM.Just (XAdd qa w (if s then k else subI (+ 0) k)) else HM.Nothing) ≡ HM.Just q
         → AddOf wa (HM.Just qa) (HM.Just (w HT., k)) s q
addOf-if wa qa w k s true  e h = addOf-is qa w k refl refl (eqW-sound wa w e) (sym (hj-inj h))
addOf-if wa qa w k s false e ()

addOf-ok : ∀ wa mq mk s {q} → addOf wa mq mk s ≡ HM.Just q → AddOf wa mq mk s q
addOf-ok wa mq        HM.Nothing           s ()
addOf-ok wa HM.Nothing  (HM.Just _)        s ()
addOf-ok wa (HM.Just qa) (HM.Just (w HT., k)) s h = addOf-if wa qa w k s (eqW wa w) refl h

-- An extension.
record ExtOf (f : W → XE → XE) (w wa : W) (mq : HM.Maybe XE) (q : XE) : Set where
  constructor extOf-is
  field
    xq  : XE
    xqE : mq ≡ HM.Just xq
    xwE : bits wa ≤ bits w
    xE  : q ≡ f w xq

extOf-if : ∀ f w wa qa {q} (b : Bool) → leI (bitsI wa) (bitsI w) ≡ b
         → (if b then HM.Just (f w qa) else HM.Nothing) ≡ HM.Just q → ExtOf f w wa (HM.Just qa) q
extOf-if f w wa qa true  e h = extOf-is qa refl (leI-ok wa w e) (sym (hj-inj h))
extOf-if f w wa qa false e ()

extOf-ok : ∀ f w wa mq {q} → extOf f w wa mq ≡ HM.Just q → ExtOf f w wa mq q
extOf-ok f w wa HM.Nothing   ()
extOf-ok f w wa (HM.Just qa) h = extOf-if f w wa qa (leI (bitsI wa) (bitsI w)) refl h

-- Either of two.
data Or2 {A : Set} (m n : HM.Maybe A) (q : A) : Set where
  left  : m ≡ HM.Just q → Or2 m n q
  right : m ≡ HM.Nothing → n ≡ HM.Just q → Or2 m n q

orElse-ok : ∀ {A : Set} (m n : HM.Maybe A) {q} → orElseM m n ≡ HM.Just q → Or2 m n q
orElse-ok (HM.Just y) n h = left (cong HM.Just (hj-inj h))
orElse-ok HM.Nothing  n h = right refl h

-- ---------------------------------------------------------------------------
-- Widths: what toXE gives is well formed, of the expression's width

module Widths (x : Expr) where
  wx = widthOf x

  record XW (we : W) (q : XE) : Set where
    constructor xw
    field
      wfX : WF wx q
      wX  : widthX q ≡ we
  open XW public

  mutual
    xe-wf : ∀ e {q} → e ∶ widthOf e → toXE x e ≡ HM.Just q → XW (widthOf e) q
    xe-wf e te h = xe-wf-if e te (eqE x e) refl h

    xe-wf-if : ∀ e {q} → e ∶ widthOf e → (b : Bool) → eqE x e ≡ b
             → (if b then HM.Just (XV (widthOf x)) else toXE2 x e) ≡ HM.Just q → XW (widthOf e) q
    xe-wf-if e te true  b h = subst (XW (widthOf e)) (hj-inj h) (xw refl (proj₂ (VB.eqE-ok M x e b)))
    xe-wf-if e te false b h = xe2-wf e te h

    xe2-wf : ∀ e {q} → e ∶ widthOf e → toXE2 x e ≡ HM.Just q → XW (widthOf e) q
    xe2-wf (Bin Add a b) (tBin ta tb) h = add-wf a b ta tb (orElse-ok _ _ h)
    xe2-wf (Bin Sub a b) (tBin ta tb) h = sub-wf a b ta (addOf-ok (widthOf a) (toXE x a) (constOf b) false h)
    xe2-wf (Bin Mul _ _)    _ ()
    xe2-wf (Bin And _ _)    _ ()
    xe2-wf (Bin Or _ _)     _ ()
    xe2-wf (Bin Xor _ _)    _ ()
    xe2-wf (Bin UDiv _ _)   _ ()
    xe2-wf (Bin UMod _ _)   _ ()
    xe2-wf (Bin SDiv _ _)   _ ()
    xe2-wf (Bin SMod _ _)   _ ()
    xe2-wf (Bin UMulHi _ _) _ ()
    xe2-wf (Bin SMulHi _ _) _ ()
    xe2-wf (Bin (Fp _) _ _) _ ()
    xe2-wf (ZExt w a) (tZExt _ ta) h = zext-wf w a (self ta) (extOf-ok XZ w (widthOf a) (toXE x a) h)
    xe2-wf (SExt w a) (tSExt _ ta) h = sext-wf w a (self ta) (extOf-ok XS w (widthOf a) (toXE x a) h)
    xe2-wf (Const _ _)   _ ()
    xe2-wf (RegE _)      _ ()
    xe2-wf (MemE _ _)    _ ()
    xe2-wf (Shift _ _ _) _ ()
    xe2-wf (Rel _ _ _)   _ ()
    xe2-wf (Logic _ _ _) _ ()
    xe2-wf (Not _)       _ ()
    xe2-wf (Un _ _)      _ ()
    xe2-wf (Trunc _ _)   _ ()
    xe2-wf (Sel _ _ _)   _ ()
    xe2-wf (Unk _ _)     _ ()

    add-wf : ∀ a b {q} → a ∶ widthOf a → b ∶ widthOf a
           → Or2 (addOf (widthOf a) (toXE x a) (constOf b) true) (addOf (widthOf b) (toXE x b) (constOf a) true) q
           → XW (widthOf a) q
    add-wf a b ta tb (left h)    = addL-wf a b ta (addOf-ok (widthOf a) (toXE x a) (constOf b) true h)
    add-wf a b ta tb (right _ h) = addR-wf a b ta tb (addOf-ok (widthOf b) (toXE x b) (constOf a) true h)

    addL-wf : ∀ a b {q} → a ∶ widthOf a → AddOf (widthOf a) (toXE x a) (constOf b) true q → XW (widthOf a) q
    addL-wf a b ta (addOf-is qa w k e1 _ ew refl) =
      xw (wfX (xe-wf a ta e1) , trans (wX (xe-wf a ta e1)) ew) (sym ew)

    addR-wf : ∀ a b {q} → a ∶ widthOf a → b ∶ widthOf a → AddOf (widthOf b) (toXE x b) (constOf a) true q → XW (widthOf a) q
    addR-wf a b ta tb (addOf-is qb w k e1 _ ew refl) =
      xw (wfX (xe-wf b (self tb) e1) , trans (wX (xe-wf b (self tb) e1)) ew)
         (trans (sym ew) (widthOf-sound tb))

    sub-wf : ∀ a b {q} → a ∶ widthOf a → AddOf (widthOf a) (toXE x a) (constOf b) false q → XW (widthOf a) q
    sub-wf a b ta (addOf-is qa w k e1 _ ew refl) =
      xw (wfX (xe-wf a ta e1) , trans (wX (xe-wf a ta e1)) ew) (sym ew)

    zext-wf : ∀ w a {q} → a ∶ widthOf a → ExtOf XZ w (widthOf a) (toXE x a) q → XW w q
    zext-wf w a ta (extOf-is qa e1 le refl) =
      xw (wfX (xe-wf a ta e1) , subst (λ u → bits u ≤ bits w) (sym (wX (xe-wf a ta e1))) le) refl

    sext-wf : ∀ w a {q} → a ∶ widthOf a → ExtOf XS w (widthOf a) (toXE x a) q → XW w q
    sext-wf w a ta (extOf-is qa e1 le refl) =
      xw (wfX (xe-wf a ta e1) , subst (λ u → bits u ≤ bits w) (sym (wX (xe-wf a ta e1))) le) refl

-- ---------------------------------------------------------------------------
-- The tests' widths

record Both (f : XC → XC → XC) (ma mb : HM.Maybe XC) (q : XC) : Set where
  constructor both-is
  field
    ba : XC
    bb : XC
    baE : ma ≡ HM.Just ba
    bbE : mb ≡ HM.Just bb
    bE  : q ≡ f ba bb

both-ok : ∀ f ma mb {q} → both f ma mb ≡ HM.Just q → Both f ma mb q
both-ok f HM.Nothing   mb           ()
both-ok f (HM.Just _)  HM.Nothing   ()
both-ok f (HM.Just a)  (HM.Just b)  h = both-is a b refl refl (sym (hj-inj h))

record RelOf (mq : HM.Maybe XE) (mk : HM.Maybe (W HT.× ℤ)) (wq : W) (q : XE → ℤ → XC) (r : XC) : Set where
  constructor relOf-is
  field
    rq : XE
    rw : W
    rk : ℤ
    rqE : mq ≡ HM.Just rq
    rkE : mk ≡ HM.Just (rw HT., rk)
    rwE : wq ≡ rw
    rE  : r ≡ q rq rk

relOf-if : ∀ o qa w k wq {r} (b : Bool) → eqW wq w ≡ b
         → (if b then HM.Just (XRel o qa k) else HM.Nothing) ≡ HM.Just r
         → RelOf (HM.Just qa) (HM.Just (w HT., k)) wq (XRel o) r
relOf-if o qa w k wq true  e h = relOf-is qa w k refl refl (eqW-sound wq w e) (sym (hj-inj h))
relOf-if o qa w k wq false e ()

relOf-ok : ∀ o mq mk wq {r} → relOf o mq mk wq ≡ HM.Just r → RelOf mq mk wq (XRel o) r
relOf-ok o mq           HM.Nothing           wq ()
relOf-ok o HM.Nothing   (HM.Just _)          wq ()
relOf-ok o (HM.Just qa) (HM.Just (w HT., k)) wq h = relOf-if o qa w k wq (eqW wq w) refl h

relOfF-if : ∀ o qa w k wq {r} (b : Bool) → eqW wq w ≡ b
          → (if b then HM.Just (XRelF o k qa) else HM.Nothing) ≡ HM.Just r
          → RelOf (HM.Just qa) (HM.Just (w HT., k)) wq (λ q k → XRelF o k q) r
relOfF-if o qa w k wq true  e h = relOf-is qa w k refl refl (eqW-sound wq w e) (sym (hj-inj h))
relOfF-if o qa w k wq false e ()

relOfF-ok : ∀ o mq mk wq {r} → relOfF o mq mk wq ≡ HM.Just r → RelOf mq mk wq (λ q k → XRelF o k q) r
relOfF-ok o mq           HM.Nothing           wq ()
relOfF-ok o HM.Nothing   (HM.Just _)          wq ()
relOfF-ok o (HM.Just qa) (HM.Just (w HT., k)) wq h = relOfF-if o qa w k wq (eqW wq w) refl h

-- (a test of x by Rel)
relC : RelOp → Expr → Expr → Expr → HM.Maybe XC
relC o x a b = orElseM (relOf o (toXE x a) (constOf b) (widthOf a)) (relOfF o (toXE x b) (constOf a) (widthOf b))

rel-if : ∀ o x a b {q} (c : Bool) → intRel o ≡ c → (if c then relC o x a b else HM.Nothing) ≡ HM.Just q
       → (intRel o ≡ true) × Or2 (relOf o (toXE x a) (constOf b) (widthOf a)) (relOfF o (toXE x b) (constOf a) (widthOf b)) q
rel-if o x a b true  e h = e , orElse-ok _ _ h
rel-if o x a b false e ()

module CondWidths (x : Expr) where
  open Widths x

  relL-wf : ∀ o a b {q} → a ∶ widthOf a → RelOf (toXE x a) (constOf b) (widthOf a) (XRel o) q → WFC wx q
  relL-wf o a b ta (relOf-is qa w k e1 _ _ refl) = wfX (xe-wf a ta e1)

  relR-wf : ∀ o a b {q} → b ∶ widthOf b → RelOf (toXE x b) (constOf a) (widthOf b) (λ q k → XRelF o k q) q → WFC wx q
  relR-wf o a b tb (relOf-is qb w k e1 _ _ refl) = wfX (xe-wf b tb e1)

  rel-wf : ∀ o a b {q} → a ∶ widthOf a → b ∶ widthOf b
         → Or2 (relOf o (toXE x a) (constOf b) (widthOf a)) (relOfF o (toXE x b) (constOf a) (widthOf b)) q → WFC wx q
  rel-wf o a b ta tb (left h)    = relL-wf o a b ta (relOf-ok o (toXE x a) (constOf b) (widthOf a) h)
  rel-wf o a b ta tb (right _ h) = relR-wf o a b tb (relOfF-ok o (toXE x b) (constOf a) (widthOf b) h)

  mutual
    xc-wf : ∀ c {q} → c ∶ widthOf c → toXC x c ≡ HM.Just q → WFC wx q
    xc-wf (Const w k)      _              refl = tt
    xc-wf (Not a)          (tNot ta)      h    = not-wf a (self ta) (toXC x a) refl h
    xc-wf (Logic LAnd a b) (tLogic ta tb) h    = and-wf a b (self ta) (self tb) (both-ok XAnd (toXC x a) (toXC x b) h)
    xc-wf (Logic LOr a b)  (tLogic ta tb) h    = or-wf a b (self ta) (self tb) (both-ok XOr (toXC x a) (toXC x b) h)
    xc-wf (Rel o a b)      (tRel ta tb)   h    = rel-wf o a b (self ta) (self tb) (proj₂ (rel-if o x a b (intRel o) refl h))
    xc-wf (RegE _)      _ ()
    xc-wf (MemE _ _)    _ ()
    xc-wf (Bin _ _ _)   _ ()
    xc-wf (Shift _ _ _) _ ()
    xc-wf (Un _ _)      _ ()
    xc-wf (ZExt _ _)    _ ()
    xc-wf (SExt _ _)    _ ()
    xc-wf (Trunc _ _)   _ ()
    xc-wf (Sel _ _ _)   _ ()
    xc-wf (Unk _ _)     _ ()

    not-wf : ∀ a {q} → a ∶ widthOf a → (m : HM.Maybe XC) → toXC x a ≡ m → HP.fmap XNot m ≡ HM.Just q → WFC wx q
    not-wf a ta HM.Nothing   e ()
    not-wf a ta (HM.Just qa) e refl = xc-wf a ta e

    and-wf : ∀ a b {q} → a ∶ widthOf a → b ∶ widthOf b → Both XAnd (toXC x a) (toXC x b) q → WFC wx q
    and-wf a b ta tb (both-is qa qb ea eb refl) = xc-wf a ta ea , xc-wf b tb eb

    or-wf : ∀ a b {q} → a ∶ widthOf a → b ∶ widthOf b → Both XOr (toXC x a) (toXC x b) q → WFC wx q
    or-wf a b ta tb (both-is qa qb ea eb refl) = xc-wf a ta ea , xc-wf b tb eb

-- ---------------------------------------------------------------------------
-- A relation of two words, as relX has it

rel-agree : ∀ o → intRel o ≡ true → ∀ w ya yb → ya < 2 ^ bits w → yb < 2 ^ bits w
          → relOp o (bits w) ya yb ≡ just (relX o (bitsI w) (+ ya) (+ yb))
rel-agree Eq       _ w ya yb la lb = refl
rel-agree Ne       _ w ya yb la lb = cong just (sym (not-same (ya ≡ᵇ yb)))
rel-agree Lt       _ w ya yb la lb = cong just (sym (cong₂ ℤ._<ᵇ_ (signedI-okW w ya la) (signedI-okW w yb lb)))
rel-agree Gt       _ w ya yb la lb = cong just (sym (cong₂ ℤ._<ᵇ_ (signedI-okW w yb lb) (signedI-okW w ya la)))
rel-agree Le       _ w ya yb la lb = cong just (sym (cong₂ ℤ._≤ᵇ_ (signedI-okW w ya la) (signedI-okW w yb lb)))
rel-agree Ge       _ w ya yb la lb = cong just (sym (cong₂ ℤ._≤ᵇ_ (signedI-okW w yb lb) (signedI-okW w ya la)))
rel-agree ULt      _ w ya yb la lb = refl
rel-agree UGt      _ w ya yb la lb = refl
rel-agree ULe      _ w zero     yb la lb = refl
rel-agree ULe      _ w (suc ya) yb la lb = refl
rel-agree UGe      _ w ya zero     la lb = refl
rel-agree UGe      _ w ya (suc yb) la lb = refl
rel-agree (FpIs _) () w ya yb la lb

-- ---------------------------------------------------------------------------
-- Values: at x's value v, the XE is the expression's value and the XC the
-- test's

module Values (x : Expr) (v : ℕ) (ex : eval x ≡ just v) (lt : v < 2 ^ bits (widthOf x)) where
  open Widths x

  mutual
    xe-val : ∀ e {q n} → e ∶ widthOf e → toXE x e ≡ HM.Just q → eval e ≡ just n → evalN q v ≡ n
    xe-val e te h en = xe-val-if e te (eqE x e) refl h en

    xe-val-if : ∀ e {q n} → e ∶ widthOf e → (b : Bool) → eqE x e ≡ b
              → (if b then HM.Just (XV (widthOf x)) else toXE2 x e) ≡ HM.Just q → eval e ≡ just n → evalN q v ≡ n
    xe-val-if e {n = n} te true  b h en =
      subst (λ q → evalN q v ≡ n) (hj-inj h) (just-inj (trans (sym ex) (trans (proj₁ (VB.eqE-ok M x e b)) en)))
    xe-val-if e te false b h en = xe2-val e te h en

    xe2-val : ∀ e {q n} → e ∶ widthOf e → toXE2 x e ≡ HM.Just q → eval e ≡ just n → evalN q v ≡ n
    xe2-val (Bin Add a b) (tBin ta tb) h en = add-val a b ta tb (orElse-ok _ _ h) en
    xe2-val (Bin Sub a b) (tBin ta tb) h en = sub-val a b ta (addOf-ok (widthOf a) (toXE x a) (constOf b) false h) en
    xe2-val (Bin Mul _ _)    _ () _
    xe2-val (Bin And _ _)    _ () _
    xe2-val (Bin Or _ _)     _ () _
    xe2-val (Bin Xor _ _)    _ () _
    xe2-val (Bin UDiv _ _)   _ () _
    xe2-val (Bin UMod _ _)   _ () _
    xe2-val (Bin SDiv _ _)   _ () _
    xe2-val (Bin SMod _ _)   _ () _
    xe2-val (Bin UMulHi _ _) _ () _
    xe2-val (Bin SMulHi _ _) _ () _
    xe2-val (Bin (Fp _) _ _) _ () _
    xe2-val (ZExt w a) (tZExt _ ta) h en = zext-val w a (self ta) (extOf-ok XZ w (widthOf a) (toXE x a) h) en
    xe2-val (SExt w a) (tSExt _ ta) h en = sext-val w a (self ta) (extOf-ok XS w (widthOf a) (toXE x a) h) (eval a) refl en
    xe2-val (Const _ _)   _ () _
    xe2-val (RegE _)      _ () _
    xe2-val (MemE _ _)    _ () _
    xe2-val (Shift _ _ _) _ () _
    xe2-val (Rel _ _ _)   _ () _
    xe2-val (Logic _ _ _) _ () _
    xe2-val (Not _)       _ () _
    xe2-val (Un _ _)      _ () _
    xe2-val (Trunc _ _)   _ () _
    xe2-val (Sel _ _ _)   _ () _
    xe2-val (Unk _ _)     _ () _

    add-val : ∀ a b {q n} → a ∶ widthOf a → b ∶ widthOf a
            → Or2 (addOf (widthOf a) (toXE x a) (constOf b) true) (addOf (widthOf b) (toXE x b) (constOf a) true) q
            → eval (Bin Add a b) ≡ just n → evalN q v ≡ n
    add-val a b ta tb (left h)    en = addL-val a b ta (addOf-ok (widthOf a) (toXE x a) (constOf b) true h) en
    add-val a b ta tb (right _ h) en = addR-val a b tb (addOf-ok (widthOf b) (toXE x b) (constOf a) true h) en

    addL-val : ∀ a b {q n} → a ∶ widthOf a → AddOf (widthOf a) (toXE x a) (constOf b) true q
             → eval (Bin Add a b) ≡ just n → evalN q v ≡ n
    addL-val a b {n = n} ta (addOf-is qa w k e1 ek refl refl) en =
      addL-val2 a k qa ta e1 (eval a) refl (subst (λ z → eval (Bin Add a z) ≡ just n) (constOf-ok b ek) en)

    addL-val2 : ∀ a k qa {n} → a ∶ widthOf a → toXE x a ≡ HM.Just qa → (ma : Maybe ℕ) → eval a ≡ ma
              → (ma >>= λ y → just (add (bits (widthOf a)) y (mod2 (bits (widthOf a)) k))) ≡ just n
              → evalN (XAdd qa (widthOf a) k) v ≡ n
    addL-val2 a k qa ta e1 nothing   ea ()
    addL-val2 a k qa ta e1 (just na) ea refl =
      cong (λ z → mod2 (bits (widthOf a)) (+ z ℤ.+ + mod2 (bits (widthOf a)) k)) (xe-val a ta e1 ea)

    addR-val : ∀ a b {q n} → b ∶ widthOf a → AddOf (widthOf b) (toXE x b) (constOf a) true q
             → eval (Bin Add a b) ≡ just n → evalN q v ≡ n
    addR-val a b {n = n} tb (addOf-is qb w k e1 ek refl refl) en =
      addR-val2 b k qb (self tb) e1 (eval b) refl
        (subst (λ z → eval (Bin Add z b) ≡ just n) (constOf-ok a ek) en)

    addR-val2 : ∀ b k qb {n} → b ∶ widthOf b → toXE x b ≡ HM.Just qb → (mb : Maybe ℕ) → eval b ≡ mb
              → (mb >>= λ y → just (add (bits (widthOf b)) (mod2 (bits (widthOf b)) k) y)) ≡ just n
              → evalN (XAdd qb (widthOf b) k) v ≡ n
    addR-val2 b k qb tb e1 nothing   eb ()
    addR-val2 b k qb tb e1 (just nb) eb refl =
      trans (cong (λ z → mod2 (bits (widthOf b)) (+ z ℤ.+ + mod2 (bits (widthOf b)) k)) (xe-val b tb e1 eb))
            (cong (mod2 (bits (widthOf b))) (ℤP.+-comm (+ nb) (+ mod2 (bits (widthOf b)) k)))

    sub-val : ∀ a b {q n} → a ∶ widthOf a → AddOf (widthOf a) (toXE x a) (constOf b) false q
            → eval (Bin Sub a b) ≡ just n → evalN q v ≡ n
    sub-val a b {n = n} ta (addOf-is qa w k e1 ek refl refl) en =
      sub-val2 a k qa ta e1 (eval a) refl (subst (λ z → eval (Bin Sub a z) ≡ just n) (constOf-ok b ek) en)

    sub-val2 : ∀ a k qa {n} → a ∶ widthOf a → toXE x a ≡ HM.Just qa → (ma : Maybe ℕ) → eval a ≡ ma
             → (ma >>= λ y → just (sub (bits (widthOf a)) y (mod2 (bits (widthOf a)) k))) ≡ just n
             → evalN (XAdd qa (widthOf a) (subI (+ 0) k)) v ≡ n
    sub-val2 a k qa ta e1 nothing   ea ()
    sub-val2 a k qa ta e1 (just na) ea refl =
      trans (cong (λ z → mod2 (bits (widthOf a)) (+ z ℤ.+ + mod2 (bits (widthOf a)) (subI (+ 0) k))) (xe-val a ta e1 ea))
      (trans (mod2-+ʳ (bits (widthOf a)) (+ na) (+ 0 ℤ.- k))
      (trans (cong (λ z → mod2 (bits (widthOf a)) (+ na ℤ.+ z)) (ℤP.+-identityˡ (ℤ.- k)))
             (sym (mod2--ʳ (bits (widthOf a)) (+ na) k))))

    zext-val : ∀ w a {q n} → a ∶ widthOf a → ExtOf XZ w (widthOf a) (toXE x a) q → eval (ZExt w a) ≡ just n → evalN q v ≡ n
    zext-val w a ta (extOf-is qa e1 le refl) en = xe-val a ta e1 en

    sext-val : ∀ w a {q n} → a ∶ widthOf a → ExtOf XS w (widthOf a) (toXE x a) q → (ma : Maybe ℕ) → eval a ≡ ma
             → map (sext (bits (widthOf a)) (bits w)) ma ≡ just n → evalN q v ≡ n
    sext-val w a ta (extOf-is qa e1 le refl) nothing   ea ()
    sext-val w a ta (extOf-is qa e1 le refl) (just na) ea refl =
      cong₂ (λ u z → mod2 (bits w) (signed (bits u) z)) (wX (xe-wf a ta e1)) (xe-val a ta e1 ea)

  -- An XE at x's value, as an integer.
  xe-int : ∀ e {q n} → e ∶ widthOf e → toXE x e ≡ HM.Just q → eval e ≡ just n → evalXI q (+ v) ≡ + n
  xe-int e te h en = trans (xi _ (wfX (xe-wf e te h)) lt) (cong +_ (xe-val e te h en))

  relL-val2 : ∀ o a k qa {n} → a ∶ widthOf a → intRel o ≡ true → toXE x a ≡ HM.Just qa → (ma : Maybe ℕ) → eval a ≡ ma
            → (ma >>= λ y → map bool (relOp o (bits (widthOf a)) y (mod2 (bits (widthOf a)) k))) ≡ just n
            → condXI (XRel o qa k) (+ v) ≡ + n
  relL-val2 o a k qa ta io e1 nothing   ea ()
  relL-val2 o a k qa ta io e1 (just ya) ea en =
    trans (cong₂ (λ u z → boolI (relX o (bitsI u) z (mod2I (bitsI u) k))) (wX (xe-wf a ta e1)) (xe-int a ta e1 ea))
    (trans (cong (λ z → boolI (relX o (bitsI (widthOf a)) (+ ya) z)) (mod2I-okW (widthOf a) k))
    (trans (boolI-ok _)
           (cong +_ (just-inj (trans (sym (cong (map bool) (rel-agree o io (widthOf a) ya _ (range M ta ea) (mod2-< (bits (widthOf a)) k)))) en)))))

  relL-val : ∀ o a b {q n} → a ∶ widthOf a → intRel o ≡ true → RelOf (toXE x a) (constOf b) (widthOf a) (XRel o) q
           → eval (Rel o a b) ≡ just n → condXI q (+ v) ≡ + n
  relL-val o a b {n = n} ta io (relOf-is qa w k e1 ek refl refl) en =
    relL-val2 o a k qa ta io e1 (eval a) refl (subst (λ z → eval (Rel o a z) ≡ just n) (constOf-ok b ek) en)

  relR-val2 : ∀ o b k qb {n} → b ∶ widthOf b → intRel o ≡ true → toXE x b ≡ HM.Just qb → (mb : Maybe ℕ) → eval b ≡ mb
            → (mb >>= λ y → map bool (relOp o (bits (widthOf b)) (mod2 (bits (widthOf b)) k) y)) ≡ just n
            → condXI (XRelF o k qb) (+ v) ≡ + n
  relR-val2 o b k qb tb io e1 nothing   eb ()
  relR-val2 o b k qb tb io e1 (just yb) eb en =
    trans (cong₂ (λ u z → boolI (relX o (bitsI u) (mod2I (bitsI u) k) z)) (wX (xe-wf b tb e1)) (xe-int b tb e1 eb))
    (trans (cong (λ z → boolI (relX o (bitsI (widthOf b)) z (+ yb))) (mod2I-okW (widthOf b) k))
    (trans (boolI-ok _)
           (cong +_ (just-inj (trans (sym (cong (map bool) (rel-agree o io (widthOf b) _ yb (mod2-< (bits (widthOf b)) k) (range M tb eb)))) en)))))


  relR-val : ∀ o a b {q n} → b ∶ widthOf b → intRel o ≡ true → RelOf (toXE x b) (constOf a) (widthOf b) (λ q k → XRelF o k q) q
           → eval (Rel o a b) ≡ just n → condXI q (+ v) ≡ + n
  relR-val o a b {n = n} tb io (relOf-is qb w k e1 ek refl refl) en =
    relR-val2 o b k qb tb io e1 (eval b) refl (subst (λ z → eval (Rel o z b) ≡ just n) (constOf-ok a ek) en)

  rel-val : ∀ o a b {q n} → a ∶ widthOf a → b ∶ widthOf b → intRel o ≡ true
          → Or2 (relOf o (toXE x a) (constOf b) (widthOf a)) (relOfF o (toXE x b) (constOf a) (widthOf b)) q
          → eval (Rel o a b) ≡ just n → condXI q (+ v) ≡ + n
  rel-val o a b ta tb io (left h)    en = relL-val o a b ta io (relOf-ok o (toXE x a) (constOf b) (widthOf a) h) en
  rel-val o a b ta tb io (right _ h) en = relR-val o a b tb io (relOfF-ok o (toXE x b) (constOf a) (widthOf b) h) en

  nz-true : ∀ y → nonzero y ≡ true → nonzeroI (+ y) ≡ true
  nz-true y e = trans (nonzeroI-ok y) e

  nz-false : ∀ y → nonzero y ≡ false → nonzeroI (+ y) ≡ false
  nz-false y e = trans (nonzeroI-ok y) e

  mutual
    xc-val : ∀ c {q n} → c ∶ widthOf c → toXC x c ≡ HM.Just q → eval c ≡ just n → condXI q (+ v) ≡ + n
    xc-val (Const w k)      _              refl refl = mod2I-okW w k
    xc-val (Not a)          (tNot ta)      h    en   = not-val a (self ta) (toXC x a) refl h (eval a) refl en
    xc-val (Logic LAnd a b) (tLogic ta tb) h    en   = and-val a b (self ta) (self tb) (both-ok XAnd (toXC x a) (toXC x b) h) (eval a) refl en
    xc-val (Logic LOr a b)  (tLogic ta tb) h    en   = or-val a b (self ta) (self tb) (both-ok XOr (toXC x a) (toXC x b) h) (eval a) refl en
    xc-val (Rel o a b)      (tRel ta tb)   h    en   =
      rel-val o a b (self ta) (self tb) (proj₁ (rel-if o x a b (intRel o) refl h)) (proj₂ (rel-if o x a b (intRel o) refl h)) en
    xc-val (RegE _)      _ () _
    xc-val (MemE _ _)    _ () _
    xc-val (Bin _ _ _)   _ () _
    xc-val (Shift _ _ _) _ () _
    xc-val (Un _ _)      _ () _
    xc-val (ZExt _ _)    _ () _
    xc-val (SExt _ _)    _ () _
    xc-val (Trunc _ _)   _ () _
    xc-val (Sel _ _ _)   _ () _
    xc-val (Unk _ _)     _ () _

    not-val : ∀ a {q n} → a ∶ widthOf a → (m : HM.Maybe XC) → toXC x a ≡ m → HP.fmap XNot m ≡ HM.Just q
            → (ma : Maybe ℕ) → eval a ≡ ma → map (λ y → bool (y ≡ᵇ 0)) ma ≡ just n → condXI q (+ v) ≡ + n
    not-val a ta HM.Nothing   e ()   _         _  _
    not-val a ta (HM.Just qa) e refl nothing   ea ()
    not-val a ta (HM.Just qa) e refl (just na) ea refl =
      trans (cong (λ z → boolI (eqI z (+ 0))) (xc-val a ta e ea)) (boolI-ok (na ≡ᵇ 0))

    and-val : ∀ a b {q n} → a ∶ widthOf a → b ∶ widthOf b → Both XAnd (toXC x a) (toXC x b) q
            → (ma : Maybe ℕ) → eval a ≡ ma
            → (ma >>= λ y → bif nonzero y then map (λ z → bool (nonzero z)) (eval b) else just 0) ≡ just n
            → condXI q (+ v) ≡ + n
    and-val a b ta tb (both-is qa qb e1 e2 refl) nothing   ea ()
    and-val a b ta tb (both-is qa qb e1 e2 refl) (just ya) ea en =
      trans (cong (λ s → if nonzeroI s then boolI (nonzeroI (condXI qb (+ v))) else (+ 0)) (xc-val a ta e1 ea))
            (and-by b qb ya tb e2 (nonzero ya) refl en)

    and-by : ∀ b qb ya {n} → b ∶ widthOf b → toXC x b ≡ HM.Just qb → (z : Bool) → nonzero ya ≡ z
           → (bif z then map (λ y → bool (nonzero y)) (eval b) else just 0) ≡ just n
           → (if nonzeroI (+ ya) then boolI (nonzeroI (condXI qb (+ v))) else (+ 0)) ≡ + n
    and-by b qb ya tb e2 false z refl =
      cong (λ c → if c then boolI (nonzeroI (condXI qb (+ v))) else (+ 0)) (nz-false ya z)
    and-by b qb ya tb e2 true  z en =
      trans (cong (λ c → if c then boolI (nonzeroI (condXI qb (+ v))) else (+ 0)) (nz-true ya z))
            (and-b b qb tb e2 (eval b) refl en)

    and-b : ∀ b qb {n} → b ∶ widthOf b → toXC x b ≡ HM.Just qb → (mb : Maybe ℕ) → eval b ≡ mb
          → map (λ y → bool (nonzero y)) mb ≡ just n → boolI (nonzeroI (condXI qb (+ v))) ≡ + n
    and-b b qb tb e2 nothing   eb ()
    and-b b qb tb e2 (just yb) eb refl =
      trans (cong (λ s → boolI (nonzeroI s)) (xc-val b tb e2 eb))
            (trans (cong boolI (nonzeroI-ok yb)) (boolI-ok (nonzero yb)))

    or-val : ∀ a b {q n} → a ∶ widthOf a → b ∶ widthOf b → Both XOr (toXC x a) (toXC x b) q
           → (ma : Maybe ℕ) → eval a ≡ ma
           → (ma >>= λ y → bif nonzero y then just 1 else map (λ z → bool (nonzero z)) (eval b)) ≡ just n
           → condXI q (+ v) ≡ + n
    or-val a b ta tb (both-is qa qb e1 e2 refl) nothing   ea ()
    or-val a b ta tb (both-is qa qb e1 e2 refl) (just ya) ea en =
      trans (cong (λ s → if nonzeroI s then (+ 1) else boolI (nonzeroI (condXI qb (+ v)))) (xc-val a ta e1 ea))
            (or-by b qb ya tb e2 (nonzero ya) refl en)

    or-by : ∀ b qb ya {n} → b ∶ widthOf b → toXC x b ≡ HM.Just qb → (z : Bool) → nonzero ya ≡ z
          → (bif z then just 1 else map (λ y → bool (nonzero y)) (eval b)) ≡ just n
          → (if nonzeroI (+ ya) then (+ 1) else boolI (nonzeroI (condXI qb (+ v)))) ≡ + n
    or-by b qb ya tb e2 true  z refl =
      cong (λ c → if c then (+ 1) else boolI (nonzeroI (condXI qb (+ v)))) (nz-true ya z)
    or-by b qb ya tb e2 false z en =
      trans (cong (λ c → if c then (+ 1) else boolI (nonzeroI (condXI qb (+ v)))) (nz-false ya z))
            (and-b b qb tb e2 (eval b) refl en)

