-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- +, - and * of the numbers themselves (plan 0.16, section 4, C6b): where
-- the printer's bounds say the result fits the operands' common type, the
-- operator in that type is the numbers' result (never undefined), its
-- low n bits the IR's, within the printed bound.
module Anamorph.C.PrintE.Sound.NatCases where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty; COp; CAdd; CSub; CMul; EBin; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; common; CEnv)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-r)
open import Anamorph.Prim using (maxI; leI; addI)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP; nonnegP; w1P; sgn1P; swP; capT)
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; T-true; F-T; up; ufitsB; nn-fits; num-conv-sh)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.Widen using (hand-l; handR; notF)
open import Anamorph.C.PrintE.Sound.Arith using (SB; SB-sgn; SB-mono; opIx; opSB; add-SB; sub-SB; mul-SB; add-nat; mul-nat)

-- ---------------------------------------------------------------------------
-- The printer's integer bounds, as numbers

-- (the larger of two, as maxI picks it)
maxSel : ∀ a b c → (a ℕ.≤ᵇ b) ≡ c → Σ ℕ (λ m → ((if c then + b else + a) ≡ + m) ⊗ ((a ≤ m) ⊗ (b ≤ m)))
maxSel a b true  e = b , refl , le-T a b e , ℕP.≤-refl
maxSel a b false e = a , refl , ℕP.≤-refl , ℕP.≰⇒≥ (λ le → F-T (a ℕ.≤ᵇ b) e (ℕP.≤⇒≤ᵇ le))

maxP : ∀ a b → Σ ℕ (λ m → (maxI (+ a) (+ b) ≡ + m) ⊗ ((a ≤ m) ⊗ (b ≤ m)))
maxP a b = maxSel a b (a ℕ.≤ᵇ b) refl

-- (one more)
plus1 : ∀ m → addI (+ m) (+ 1) ≡ + suc m
plus1 m = cong +_ (ℕP.+-comm m 1)

-- (the sign bits of an operand: its half range's index, plus one)
swSel : ∀ b k → (HP.if b then maxI (+ 1) (+ k) else addI (+ k) (+ 1)) ≡ + suc (opIx b k)
swSel true  zero    = refl
swSel true  (suc k) = refl
swSel false k       = plus1 k

swP-eq : ∀ p k → pw p ≡ + k → swP p ≡ + suc (opIx (pneg p) k)
swP-eq p k e = trans (cong (λ q → HP.if pneg p then maxI (+ 1) q else addI q (+ 1)) e) (swSel (pneg p) k)

-- (a number of w bits, not negative, fits a type of w bits or more, less
-- one for a sign)
fitsCapU : ∀ U → Shape U → ∀ w x → x < 2 ^ w → leI (+ w) (capT U) ≡ true → fits U (+ x) ≡ true
fitsCapU .(Ty false (+ suc m)) (false , m , refl) w x h t = ufitsB (suc m) x (up h (le-T w (suc m) t))
fitsCapU .(Ty true (+ suc m))  (true  , m , refl) w x h t = nn-fits true m x (up h (le-T w m t))

-- (a signed type's half range)
fitsSgn : ∀ U s m → U ≡ Ty s (+ suc m) → s ≡ true → ∀ k z → k ≤ m → SB k z → fits U z ≡ true
fitsSgn .(Ty true (+ suc m)) .true m refl refl k z le h = SB-sgn (suc m) z (SB-mono le h)

-- (a sum within a half range one bit wider than both)
addSB2 : ∀ ia ib c → suc ia ≤ c → suc ib ≤ c → ∀ x y → SB ia x → SB ib y → SB c (x ℤ.+ y)
addSB2 ia ib (suc c) (ℕ.s≤s l1) (ℕ.s≤s l2) x y sx sy = add-SB ia ib c l1 l2 x y sx sy

subSB2 : ∀ ia ib c → suc ia ≤ c → suc ib ≤ c → ∀ x y → SB ia x → SB ib y → SB c (x ℤ.- y)
subSB2 ia ib (suc c) (ℕ.s≤s l1) (ℕ.s≤s l2) x y sx sy = sub-SB ia ib c l1 l2 x y sx sy

-- (a number that fits the unsigned type of k bits)
natV : ∀ k z → fits (Ty false (+ k)) z ≡ true → Σ ℕ (λ x → (z ≡ + x) ⊗ (x < 2 ^ k))
natV k (+ x)    h = x , refl , lt-T x (2 ^ k) (∧-r h)
natV k -[1+ x ] ()

-- ---------------------------------------------------------------------------
-- The cases

module NC (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ
  open NatM j ρ

  -- An operand's bound, of its number, by its bits k.
  kOf : ∀ p {n v} → Ok n v p → ℕ
  kOf p o = proj₁ (Ok.okPos o)

  kEq : ∀ p {n v} (o : Ok n v p) → pw p ≡ + kOf p o
  kEq p o = proj₂ (Ok.okPos o)

  bndK : ∀ p {n v} (o : Ok n v p) → Bound (pneg p) (+ kOf p o) (zOf p o)
  bndK p o = subst (λ U → Bound (pneg p) (+ kOf p o) (num U (Ok.okX o))) (sym (Ok.okTy o))
               (subst (λ q → Bound (pneg p) q (num (pt p) (Ok.okX o))) (kEq p o) (Ok.okBnd o))

  -- (not negative: a number below 2^k)
  natOf : ∀ p {n v} (o : Ok n v p) → pneg p ≡ false → Σ ℕ (λ x → (zOf p o ≡ + x) ⊗ (x < 2 ^ kOf p o))
  natOf p o e = natV (kOf p o) (zOf p o) (subst (λ c → Bound c (+ kOf p o) (zOf p o)) e (bndK p o))

  -- (else in its half range)
  ixOf : ∀ p {n v} → Ok n v p → ℕ
  ixOf p o = opIx (pneg p) (kOf p o)

  sbOf : ∀ p {n v} (o : Ok n v p) → SB (ixOf p o) (zOf p o)
  sbOf p o = opSB (pneg p) (kOf p o) (zOf p o) (bndK p o)

  swOf : ∀ p {n v} (o : Ok n v p) → swP p ≡ + suc (ixOf p o)
  swOf p o = swP-eq p (kOf p o) (kEq p o)

  -- (a number that fits the common type keeps its value converted there)
  keep : ∀ a b {n va vb} (oa : Ok n va a) (ob : Ok n vb b) p {v} (o : Ok n v p) → fits (TC a b) (zOf p o) ≡ true →
         num (TC a b) (cast (TC a b) (CS.tyOf (pe p)) (Ok.okX o)) ≡ zOf p o
  keep a b oa ob p o f = num-conv-sh (TC a b) (tcSh a b oa ob) (zOf p o) f

  -- (the printer's common type is C's)
  tcP : ∀ a b {n va vb} (oa : Ok n va a) (ob : Ok n vb b) → commonTy (pt a) (pt b) ≡ TC a b
  tcP a b oa ob = sym (tcEq a b oa ob)

  -- (+, -, * as natGen takes them)
  addG : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) neg w → _ → _ → _ → _ → Ok n (mod2 n (+ va ℤ.+ + vb)) (natP CAdd a b neg (+ w))
  addG = natGen CAdd ℤ._+_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2-+ˡ mod2-+ʳ

  subG : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) neg w → _ → _ → _ → _ → Ok n (mod2 n (+ va ℤ.- + vb)) (natP CSub a b neg (+ w))
  subG = natGen CSub ℤ._-_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2--ˡ mod2--ʳ

  mulG : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) neg w → _ → _ → _ → _ → Ok n (mod2 n (+ va ℤ.* + vb)) (natP CMul a b neg (+ w))
  mulG = natGen CMul ℤ._*_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2-*ˡ mod2-*ʳ

  -- Both not negative, the sum's bits within the common type.
  module AddN {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b)
              (t : (nonnegP a b HP.&& leI (w1P a b) (capT (commonTy (pt a) (pt b)))) ≡ true) where
    ea : pneg a ≡ false
    ea = notF (pneg a) (hand-l (HP.not (pneg a)) _ (hand-l (nonnegP a b) _ t))
    eb : pneg b ≡ false
    eb = notF (pneg b) (handR (HP.not (pneg a)) _ (hand-l (nonnegP a b) _ t))
    xa xb : ℕ
    xa = proj₁ (natOf a oa ea)
    xb = proj₁ (natOf b ob eb)
    za : zOf a oa ≡ + xa
    za = proj₁ (proj₂ (natOf a oa ea))
    zb : zOf b ob ≡ + xb
    zb = proj₁ (proj₂ (natOf b ob eb))
    ha : xa < 2 ^ kOf a oa
    ha = proj₂ (proj₂ (natOf a oa ea))
    hb : xb < 2 ^ kOf b ob
    hb = proj₂ (proj₂ (natOf b ob eb))
    c : ℕ
    c = proj₁ (maxP (kOf a oa) (kOf b ob))
    lac : kOf a oa ≤ c
    lac = proj₁ (proj₂ (proj₂ (maxP (kOf a oa) (kOf b ob))))
    lbc : kOf b ob ≤ c
    lbc = proj₂ (proj₂ (proj₂ (maxP (kOf a oa) (kOf b ob))))
    wEq : w1P a b ≡ + suc c
    wEq = trans (cong (λ q → addI q (+ 1)) (trans (cong₂ maxI (kEq a oa) (kEq b ob)) (proj₁ (proj₂ (maxP (kOf a oa) (kOf b ob))))))
                (plus1 c)
    tc : leI (+ suc c) (capT (TC a b)) ≡ true
    tc = subst₂ (λ q U → leI q (capT U) ≡ true) wEq (tcP a b oa ob) (handR (nonnegP a b) _ t)
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    sum< : xa ℕ.+ xb < 2 ^ suc c
    sum< = add-nat (kOf a oa) (kOf b ob) c lac lbc xa xb ha hb
    fa : fits (TC a b) (zOf a oa) ≡ true
    fa = subst (λ z → fits (TC a b) z ≡ true) (sym za) (fitsCapU (TC a b) sh (suc c) xa (up ha (ℕP.≤-trans lac (ℕP.n≤1+n c))) tc)
    fb : fits (TC a b) (zOf b ob) ≡ true
    fb = subst (λ z → fits (TC a b) z ≡ true) (sym zb) (fitsCapU (TC a b) sh (suc c) xb (up hb (ℕP.≤-trans lbc (ℕP.n≤1+n c))) tc)
    ft : fits (TC a b) (zOf a oa ℤ.+ zOf b ob) ≡ true
    ft = subst₂ (λ u v → fits (TC a b) (u ℤ.+ v) ≡ true) (sym za) (sym zb) (fitsCapU (TC a b) sh (suc c) (xa ℕ.+ xb) sum< tc)
    bd : Bound false (+ suc c) (zOf a oa ℤ.+ zOf b ob)
    bd = subst₂ (λ u v → Bound false (+ suc c) (u ℤ.+ v)) (sym za) (sym zb) (ufitsB (suc c) (xa ℕ.+ xb) sum<)
    res : Ok n (mod2 n (+ va ℤ.+ + vb)) (natP CAdd a b false (w1P a b))
    res = subst (λ q → Ok n (mod2 n (+ va ℤ.+ + vb)) (natP CAdd a b false q)) (sym wEq)
            (addG n va vb a b oa ob false (suc c) (keep a b oa ob a oa fa) (keep a b oa ob b ob fb) ft bd)

  -- The common type signed, the operands' half ranges with one more bit
  -- within it: the sum and the difference.
  module SgnT {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (w : ℤ)
              (t : (sgn (commonTy (pt a) (pt b)) HP.&& leI w (tbits (commonTy (pt a) (pt b)))) ≡ true) where
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    m : ℕ
    m = proj₁ (proj₂ sh)
    tEq : TC a b ≡ Ty (proj₁ sh) (+ suc m)
    tEq = proj₂ (proj₂ sh)
    sT : proj₁ sh ≡ true
    sT = trans (cong sgn (sym tEq)) (subst (λ U → sgn U ≡ true) (tcP a b oa ob) (hand-l (sgn (commonTy (pt a) (pt b))) _ t))
    wle : leI w (+ suc m) ≡ true
    wle = subst (λ U → leI w (tbits U) ≡ true) (trans (tcP a b oa ob) tEq) (handR (sgn (commonTy (pt a) (pt b))) _ t)
    -- (a half range within the type fits it)
    fitsK : ∀ k z → k ≤ m → SB k z → fits (TC a b) z ≡ true
    fitsK k z le h = fitsSgn (TC a b) (proj₁ sh) m tEq sT k z le h

  module AddS {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b)
              (t : (sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b)))) ≡ true) where
    open SgnT a b oa ob (sgn1P a b) t
    ia ib : ℕ
    ia = ixOf a oa
    ib = ixOf b ob
    c : ℕ
    c = proj₁ (maxP (suc ia) (suc ib))
    lac : suc ia ≤ c
    lac = proj₁ (proj₂ (proj₂ (maxP (suc ia) (suc ib))))
    lbc : suc ib ≤ c
    lbc = proj₂ (proj₂ (proj₂ (maxP (suc ia) (suc ib))))
    wEq : sgn1P a b ≡ + suc c
    wEq = trans (cong (λ q → addI q (+ 1)) (trans (cong₂ maxI (swOf a oa) (swOf b ob)) (proj₁ (proj₂ (maxP (suc ia) (suc ib))))))
                (plus1 c)
    cm : c ≤ m
    cm = ℕP.≤-pred (le-T (suc c) (suc m) (subst (λ q → leI q (+ suc m) ≡ true) wEq wle))
    fa : fits (TC a b) (zOf a oa) ≡ true
    fa = fitsK ia (zOf a oa) (ℕP.≤-trans (ℕP.n≤1+n ia) (ℕP.≤-trans lac cm)) (sbOf a oa)
    fb : fits (TC a b) (zOf b ob) ≡ true
    fb = fitsK ib (zOf b ob) (ℕP.≤-trans (ℕP.n≤1+n ib) (ℕP.≤-trans lbc cm)) (sbOf b ob)
    sAdd : SB c (zOf a oa ℤ.+ zOf b ob)
    sAdd = addSB2 ia ib c lac lbc (zOf a oa) (zOf b ob) (sbOf a oa) (sbOf b ob)
    sSub : SB c (zOf a oa ℤ.- zOf b ob)
    sSub = subSB2 ia ib c lac lbc (zOf a oa) (zOf b ob) (sbOf a oa) (sbOf b ob)
    resAdd : Ok n (mod2 n (+ va ℤ.+ + vb)) (natP CAdd a b true (sgn1P a b))
    resAdd = subst (λ q → Ok n (mod2 n (+ va ℤ.+ + vb)) (natP CAdd a b true q)) (sym wEq)
               (addG n va vb a b oa ob true (suc c) (keep a b oa ob a oa fa) (keep a b oa ob b ob fb)
                     (fitsK c _ cm sAdd) (SB-sgn (suc c) _ sAdd))
    resSub : Ok n (mod2 n (+ va ℤ.- + vb)) (natP CSub a b true (sgn1P a b))
    resSub = subst (λ q → Ok n (mod2 n (+ va ℤ.- + vb)) (natP CSub a b true q)) (sym wEq)
               (subG n va vb a b oa ob true (suc c) (keep a b oa ob a oa fa) (keep a b oa ob b ob fb)
                     (fitsK c _ cm sSub) (SB-sgn (suc c) _ sSub))

  -- The product, signed: the sum of the sign bits.
  module MulS {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b)
              (t : (sgn (commonTy (pt a) (pt b)) HP.&& leI (addI (swP a) (swP b)) (tbits (commonTy (pt a) (pt b)))) ≡ true) where
    open SgnT a b oa ob (addI (swP a) (swP b)) t
    ia ib : ℕ
    ia = ixOf a oa
    ib = ixOf b ob
    wEq : addI (swP a) (swP b) ≡ + (suc ia ℕ.+ suc ib)
    wEq = cong₂ addI (swOf a oa) (swOf b ob)
    cm : ia ℕ.+ suc ib ≤ m
    cm = ℕP.≤-pred (le-T (suc ia ℕ.+ suc ib) (suc m) (subst (λ q → leI q (+ suc m) ≡ true) wEq wle))
    fa : fits (TC a b) (zOf a oa) ≡ true
    fa = fitsK ia (zOf a oa) (ℕP.≤-trans (ℕP.m≤m+n ia (suc ib)) cm) (sbOf a oa)
    fb : fits (TC a b) (zOf b ob) ≡ true
    fb = fitsK ib (zOf b ob) (ℕP.≤-trans (ℕP.≤-trans (ℕP.n≤1+n ib) (ℕP.m≤n+m (suc ib) ia)) cm) (sbOf b ob)
    sMul : SB (ia ℕ.+ suc ib) (zOf a oa ℤ.* zOf b ob)
    sMul = subst (λ k → SB k (zOf a oa ℤ.* zOf b ob)) (sym (ℕP.+-suc ia ib)) (mul-SB ia ib (zOf a oa) (zOf b ob) (sbOf a oa) (sbOf b ob))
    res : Ok n (mod2 n (+ va ℤ.* + vb)) (natP CMul a b true (addI (swP a) (swP b)))
    res = subst (λ q → Ok n (mod2 n (+ va ℤ.* + vb)) (natP CMul a b true q)) (sym wEq)
            (mulG n va vb a b oa ob true (suc ia ℕ.+ suc ib) (keep a b oa ob a oa fa) (keep a b oa ob b ob fb)
                  (fitsK (ia ℕ.+ suc ib) _ cm sMul) (SB-sgn (suc ia ℕ.+ suc ib) _ sMul))

  -- The product, not negative: the sum of the bits.
  module MulN {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b)
              (t : (nonnegP a b HP.&& leI (addI (pw a) (pw b)) (capT (commonTy (pt a) (pt b)))) ≡ true) where
    ea : pneg a ≡ false
    ea = notF (pneg a) (hand-l (HP.not (pneg a)) _ (hand-l (nonnegP a b) _ t))
    eb : pneg b ≡ false
    eb = notF (pneg b) (handR (HP.not (pneg a)) _ (hand-l (nonnegP a b) _ t))
    ka kb xa xb : ℕ
    ka = kOf a oa
    kb = kOf b ob
    xa = proj₁ (natOf a oa ea)
    xb = proj₁ (natOf b ob eb)
    za : zOf a oa ≡ + xa
    za = proj₁ (proj₂ (natOf a oa ea))
    zb : zOf b ob ≡ + xb
    zb = proj₁ (proj₂ (natOf b ob eb))
    ha : xa < 2 ^ ka
    ha = proj₂ (proj₂ (natOf a oa ea))
    hb : xb < 2 ^ kb
    hb = proj₂ (proj₂ (natOf b ob eb))
    wEq : addI (pw a) (pw b) ≡ + (ka ℕ.+ kb)
    wEq = cong₂ addI (kEq a oa) (kEq b ob)
    tc : leI (+ (ka ℕ.+ kb)) (capT (TC a b)) ≡ true
    tc = subst₂ (λ q U → leI q (capT U) ≡ true) wEq (tcP a b oa ob) (handR (nonnegP a b) _ t)
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    prod< : xa ℕ.* xb < 2 ^ (ka ℕ.+ kb)
    prod< = mul-nat ka kb xa xb ha hb
    zz : zOf a oa ℤ.* zOf b ob ≡ + (xa ℕ.* xb)
    zz = trans (cong₂ ℤ._*_ za zb) (sym (ℤP.pos-* xa xb))
    fa : fits (TC a b) (zOf a oa) ≡ true
    fa = subst (λ z → fits (TC a b) z ≡ true) (sym za) (fitsCapU (TC a b) sh (ka ℕ.+ kb) xa (up ha (ℕP.m≤m+n ka kb)) tc)
    fb : fits (TC a b) (zOf b ob) ≡ true
    fb = subst (λ z → fits (TC a b) z ≡ true) (sym zb) (fitsCapU (TC a b) sh (ka ℕ.+ kb) xb (up hb (ℕP.m≤n+m kb ka)) tc)
    res : Ok n (mod2 n (+ va ℤ.* + vb)) (natP CMul a b false (addI (pw a) (pw b)))
    res = subst (λ q → Ok n (mod2 n (+ va ℤ.* + vb)) (natP CMul a b false q)) (sym wEq)
            (mulG n va vb a b oa ob false (ka ℕ.+ kb) (keep a b oa ob a oa fa) (keep a b oa ob b ob fb)
                  (subst (λ z → fits (TC a b) z ≡ true) (sym zz) (fitsCapU (TC a b) sh (ka ℕ.+ kb) (xa ℕ.* xb) prod< tc))
                  (subst (Bound false (+ (ka ℕ.+ kb))) (sym zz) (ufitsB (ka ℕ.+ kb) (xa ℕ.* xb) prod<)))
