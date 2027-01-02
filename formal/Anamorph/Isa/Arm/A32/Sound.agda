-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A32's decoder (Anamorph.Isa.Arm.A32): what it gives is an instruction the
-- lifter is proved of (`decode-good`), and a word made of a class's fields
-- is decoded as that class with those fields (`decode-of-fields`), so no
-- class hides another.
module Anamorph.Isa.Arm.A32.Sound where

import Data.Bool.Base as Bl
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prelude using (_&&_; _||_; not)
import Haskell.Prelude as B
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
import Haskell.Prim.Tuple as HT

open import Anamorph.Isa.Arm.A32
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Spec using (Good; Good2; GoodA; Apart; Two; numR; inside; Out; Once)
open import Anamorph.Isa.Table
import Anamorph.Isa.Table.Sound as T
open import Anamorph.Prim using (eqI; leI; addI; subI; modI; divI)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- The fields' meanings

private
  not-pc : ∀ d → d < 16 → eqI (+ d) (+ 15) ≡ False → regOf (+ d) ≡ PC → ⊥
  not-pc 0  _ _ ()
  not-pc 1  _ _ ()
  not-pc 2  _ _ ()
  not-pc 3  _ _ ()
  not-pc 4  _ _ ()
  not-pc 5  _ _ ()
  not-pc 6  _ _ ()
  not-pc 7  _ _ ()
  not-pc 8  _ _ ()
  not-pc 9  _ _ ()
  not-pc 10 _ _ ()
  not-pc 11 _ _ ()
  not-pc 12 _ _ ()
  not-pc 13 _ _ ()
  not-pc 14 _ _ ()
  not-pc 15 _ () _
  not-pc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc d)))))))))))))))) l _ _ =
    ⊥-elim (NP.<⇒≱ l (NP.m≤m+n 16 d))

  imm-good : ∀ r i → Good2 (expandImm r i)
  imm-good r i = by (eqI r (+ 0))
    where by : ∀ b {v c} → Good2 (if b then Imm i Nothing else Imm v (Just c))
          by True  = tt
          by False = tt

  shift-good : ∀ m k h → h < 32 → Good2 (immShift m k (+ h))
  shift-good m Lsl zero    l = tt
  shift-good m Lsr zero    l = NP.≤-refl , refl
  shift-good m Asr zero    l = NP.≤-refl , refl
  shift-good m Ror zero    l = tt
  shift-good m k   (suc h) l = NP.<⇒≤ l , refl

  data-good : ∀ k s n d b {i} → d < 16 → Good2 b → dataOf k s n (+ d) b ≡ Just i → Good i
  data-good (ToRd o) s n d b l g = by (eqI (+ d) (+ 15)) refl
    where by : ∀ q {i} → eqI (+ d) (+ 15) ≡ q → (if q then Nothing else Just (DataP o (eqI s (+ 1)) (regOf (+ d)) (regOf n) b)) ≡ Just i → Good i
          by False e refl = not-pc d l e , g
  data-good (Moves o) s n d b l g = by (eqI (+ d) (+ 15)) (not (eqI n (+ 0))) refl
    where by : ∀ q z {i} → eqI (+ d) (+ 15) ≡ q → (if q || z then Nothing else Just (DataP o (eqI s (+ 1)) (regOf (+ d)) R0 b)) ≡ Just i → Good i
          by False False e refl = not-pc d l e , g
          by False True  e ()
          by True  z     e ()
  data-good (Tests o) s n d b l g = by (eqI (+ d) (+ 0))
    where by : ∀ q {i} → (if q then Just (Test o (regOf n) b) else Nothing) ≡ Just i → Good i
          by True refl = g

  cond-out : ∀ c m {c′ i} → withCond c m ≡ Just (c′ HT., i) → m ≡ Just i
  cond-out c (Just j) = by (eqI c (+ 15))
    where by : ∀ q {c′ i} → (if q then Nothing else Just (condOf c HT., j)) ≡ Just (c′ HT., i) → Just j ≡ Just i
          by False refl = refl

  noPc-out : ∀ m r d n i {j} → noPc m r d n i ≡ Just j → i ≡ Just j
  noPc-out m r d n i = by (eqI m (+ 15) || (eqI r (+ 15) || (eqI d (+ 15) || eqI n (+ 15))))
    where by : ∀ q {j} → (if q then Nothing else i) ≡ Just j → i ≡ Just j
          by False e = e

  -- and then the third and the fourth are not the pc
  noPc-34 : ∀ m r d n i {j} → noPc m r d n i ≡ Just j → (eqI d (+ 15) ≡ False) × (eqI n (+ 15) ≡ False)
  noPc-34 m r d n i = by (eqI m (+ 15)) (eqI r (+ 15)) (eqI d (+ 15)) (eqI n (+ 15))
    where by : ∀ a b c e {j} → (if a || (b || (c || e)) then Nothing else i) ≡ Just j → (c ≡ False) × (e ≡ False)
          by False False False False _ = refl , refl

  -- a register's number is its field
  num-of : ∀ d → d < 16 → numR (regOf (+ d)) ≡ d
  num-of 0  _ = refl
  num-of 1  _ = refl
  num-of 2  _ = refl
  num-of 3  _ = refl
  num-of 4  _ = refl
  num-of 5  _ = refl
  num-of 6  _ = refl
  num-of 7  _ = refl
  num-of 8  _ = refl
  num-of 9  _ = refl
  num-of 10 _ = refl
  num-of 11 _ = refl
  num-of 12 _ = refl
  num-of 13 _ = refl
  num-of 14 _ = refl
  num-of 15 _ = refl
  num-of (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc d)))))))))))))))) l =
    ⊥-elim (NP.<⇒≱ l (NP.m≤m+n 16 d))

  eqI-same : ∀ n → eqI (+ n) (+ n) ≡ True
  eqI-same zero    = refl
  eqI-same (suc n) = eqI-same n

  not-one : ∀ h l → h < 16 → l < 16 → eqI (+ h) (+ l) ≡ False → regOf (+ h) ≡ regOf (+ l) → ⊥
  not-one h l lh ll f e = absurd (trans (sym (trans (cong (λ z → eqI (+ z) (+ l)) same) (eqI-same l))) f)
    where same : h ≡ l
          same = trans (sym (num-of h lh)) (trans (cong numR e) (num-of l ll))
          absurd : True ≡ False → ⊥
          absurd ()

  two-good : ∀ lo hi i₀ {i} → lo < 16 → hi < 16 → eqI (+ hi) (+ 15) ≡ False → eqI (+ lo) (+ 15) ≡ False
           → (Two (regOf (+ lo)) (regOf (+ hi)) → Good i₀) → twoOf (+ lo) (+ hi) i₀ ≡ Just i → Good i
  two-good lo hi i₀ ll lh nh nl k = by (eqI (+ hi) (+ lo)) refl
    where by : ∀ q {i} → eqI (+ hi) (+ lo) ≡ q → (if q then Nothing else Just i₀) ≡ Just i → Good i
          by False e refl = k (not-pc lo ll nl , not-pc hi lh nh , not-one hi lo lh ll e)

  mul-good : ∀ k s d a m n {i} → d < 16 → a < 16 → eqI (+ a) (+ 15) ≡ False → eqI (+ d) (+ 15) ≡ False
           → multiply k s (+ d) (+ a) m n ≡ Just i → Good i
  mul-good MMul s d a m n ld la na nd = by (eqI (+ a) (+ 0))
    where by : ∀ q {i} → (if q then Just (MulA s (regOf (+ d)) (regOf n) (regOf m) Nothing) else Nothing) ≡ Just i → Good i
          by True refl = not-pc d ld nd
  mul-good MMla s         d a m n ld la na nd refl = not-pc d ld nd
  mul-good MUmaal False   d a m n ld la na nd e    = two-good a d _ la ld nd na (λ t → t) e
  mul-good MUmaal True    d a m n ld la na nd ()
  mul-good MMls False     d a m n ld la na nd refl = not-pc d ld nd
  mul-good MMls True      d a m n ld la na nd ()
  mul-good (MLong sg ac) s d a m n ld la na nd e   = two-good a d _ la ld nd na (λ t → t) e

  wide-good : ∀ h d v {i} → d < 16 → wide h (+ d) v ≡ Just i → Good i
  wide-good h d v l = by (eqI (+ d) (+ 15)) (eqI h (+ 1)) refl
    where by : ∀ q t {i} → eqI (+ d) (+ 15) ≡ q
             → (if q then Nothing else Just (if t then Top (regOf (+ d)) v else DataP OMov False (regOf (+ d)) R0 (Imm v Nothing))) ≡ Just i → Good i
          by False True  e refl = not-pc d l e
          by False False e refl = not-pc d l e , tt

  -- whatever the group, one of the operation's instructions
  group-good : ∀ g k {ps vs c i} → (∀ o s {j} → k o s ≡ Just j → Good j)
             → T.Fits (groupBits g B.++ Fix (+ 3) ps ∷ Free (+ 4) ∷ []) vs → grouped g k vs ≡ Just (c HT., i) → Good i
  group-good Low  k h (T.free s _ (T.free o _ (T.fix (T.fix (T.free c _ T.end))))) e = h _ _ (cond-out (+ c) _ e)
  group-good High k h (T.free s _ (T.free o _ (T.fix (T.fix (T.free c _ T.end))))) e = h _ _ (cond-out (+ c) _ e)
  group-good Flag k h (T.fix (T.free o _ (T.fix (T.fix (T.free c _ T.end))))) e      = h _ _ (cond-out (+ c) _ e)

  imm-built : ∀ g {vs c i} → T.Fits (pImm g) vs → build (DImm g) vs ≡ Just (c HT., i) → Good i
  imm-built g (T.free i _ (T.free r _ (T.free d l (T.free n _ f)))) =
    group-good g _ (λ o s → data-good o s (+ n) d _ l (imm-good (+ r) (+ i))) f

  shift-built : ∀ g {vs c i} → T.Fits (pShift g) vs → build (DShift g) vs ≡ Just (c HT., i) → Good i
  shift-built g (T.free m _ (T.fix (T.free k _ (T.free h lh (T.free d l (T.free n _ f)))))) =
    group-good g _ (λ o s → data-good o s (+ n) d _ l (shift-good (regOf (+ m)) (shiftOf (+ k)) h lh)) f

  byReg-built : ∀ g {vs c i} → T.Fits (pByReg g) vs → build (DByReg g) vs ≡ Just (c HT., i) → Good i
  byReg-built g (T.free m _ (T.fix (T.free k _ (T.fix (T.free r _ (T.free d l (T.free n _ f))))))) =
    group-good g _ (λ o s e → data-good o s (+ n) d _ l tt (noPc-out (+ m) (+ r) (+ d) (+ n) _ e)) f

  mul-built : ∀ {vs c i} → T.Fits pMul vs → build DMul vs ≡ Just (c HT., i) → Good i
  mul-built (T.free n _ (T.fix (T.free m _ (T.free a la (T.free d ld (T.free s _ (T.free o _ (T.fix (T.free c _ T.end))))))))) e = by (cond-out (+ c) _ e)
    where by : ∀ {i} → noPc (+ n) (+ m) (+ a) (+ d) (multiply (mulOf (+ o)) (eqI (+ s) (+ 1)) (+ d) (+ a) (+ m) (+ n)) ≡ Just i → Good i
          by q = mul-good (mulOf (+ o)) (eqI (+ s) (+ 1)) d a (+ m) (+ n) ld la
                   (proj₁ (noPc-34 (+ n) (+ m) (+ a) (+ d) _ q)) (proj₂ (noPc-34 (+ n) (+ m) (+ a) (+ d) _ q)) (noPc-out (+ n) (+ m) (+ a) (+ d) _ q)

  wide-built : ∀ {vs c i} → T.Fits pWide vs → build DWide vs ≡ Just (c HT., i) → Good i
  wide-built (T.free v _ (T.free d l (T.free u _ (T.fix (T.free h _ (T.fix (T.free c _ T.end))))))) e = wide-good (+ h) d _ l (cond-out (+ c) _ e)

  clz-built : ∀ {vs c i} → T.Fits pClz vs → build DClz vs ≡ Just (c HT., i) → Good i
  clz-built (T.free m _ (T.fix (T.fix (T.free d l (T.fix (T.fix (T.free c _ T.end))))))) e = by (cond-out (+ c) _ e)
    where by : ∀ {i} → noPc (+ m) (+ m) (+ d) (+ d) (Just (Zeros (regOf (+ d)) (regOf (+ m)))) ≡ Just i → Good i
          by {i} q = at (noPc-out (+ m) (+ m) (+ d) (+ d) _ q)
            where at : Just (Zeros (regOf (+ d)) (regOf (+ m))) ≡ Just i → Good i
                  at refl = not-pc d l (proj₁ (noPc-34 (+ m) (+ m) (+ d) (+ d) _ q))

  access-good : ∀ sz sg l t a {i} → (regOf (+ t) ≡ PC → ⊥) → GoodA a → Apart (regOf (+ t)) a
              → access sz sg l (regOf (+ t)) a ≡ Just i → Good i
  access-good sz sg l t a nt g ap = by (eqI l (+ 1)) sg
    where by : ∀ q z {i} → (if q then Just (Ldr sz sg (regOf (+ t)) a) else (if z then Nothing else Just (Str sz (regOf (+ t)) a))) ≡ Just i → Good i
          by True  z     refl = nt , g , ap
          by False False refl = g
          by False True  ()

  transfer-good : ∀ sz sg b t n l w u p {i} → t < 16 → n < 16 → Good2 b → transfer sz sg b (+ t) (+ n) l w u p ≡ Just i → Good i
  transfer-good sz sg b t n l w u p lt ln g = by (eqI (+ t) (+ 15)) refl
    where
    a : Mode → Addr
    a m = At (regOf (+ n)) (eqI u (+ 1)) b m
    k : Mode → Maybe Insn
    k m = access sz sg l (regOf (+ t)) (a m)
    written : (regOf (+ t) ≡ PC → ⊥) → ∀ m → GoodA (a m) → Apart (regOf (+ t)) (a m) → ∀ {i} → k m ≡ Just i → Good i
    written nt m ga ap = access-good sz sg l t (a m) nt ga ap
    back : (regOf (+ t) ≡ PC → ⊥) → ∀ m → ((regOf (+ n) ≡ PC → ⊥) → GoodA (a m)) → ((regOf (+ n) ≡ regOf (+ t) → ⊥) → Apart (regOf (+ t)) (a m))
         → ∀ q z {i} → eqI (+ n) (+ 15) ≡ q → eqI (+ n) (+ t) ≡ z → (if q || z then Nothing else k m) ≡ Just i → Good i
    back nt m ga ap False False e f = written nt m (ga (not-pc n ln e)) (ap (not-one n t ln lt f))
    back nt m ga ap False True  e f ()
    back nt m ga ap True  z     e f ()
    at : (regOf (+ t) ≡ PC → ⊥) → ∀ m {i} → based (+ n) (+ t) m k ≡ Just i → Good i
    at nt (Just Off)  = written nt Off g tt
    at nt (Just Pre)  = back nt Pre (λ x → x , g) (λ x → x) _ _ refl refl
    at nt (Just Post) = back nt Post (λ x → x , g) (λ x → x) _ _ refl refl
    by : ∀ q {i} → eqI (+ t) (+ 15) ≡ q → (if q then Nothing else based (+ n) (+ t) (modeOf p w) k) ≡ Just i → Good i
    by False e = at (not-pc t lt e) (modeOf p w)

  offset-out : ∀ m i {j} → offsetReg m i ≡ Just j → i ≡ Just j
  offset-out m i = by (eqI m (+ 15))
    where by : ∀ q {j} → (if q then Nothing else i) ≡ Just j → i ≡ Just j
          by False e = e

  loadI-built : ∀ {vs c i} → T.Fits pLoadI vs → build DLoadI vs ≡ Just (c HT., i) → Good i
  loadI-built (T.free i _ (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.free b _ (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))) e =
    by (eqI (+ t) (+ 15)) (cond-out (+ c) _ e)
    where
    by : ∀ q {j} → (if q then popped (+ i) (+ n) (+ l) (+ w) (+ b) (+ u) (+ p) else transfer (if eqI (+ b) (+ 1) then SByte else SWord) False (Imm (+ i) Nothing) (+ t) (+ n) (+ l) (+ w) (+ u) (+ p)) ≡ Just j → Good j
    by True  q = at (eqI (+ n) (+ 13) && (eqI (+ i) (+ 4) && (eqI (+ l) (+ 1) && (eqI (+ w) (+ 0) && (eqI (+ b) (+ 0) && (eqI (+ u) (+ 1) && eqI (+ p) (+ 0))))))) q
      where at : ∀ z {j} → (if z then Just (Leave SP (+ 0) (Just (+ 4)) []) else Nothing) ≡ Just j → Good j
            at True refl = (λ ()) , tt , tt
    by False q = transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln tt q

  loadR-built : ∀ {vs c i} → T.Fits pLoadR vs → build DLoadR vs ≡ Just (c HT., i) → Good i
  loadR-built (T.free m _ (T.fix (T.free k _ (T.free h lh (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.free b _ (T.free u _ (T.free p _ (T.fix (T.free c _ T.end))))))))))))) e =
    transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln (shift-good (regOf (+ m)) (shiftOf (+ k)) h lh) (offset-out (+ m) _ (cond-out (+ c) _ e))

  halfI-built : ∀ {vs c i} → T.Fits pHalfI vs → build DHalfI vs ≡ Just (c HT., i) → Good i
  halfI-built (T.free i _ (T.fix (T.free j _ (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))))) e =
    transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln tt (cond-out (+ c) _ e)

  halfR-built : ∀ {vs c i} → T.Fits pHalfR vs → build DHalfR vs ≡ Just (c HT., i) → Good i
  halfR-built (T.free m _ (T.fix (T.fix (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))))) e =
    transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln tt (offset-out (+ m) _ (cond-out (+ c) _ e))

  signI-built : ∀ {vs c i} → T.Fits pSignI vs → build DSignI vs ≡ Just (c HT., i) → Good i
  signI-built (T.free i _ (T.fix (T.free h _ (T.fix (T.free j _ (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))))))) e =
    transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln tt (cond-out (+ c) _ e)

  signR-built : ∀ {vs c i} → T.Fits pSignR vs → build DSignR vs ≡ Just (c HT., i) → Good i
  signR-built (T.free m _ (T.fix (T.free h _ (T.fix (T.fix (T.free t lt (T.free n ln (T.free l _ (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))))))) e =
    transfer-good _ _ _ t n (+ l) (+ w) (+ u) (+ p) lt ln tt (offset-out (+ m) _ (cond-out (+ c) _ e))

  le-of : ∀ m n → leI (+ m) (+ n) ≡ True → m ≤ n
  le-of m n e = NP.≤ᵇ⇒≤ m n (is e)
    where is : ∀ {b} → b ≡ True → Bl.T b
          is refl = tt

  turned-good : ∀ m r → r < 4 → Good2 (turned (+ m) (+ r))
  turned-good m 0 _ = tt
  turned-good m 1 _ = NP.m≤m+n 8 24 , refl
  turned-good m 2 _ = NP.m≤m+n 16 16 , refl
  turned-good m 3 _ = NP.m≤m+n 24 8 , refl
  turned-good m (suc (suc (suc (suc r)))) l = ⊥-elim (NP.<⇒≱ l (NP.m≤m+n 4 r))

  field-built : ∀ {vs c i} → T.Fits pField vs → build DField vs ≡ Just (c HT., i) → Good i
  field-built (T.free m _ (T.fix (T.free o _ (T.free d l (T.free k _ (T.fix (T.free u _ (T.fix (T.free c _ T.end))))))))) e = at (noPc-out (+ m) (+ m) (+ d) (+ d) _ q) (proj₁ (noPc-34 (+ m) (+ m) (+ d) (+ d) _ q))
    where
    i₀ = Bits (not (eqI (+ u) (+ 1))) (+ o) (addI (+ k) (+ 1)) (regOf (+ d)) Nothing (Plain (regOf (+ m)))
    q = cond-out (+ c) _ e
    by : ∀ b {i} → leI (addI (+ o) (addI (+ k) (+ 1))) (+ 32) ≡ b → (if b then Just i₀ else Nothing) ≡ Just i → eqI (+ d) (+ 15) ≡ False → Good i
    by True le refl nd = not-pc d l nd , tt
      , inside refl (cong +_ (NP.+-comm k 1)) (NP.≤-trans (NP.≤-reflexive (cong (o ℕ.+_) (NP.+-comm 1 k))) (le-of (o ℕ.+ (k ℕ.+ 1)) 32 le))
    at : ∀ {i} → within (+ o) (addI (+ k) (+ 1)) i₀ ≡ Just i → eqI (+ d) (+ 15) ≡ False → Good i
    at = by _ refl

  insert-built : ∀ {vs c i} → T.Fits pInsert vs → build DInsert vs ≡ Just (c HT., i) → Good i
  insert-built (T.free n _ (T.fix (T.free o _ (T.free d l (T.free t lt (T.fix (T.free c _ T.end))))))) e = by _ refl (noPc-out (+ d) (+ d) (+ d) (+ d) _ q) (proj₁ (noPc-34 (+ d) (+ d) (+ d) (+ d) _ q))
    where
    q = cond-out (+ c) _ e
    by : ∀ b {i} → leI (+ o) (+ t) ≡ b
       → (if b then Just (Insert (+ o) (addI (subI (+ t) (+ o)) (+ 1)) (regOf (+ d)) (maybeReg (+ n))) else Nothing) ≡ Just i → eqI (+ d) (+ 15) ≡ False → Good i
    by True le refl nd = not-pc d l nd , inside refl (count (t ℕ.∸ o) refl) (NP.≤-trans (NP.≤-reflexive ends) lt)
      where
      o≤t = le-of o t le
      count : ∀ j → j ≡ t ℕ.∸ o → addI (subI (+ t) (+ o)) (+ 1) ≡ + suc j
      count j refl = trans (cong (λ z → addI z (+ 1)) (trans (ℤP.m-n≡m⊖n t o) (ℤP.⊖-≥ o≤t))) (cong +_ (NP.+-comm (t ℕ.∸ o) 1))
      ends : o ℕ.+ suc (t ℕ.∸ o) ≡ suc t
      ends = trans (NP.+-suc o (t ℕ.∸ o)) (cong suc (NP.m+[n∸m]≡n o≤t))

  ext-built : ∀ {vs c i} → T.Fits pExt vs → build DExt vs ≡ Just (c HT., i) → Good i
  ext-built (T.free m _ (T.fix (T.fix (T.free r lr (T.free d l (T.free n _ (T.free h _ (T.fix (T.free u _ (T.fix (T.free c _ T.end))))))))))) e =
    at (eqI (+ h) (+ 1)) (noPc-out (+ m) (+ m) (+ d) (+ d) _ q) (proj₁ (noPc-34 (+ m) (+ m) (+ d) (+ d) _ q))
    where
    q = cond-out (+ c) _ e
    at : ∀ b {i} → Just (Bits (not (eqI (+ u) (+ 1))) (+ 0) (if b then + 16 else + 8) (regOf (+ d)) (maybeReg (+ n)) (turned (+ m) (+ r))) ≡ Just i → eqI (+ d) (+ 15) ≡ False → Good i
    at True  refl nd = not-pc d l nd , turned-good m r lr , inside refl refl (NP.m≤m+n 16 16)
    at False refl nd = not-pc d l nd , turned-good m r lr , inside refl refl (NP.m≤m+n 8 24)

  -- the registers chosen: of the list, so each once
  out-chosen : ∀ t rs x → Out t rs → Out t (chosen rs x)
  out-chosen t []       x o        = tt
  out-chosen t (r ∷ rs) x (ne , o) = by (eqI (modI x (+ 2)) (+ 1))
    where by : ∀ b → Out t (if b then r ∷ chosen rs (divI x (+ 2)) else chosen rs (divI x (+ 2)))
          by True  = ne , out-chosen t rs _ o
          by False = out-chosen t rs _ o

  once-chosen : ∀ rs x → Once rs → Once (chosen rs x)
  once-chosen []       x g            = tt
  once-chosen (r ∷ rs) x (nr , o , g) = by (eqI (modI x (+ 2)) (+ 1))
    where by : ∀ b → Once (if b then r ∷ chosen rs (divI x (+ 2)) else chosen rs (divI x (+ 2)))
          by True  = nr , out-chosen r rs _ o , once-chosen rs _ g
          by False = once-chosen rs _ g

  -- the list, by their numbers: a computation
  apartN : ℕ → List Rn → Bl.Bool
  apartN n []       = Bl.true
  apartN n (r ∷ rs) = Bl.not (n ℕ.≡ᵇ numR r) Bl.∧ apartN n rs

  onceN : List Rn → Bl.Bool
  onceN []       = Bl.true
  onceN (r ∷ rs) = (Bl.not (numR r ℕ.≡ᵇ 15) Bl.∧ apartN (numR r) rs) Bl.∧ onceN rs

  and-both : ∀ {a b} → (a Bl.∧ b) ≡ Bl.true → (a ≡ Bl.true) × (b ≡ Bl.true)
  and-both {Bl.true} e = refl , e

  not-same : ∀ {t} u → Bl.not (numR t ℕ.≡ᵇ numR u) ≡ Bl.true → t ≡ u → ⊥
  not-same {t} .t e refl = no (trans (sym (cong Bl.not (same (numR t)))) e)
    where same : ∀ n → (n ℕ.≡ᵇ n) ≡ Bl.true
          same zero    = refl
          same (suc n) = same n
          no : Bl.false ≡ Bl.true → ⊥
          no ()

  apart-of : ∀ t rs → apartN (numR t) rs ≡ Bl.true → Out t rs
  apart-of t []       e = tt
  apart-of t (r ∷ rs) e = not-same r (proj₁ (and-both e)) , apart-of t rs (proj₂ (and-both {Bl.not (numR t ℕ.≡ᵇ numR r)} e))

  once-of : ∀ rs → onceN rs ≡ Bl.true → Once rs
  once-of []       e = tt
  once-of (r ∷ rs) e = not-same PC (proj₁ (and-both here′)) , apart-of r rs (proj₂ (and-both {Bl.not (numR r ℕ.≡ᵇ 15)} here′)) , once-of rs (proj₂ (and-both {Bl.not (numR r ℕ.≡ᵇ 15) Bl.∧ apartN (numR r) rs} e))
    where here′ = proj₁ (and-both {Bl.not (numR r ℕ.≡ᵇ 15) Bl.∧ apartN (numR r) rs} e)

  numOf-is : ∀ r → numOf r ≡ + numR r
  numOf-is R0  = refl
  numOf-is R1  = refl
  numOf-is R2  = refl
  numOf-is R3  = refl
  numOf-is R4  = refl
  numOf-is R5  = refl
  numOf-is R6  = refl
  numOf-is R7  = refl
  numOf-is R8  = refl
  numOf-is R9  = refl
  numOf-is R10 = refl
  numOf-is R11 = refl
  numOf-is R12 = refl
  numOf-is SP  = refl
  numOf-is LR  = refl
  numOf-is PC  = refl

  not-among : ∀ n rs → n < 16 → among (+ n) rs ≡ False → Out (regOf (+ n)) rs
  not-among n []       l e = tt
  not-among n (r ∷ rs) l e = by (eqI (numOf r) (+ n)) refl e
    where
    by : ∀ b → eqI (numOf r) (+ n) ≡ b → (b || among (+ n) rs) ≡ False → (regOf (+ n) ≡ r → ⊥) × Out (regOf (+ n)) rs
    by False f g = (λ { refl → absurd (trans (sym (trans (cong (λ z → eqI z (+ n)) (trans (numOf-is (regOf (+ n))) (cong +_ (num-of n l)))) (eqI-same n))) f) }) , not-among n rs l g
      where absurd : True ≡ False → ⊥
            absurd ()

  several-good : ∀ b n w u p rs {i} → n < 16 → Once rs → several b (+ n) w u p rs ≡ Just i → Good i
  several-good b n w u p rs l g = by (eqI (+ n) (+ 15)) (B.null rs) b w (among (+ n) rs) refl refl
    where
    insn : Bool → Bool → Insn
    insn b w = (if b then Ldm else Stm) (regOf (+ n)) (startOf u p (bytesOf rs)) (if w then Just (changeOf u (bytesOf rs)) else Nothing) rs
    by : ∀ q z b w a → eqI (+ n) (+ 15) ≡ q → among (+ n) rs ≡ a → ∀ {i}
       → (if q || (z || (w && (a && (b || not (isFirst (+ n) rs))))) then Nothing else Just (insn b w)) ≡ Just i → Good i
    by False False True  True  False e f refl = not-pc n l e , g , not-among n rs l f
    by False False True  True  True  e f ()
    by False False True  False a     e f refl = not-pc n l e , g , tt
    by False False False True  False e f refl = not-pc n l e , g
    by False False False False a     e f refl = not-pc n l e , g
    by False False False True  True  e f      = last (isFirst (+ n) rs)
      where last : ∀ z {i} → (if not z then Nothing else Just (insn False True)) ≡ Just i → Good i
            last True refl = not-pc n l e , g
    by False True  b     w     a     e f ()
    by True  z     b     w     a     e f ()

  several-built : ∀ {vs c i} → T.Fits pSeveral vs → build DSeveral vs ≡ Just (c HT., i) → Good i
  several-built (T.free x _ (T.fix (T.free n ln (T.free l _ (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))) e =
    several-good (eqI (+ l) (+ 1)) n (eqI (+ w) (+ 1)) (eqI (+ u) (+ 1)) (eqI (+ p) (+ 1)) (chosen lowRegs (+ x)) ln
      (once-chosen lowRegs (+ x) (once-of lowRegs refl)) (cond-out (+ c) _ e)

  jump-built : ∀ {vs c i} → T.Fits pJump vs → build DJump vs ≡ Just (c HT., i) → Good i
  jump-built (T.free x _ (T.fix (T.free c _ T.end))) e = by (cond-out (+ c) _ e)
    where by : ∀ {i} → Just (Jump (jumpBy (+ x))) ≡ Just i → Good i
          by refl = tt

  link-built : ∀ {vs c i} → T.Fits pLink vs → build DLink vs ≡ Just (c HT., i) → Good i
  link-built (T.free x _ (T.fix (T.free c _ T.end))) e = by (cond-out (+ c) _ e)
    where by : ∀ {i} → Just (Link (jumpBy (+ x))) ≡ Just i → Good i
          by refl = tt

  back-built : ∀ {vs c i} → T.Fits pBack vs → build DBack vs ≡ Just (c HT., i) → Good i
  back-built (T.fix (T.fix (T.fix (T.fix (T.free c _ T.end))))) e = by (cond-out (+ c) _ e)
    where by : ∀ {i} → Just Back ≡ Just i → Good i
          by refl = tt

  leaving-good : ∀ n w u p rs {i} → n < 16 → Once rs → leaving (+ n) w u p rs ≡ Just i → Good i
  leaving-good n w u p rs l g = by (eqI (+ n) (+ 15)) w (among (+ n) rs) refl refl
    where
    k = addI (+ 4) (bytesOf rs)
    by : ∀ q w a → eqI (+ n) (+ 15) ≡ q → among (+ n) rs ≡ a → ∀ {i}
       → (if q || (w && a) then Nothing else Just (Leave (regOf (+ n)) (startOf u p k) (if w then Just (changeOf u k) else Nothing) rs)) ≡ Just i → Good i
    by False True  False e f refl = not-pc n l e , g , not-among n rs l f
    by False False a     e f refl = not-pc n l e , g , tt
    by False True  True  e f ()
    by True  w     a     e f ()

  leave-built : ∀ {vs c i} → T.Fits pLeave vs → build DLeave vs ≡ Just (c HT., i) → Good i
  leave-built (T.free x _ (T.fix (T.free n ln (T.fix (T.free w _ (T.fix (T.free u _ (T.free p _ (T.fix (T.free c _ T.end)))))))))) e =
    leaving-good n (eqI (+ w) (+ 1)) (eqI (+ u) (+ 1)) (eqI (+ p) (+ 1)) (chosen lowRegs (+ x)) ln (once-chosen lowRegs (+ x) (once-of lowRegs refl)) (cond-out (+ c) _ e)

-- ---------------------------------------------------------------------------
-- The table

-- | Its numbers fit, and no word is of two rows.
table-ok : T.tableOk table ≡ True
table-ok = refl

-- | So every row's every word is decoded as the row says.
decode-of-fields : ∀ {p f vs} → In (rowOf p f) table → T.Fits p vs → decode (fill p vs) ≡ build f vs
decode-of-fields i f = cong built (T.decode-row table table-ok i f refl)

-- | Every instruction decoded is one that Anamorph.Isa.Arm.Sound is of.
decode-good : ∀ x {c i} → decode (+ x) ≡ Just (c HT., i) → Good i
decode-good x = by (decodeBy table (+ x)) refl
  where
  row-built : ∀ {p k f vs c i} → In (MkRow p k f) table → T.Fits p vs → build f vs ≡ Just (c HT., i) → Good i
  row-built in-here = imm-built Low
  row-built (in-there in-here) = imm-built High
  row-built (in-there (in-there in-here)) = imm-built Flag
  row-built (in-there (in-there (in-there in-here))) = shift-built Low
  row-built (in-there (in-there (in-there (in-there in-here)))) = shift-built High
  row-built (in-there (in-there (in-there (in-there (in-there in-here))))) = shift-built Flag
  row-built (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))) = byReg-built Low
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))) = byReg-built High
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))) = byReg-built Flag
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))) = mul-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))) = wide-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))) = clz-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))) = loadI-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))) = loadR-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))) = halfI-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))) = halfR-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))))) = signI-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))))) = signR-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))))))) = field-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))))))) = insert-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))))))))) = ext-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))))))))) = several-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))))))))))) = jump-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))))))))))) = back-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here)))))))))))))))))))))))) = leave-built
  row-built (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there (in-there in-here))))))))))))))))))))))))) = link-built
  by : ∀ m {c i} → decodeBy table (+ x) ≡ m → built m ≡ Just (c HT., i) → Good i
  by Nothing            e ()
  by (Just (f HT., vs)) {i = i} e h = at (T.decode-from table x table-ok e)
    where at : T.From table x f vs → Good i
          at (T.from r fs _) = row-built r fs h
