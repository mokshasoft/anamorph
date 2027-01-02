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

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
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
open import Anamorph.Isa.Arm.Spec using (Good; Good2; Two; numR)
open import Anamorph.Isa.Table
import Anamorph.Isa.Table.Sound as T
open import Anamorph.Prim using (eqI)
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
  by : ∀ m {c i} → decodeBy table (+ x) ≡ m → built m ≡ Just (c HT., i) → Good i
  by Nothing            e ()
  by (Just (f HT., vs)) {i = i} e h = at (T.decode-from table x table-ok e)
    where at : T.From table x f vs → Good i
          at (T.from r fs _) = row-built r fs h
