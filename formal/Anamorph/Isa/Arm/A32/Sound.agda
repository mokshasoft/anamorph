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
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prelude using (_&&_; _||_; not)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
import Haskell.Prim.Tuple as HT

open import Anamorph.Isa.Arm.A32
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Spec using (Good; Good2)
open import Anamorph.Isa.Table
import Anamorph.Isa.Table.Sound as T
open import Anamorph.Prim using (eqI)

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
  data-good (Tests o) s n d b l g = by (eqI s (+ 1) && eqI (+ d) (+ 0))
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

-- ---------------------------------------------------------------------------
-- The patterns

private
  g0 : ∀ {n ps} → T.Good ps → T.Good (Fix (+ suc n) (+ 0) ∷ ps)
  g0 {n} g = T.fix (suc n) 0 (NP.m^n>0 2 (suc n)) g

good-pImm : T.Good pImm
good-pImm = T.free 8 (T.free 4 (T.free 4 (T.free 4 (T.free 1 (T.free 4 (T.fix 3 1 (s≤s (s≤s z≤n)) (T.free 4 T.end)))))))

good-pShift : T.Good pShift
good-pShift = T.free 4 (g0 (T.free 2 (T.free 5 (T.free 4 (T.free 4 (T.free 1 (T.free 4 (g0 (T.free 4 T.end)))))))))

good-pByReg : T.Good pByReg
good-pByReg = T.free 4 (T.fix 1 1 (s≤s (s≤s z≤n)) (T.free 2 (g0 (T.free 4 (T.free 4 (T.free 4 (T.free 1 (T.free 4 (g0 (T.free 4 T.end))))))))))

-- ---------------------------------------------------------------------------
-- What is decoded

private
  imm-built : ∀ {vs c i} → T.Fits pImm vs → build DImm vs ≡ Just (c HT., i) → Good i
  imm-built (T.free i _ (T.free r _ (T.free d l (T.free n _ (T.free s _ (T.free o _ (T.fix (T.free c _ T.end)))))))) e =
    data-good (opOf (+ o)) (+ s) (+ n) d _ l (imm-good (+ r) (+ i)) (cond-out (+ c) _ e)

  shift-built : ∀ {vs c i} → T.Fits pShift vs → build DShift vs ≡ Just (c HT., i) → Good i
  shift-built (T.free m _ (T.fix (T.free k _ (T.free h lh (T.free d l (T.free n _ (T.free s _ (T.free o _ (T.fix (T.free c _ T.end)))))))))) e =
    data-good (opOf (+ o)) (+ s) (+ n) d _ l (shift-good (regOf (+ m)) (shiftOf (+ k)) h lh) (cond-out (+ c) _ e)

  byReg-built : ∀ {vs c i} → T.Fits pByReg vs → build DByReg vs ≡ Just (c HT., i) → Good i
  byReg-built (T.free m _ (T.fix (T.free k _ (T.fix (T.free r _ (T.free d l (T.free n _ (T.free s _ (T.free o _ (T.fix (T.free c _ T.end))))))))))) e =
    data-good (opOf (+ o)) (+ s) (+ n) d _ l tt (noPc-out (+ m) (+ r) (+ d) (+ n) _ (cond-out (+ c) _ e))

-- | Every instruction decoded is one that Anamorph.Isa.Arm.Sound is of.
decode-good : ∀ x {c i} → decode (+ x) ≡ Just (c HT., i) → Good i
decode-good x = by (decodeBy table (+ x)) refl
  where
  by : ∀ m {c i} → decodeBy table (+ x) ≡ m → built m ≡ Just (c HT., i) → Good i
  by Nothing           e ()
  by (Just (f HT., vs)) e h = at (T.decode-of table x e) h
    where
    at : ∀ {c i} → T.Of table x f vs → build f vs ≡ Just (c HT., i) → Good i
    at (T.of _ _ T.here r _)                          = imm-built (T.fits (T.match-came good-pImm x r))
    at (T.of _ _ (T.later _ T.here) r _)              = shift-built (T.fits (T.match-came good-pShift x r))
    at (T.of _ _ (T.later _ (T.later _ T.here)) r _)  = byReg-built (T.fits (T.match-came good-pByReg x r))
    at (T.of _ _ (T.later _ (T.later _ (T.later _ ()))) r _)

-- | A word of a class's fields is decoded by that class's row.
data Class : Form → Pattern → Set where
  cImm   : Class DImm pImm
  cShift : Class DShift pShift
  cByReg : Class DByReg pByReg

private
  rImm rShift rByReg : Row Form
  rImm   = MkRow pImm anyFields DImm
  rShift = MkRow pShift anyFields DShift
  rByReg = MkRow pByReg anyFields DByReg

  at-shift : ∀ {vs} → T.Fits pShift vs → T.At rShift (fill pShift vs) table
  at-shift {vs} f = T.later {s = rImm} {rs = rShift ∷ rByReg ∷ []}
    (T.clash-row {p = pShift} {pImm} {anyFields} {DImm} {vs} good-pShift good-pImm refl f) (T.here {rs = rByReg ∷ []})

  at-byReg : ∀ {vs} → T.Fits pByReg vs → T.At rByReg (fill pByReg vs) table
  at-byReg {vs} f = T.later {s = rImm} {rs = rShift ∷ rByReg ∷ []}
    (T.clash-row {p = pByReg} {pImm} {anyFields} {DImm} {vs} good-pByReg good-pImm refl f)
    (T.later {s = rShift} {rs = rByReg ∷ []} (T.clash-row {p = pByReg} {pShift} {anyFields} {DShift} {vs} good-pByReg good-pShift refl f) (T.here {rs = []}))

decode-of-fields : ∀ {f p vs} → Class f p → T.Fits p vs → decode (fill p vs) ≡ build f vs
decode-of-fields {vs = vs} cImm f = cong built (T.decode-fill {p = pImm} {anyFields} {DImm} {vs} {table} good-pImm f refl (T.here {rs = rShift ∷ rByReg ∷ []}))
decode-of-fields {vs = vs} cShift f = cong built (T.decode-fill {p = pShift} {anyFields} {DShift} {vs} {table} good-pShift f refl (at-shift f))
decode-of-fields {vs = vs} cByReg f = cong built (T.decode-fill {p = pByReg} {anyFields} {DByReg} {vs} {table} good-pByReg f refl (at-byReg f))
