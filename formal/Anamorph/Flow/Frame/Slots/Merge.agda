-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep's lemmas, which agda2hs compiles.)
--
-- A store into a slot's variable (plan 0.16, framePass's step 3a): the
-- variable's bits but k from sh (Sep's mask), or'ed with the value moved
-- to sh, is the variable with those bits replaced (`insert`).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC

module Anamorph.Flow.Frame.Slots.Merge (cp : ℕ) where

open import Data.Bool.Base as B using (Bool; true; false; _∧_; _∨_; not)
open import Data.Bool.Properties using (∧-identityʳ; ∧-zeroʳ; ∨-identityʳ; ∨-zeroʳ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _<ᵇ_; _∸_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr using (Reg; regW)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2; andN; orN)
open import Anamorph.Word using () renaming (shl to shlN; or to orW; and to andW)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Bits using (bitAt; andN-bit; orN-bit; mod-bit; bit-ext; bit-below)
open import Anamorph.Word.BitLaws using (ones-bit; bitAt-below)
open import Anamorph.Word.Shift using (shl-bit)
open import Anamorph.Word.Insert using (insert; ins-lo; ins-mid; ins-hi; ltb-t; ltb-f; if-T; if-F)
open import Anamorph.Flow.Sep.Join using (keepN; keep-bit; anyR; range-in; range-out; rangeN)
open import Anamorph.Flow.Frame.Slots.Region cp using (above; ins-hi′)

-- The mask: n bits, but k from sh.
maskN : ℕ → ℕ → (p : Reg) → ℕ
maskN n sh p = keepN (2 ^ n ∸ 1) ((+ sh HT., p) ∷ [])

mask-bit : ∀ n sh p i → bitAt (maskN n sh p) i ≡ ((i <ᵇ n) ∧ not (bitAt (rangeN sh (bits (regW p))) i ∨ false))
mask-bit n sh p i = trans (keep-bit (2 ^ n ∸ 1) ((+ sh HT., p) ∷ []) i) (cong (_∧ not (bitAt (rangeN sh (bits (regW p))) i ∨ false)) (ones-bit n i))

mask-lt : ∀ n sh p → maskN n sh p < 2 ^ n
mask-lt n sh p = bit-below n (maskN n sh p) (λ j → trans (mask-bit n sh p (n + j)) (cong (_∧ not (bitAt (rangeN sh (bits (regW p))) (n + j) ∨ false)) (ltb-f (n + j) n (NP.m≤m+n n j))))

-- The merge's bit, as the bits it is made of.
lhs-bit : ∀ n sh p V v i → bitAt (orW n (andW n V (maskN n sh p)) (shlN n v sh)) i
        ≡ ((((bitAt V i ∧ bitAt (maskN n sh p) i) ∧ (i <ᵇ n)) ∨ ((B.if i <ᵇ sh then false else bitAt v (i ∸ sh)) ∧ (i <ᵇ n))) ∧ (i <ᵇ n))
lhs-bit n sh p V v i =
  trans (mod-bit n (orN (andW n V (maskN n sh p)) (shlN n v sh)) i)
        (cong (_∧ (i <ᵇ n))
              (trans (orN-bit (andW n V (maskN n sh p)) (shlN n v sh) i)
                     (cong₂ _∨_ (trans (mod-bit n (andN V (maskN n sh p)) i) (cong (_∧ (i <ᵇ n)) (andN-bit V (maskN n sh p) i)))
                                (shl-bit n v sh i))))

caseA : ∀ (vb mb lt shb vv : Bool) → mb ≡ true → lt ≡ true → shb ≡ true
      → ((((vb ∧ mb) ∧ lt) ∨ ((B.if shb then false else vv) ∧ lt)) ∧ lt) ≡ vb
caseA true  .true .true .true vv refl refl refl = refl
caseA false .true .true .true vv refl refl refl = refl

caseB : ∀ (vb mb lt shb vv : Bool) → mb ≡ false → lt ≡ true → shb ≡ false
      → ((((vb ∧ mb) ∧ lt) ∨ ((B.if shb then false else vv) ∧ lt)) ∧ lt) ≡ vv
caseB true  .false .true .false true  refl refl refl = refl
caseB true  .false .true .false false refl refl refl = refl
caseB false .false .true .false true  refl refl refl = refl
caseB false .false .true .false false refl refl refl = refl

caseC : ∀ (vb mb lt shb vv : Bool) → mb ≡ true → lt ≡ true → shb ≡ false → vv ≡ false
      → ((((vb ∧ mb) ∧ lt) ∨ ((B.if shb then false else vv) ∧ lt)) ∧ lt) ≡ vb
caseC true  .true .true .false .false refl refl refl refl = refl
caseC false .true .true .false .false refl refl refl refl = refl

caseD : ∀ (vb mb lt shb vv : Bool) → lt ≡ false
      → ((((vb ∧ mb) ∧ lt) ∨ ((B.if shb then false else vv) ∧ lt)) ∧ lt) ≡ false
caseD vb mb .false shb vv refl = ∧-zeroʳ _

notT : ∀ b → b ≡ false → (true ∧ not (b ∨ false)) ≡ true
notT .false refl = refl

notF : ∀ b → b ≡ true → (true ∧ not (b ∨ false)) ≡ false
notF .true refl = refl

-- The merge, bit by bit.
merge-at : ∀ n sh (p : Reg) V v i → V < 2 ^ n → v < 2 ^ bits (regW p) → sh + bits (regW p) ≤ n
         → Dec (i < sh) → Dec (i < sh + bits (regW p)) → Dec (i < n)
         → bitAt (orW n (andW n V (maskN n sh p)) (shlN n v sh)) i ≡ bitAt (insert sh (bits (regW p)) v V) i
merge-at n sh p V v i V< v< le d1 d2 (no ¬i<n) =
  trans (trans (lhs-bit n sh p V v i) (caseD (bitAt V i) (bitAt (maskN n sh p) i) (i <ᵇ n) (i <ᵇ sh) (bitAt v (i ∸ sh)) (ltb-f i n (NP.≮⇒≥ ¬i<n))))
        (sym (trans (ins-hi′ sh (bits (regW p)) v V i (NP.≤-trans le (NP.≮⇒≥ ¬i<n))) (above n V i V< (NP.≮⇒≥ ¬i<n))))
merge-at n sh p V v i V< v< le (yes i<sh) d2 (yes i<n) =
  trans (trans (lhs-bit n sh p V v i)
               (caseA (bitAt V i) (bitAt (maskN n sh p) i) (i <ᵇ n) (i <ᵇ sh) (bitAt v (i ∸ sh)) (trans (mask-bit n sh p i) (trans (cong (_∧ not (bitAt (rangeN sh (bits (regW p))) i ∨ false)) (ltb-t i n i<n)) (notT _ (range-out sh (bits (regW p)) i (inj₁ i<sh)))))
                      (ltb-t i n i<n) (ltb-t i sh i<sh)))
        (sym (ins-lo sh (bits (regW p)) v V i (ltb-t i sh i<sh)))
merge-at n sh p V v i V< v< le (no ¬i<sh) (yes i<shk) (yes i<n) =
  trans (trans (lhs-bit n sh p V v i)
               (caseB (bitAt V i) (bitAt (maskN n sh p) i) (i <ᵇ n) (i <ᵇ sh) (bitAt v (i ∸ sh)) (trans (mask-bit n sh p i) (trans (cong (_∧ not (bitAt (rangeN sh (bits (regW p))) i ∨ false)) (ltb-t i n i<n)) (notF _ (range-in sh (bits (regW p)) i (NP.≮⇒≥ ¬i<sh) i<shk))))
                      (ltb-t i n i<n) (ltb-f i sh (NP.≮⇒≥ ¬i<sh))))
        (sym (subst (λ z → bitAt (insert sh (bits (regW p)) v V) z ≡ bitAt v (i ∸ sh)) (NP.m+[n∸m]≡n (NP.≮⇒≥ ¬i<sh))
                    (ins-mid sh (bits (regW p)) v V (i ∸ sh)
                             (ltb-t (i ∸ sh) (bits (regW p)) (subst (i ∸ sh <_) (NP.m+n∸m≡n sh (bits (regW p))) (NP.∸-monoˡ-< i<shk (NP.≮⇒≥ ¬i<sh)))))))
merge-at n sh p V v i V< v< le (no ¬i<sh) (no ¬i<shk) (yes i<n) =
  trans (trans (lhs-bit n sh p V v i)
               (caseC (bitAt V i) (bitAt (maskN n sh p) i) (i <ᵇ n) (i <ᵇ sh) (bitAt v (i ∸ sh)) (trans (mask-bit n sh p i) (trans (cong (_∧ not (bitAt (rangeN sh (bits (regW p))) i ∨ false)) (ltb-t i n i<n)) (notT _ (range-out sh (bits (regW p)) i (inj₂ (NP.≮⇒≥ ¬i<shk))))))
                      (ltb-t i n i<n) (ltb-f i sh (NP.≮⇒≥ ¬i<sh))
                      (above (bits (regW p)) v (i ∸ sh) v< (subst (_≤ i ∸ sh) (NP.m+n∸m≡n sh (bits (regW p))) (NP.∸-monoˡ-≤ sh (NP.≮⇒≥ ¬i<shk))))))
        (sym (ins-hi′ sh (bits (regW p)) v V i (NP.≮⇒≥ ¬i<shk)))

merge-val : ∀ n sh (p : Reg) V v → V < 2 ^ n → v < 2 ^ bits (regW p) → sh + bits (regW p) ≤ n
          → orW n (andW n V (maskN n sh p)) (shlN n v sh) ≡ insert sh (bits (regW p)) v V
merge-val n sh p V v V< v< le =
  bit-ext _ _ (λ i → merge-at n sh p V v i V< v< le (i NP.<? sh) (i NP.<? sh + bits (regW p)) (i NP.<? n))
