-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.Word.Insert is not; formal/check.sh refuses what
-- --safe would.)
--
-- A bit field written into a word, as the lifters do it (ARM's BFI, the
-- PKH and the halves' instructions): the word with the field's bits cleared
-- by a mask, | the new bits shifted up.
module Anamorph.Isa.Op.Insert where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_; _∨_)
import Data.Bool.Properties as BP
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Isa.Op.Sum using (lt-t; lt-f)
import Anamorph.Word as Word
open Word using (mod2; andN; orN; shl; inv)
open import Anamorph.Word.Bits using (bitAt; bit-ext; mod-bit; mul-bit; andN-bit; orN-bit)
open import Anamorph.Word.BitLaws using (ones-bit; bit-mask)
open import Anamorph.Word.Insert using (insert; ins-lo; ins-mid; ins-hi; Region; r-lo; r-mid; r-hi; region)
open import Anamorph.Word.Shift using (shl-bit)
open import Anamorph.Word.Slice using (inv-bit)

-- | The field's bits: n ones, o up.
fieldMask : ℕ → ℕ → ℕ
fieldMask o n = (2 ^ n ∸ 1) * 2 ^ o

private
  mask-bit : ∀ o n i → bitAt (fieldMask o n) i ≡ (if i <ᵇ o then false else (i ∸ o <ᵇ n))
  mask-bit o n i = trans (mul-bit o (2 ^ n ∸ 1) i) (cong (λ b → if i <ᵇ o then false else b) (ones-bit n (i ∸ o)))

  ones<  : ∀ n → 2 ^ n ∸ 1 < 2 ^ n
  ones< n = NP.≤-reflexive (trans (NP.+-comm 1 (2 ^ n ∸ 1)) (NP.m∸n+n≡m (NP.m^n>0 2 n)))

  mask-< : ∀ w o n → o + n ≤ w → fieldMask o n < 2 ^ w
  mask-< w o n le = NP.<-≤-trans (NP.*-monoˡ-< (2 ^ o) ⦃ NP.m^n≢0 2 o ⦄ (ones< n))
    (NP.≤-trans (NP.≤-reflexive (trans (sym (NP.^-distribˡ-+-* 2 n o)) (cong (2 ^_) (NP.+-comm n o)))) (NP.^-monoʳ-≤ 2 le))

-- | The word with the field cleared, | the new bits in their place.
insert-or : ∀ w o n v x → o + n ≤ w → x < 2 ^ w
          → Word.or w (Word.and w x (inv w (fieldMask o n))) (shl w (mod2 n (+ v)) o) ≡ insert o n v x
insert-or w o n v x le lx = bit-ext _ _ λ i → trans (spell i) (at i (region o n i))
  where
  m = fieldMask o n
  P Q : ℕ → Bool
  P i = bitAt x i ∧ (not (if i <ᵇ o then false else (i ∸ o <ᵇ n)) ∧ (i <ᵇ w))
  Q i = (if i <ᵇ o then false else (bitAt v (i ∸ o) ∧ (i ∸ o <ᵇ n))) ∧ (i <ᵇ w)
  spell : ∀ i → bitAt (Word.or w (Word.and w x (inv w m)) (shl w (mod2 n (+ v)) o)) i ≡ (((P i ∧ (i <ᵇ w)) ∨ Q i) ∧ (i <ᵇ w))
  spell i = trans (mod-bit w (orN (Word.and w x (inv w m)) (shl w (mod2 n (+ v)) o)) i) (cong (_∧ (i <ᵇ w))
    (trans (orN-bit (Word.and w x (inv w m)) (shl w (mod2 n (+ v)) o) i) (cong₂ _∨_
      (trans (mod-bit w (andN x (inv w m)) i) (cong (_∧ (i <ᵇ w)) (trans (andN-bit x (inv w m) i)
        (cong (bitAt x i ∧_) (trans (inv-bit w m i (mask-< w o n le)) (cong (λ b → not b ∧ (i <ᵇ w)) (mask-bit o n i)))))))
      (trans (shl-bit w (mod2 n (+ v)) o i) (cong (λ b → (if i <ᵇ o then false else b) ∧ (i <ᵇ w)) (mod-bit n v (i ∸ o)))))))
  -- (kept: x's bit, and no bit from w up)
  kept : ∀ b c → (b ∧ c) ≡ b → ((((b ∧ (true ∧ c)) ∧ c) ∨ (false ∧ c)) ∧ c) ≡ b
  kept b     true  _ = trans (BP.∧-identityʳ _) (trans (BP.∨-identityʳ _) (trans (BP.∧-identityʳ _) (BP.∧-identityʳ b)))
  kept true  false ()
  kept false false _ = refl
  new : ∀ b d c → c ≡ true → ((((b ∧ (false ∧ c)) ∧ c) ∨ ((d ∧ true) ∧ c)) ∧ c) ≡ d
  new true  true  true _ = refl
  new true  false true _ = refl
  new false true  true _ = refl
  new false false true _ = refl
  ff : ∀ b → (b ∧ false) ≡ false
  ff = BP.∧-zeroʳ
  past : ∀ o n j → (((o + n) + j) ∸ o <ᵇ n) ≡ false
  past o n j = trans (cong (_<ᵇ n) (trans (cong (_∸ o) (NP.+-assoc o n j)) (NP.m+n∸m≡n o (n + j)))) (lt-f (NP.m≤m+n n j))
  at : ∀ i → Region o n i → (((P i ∧ (i <ᵇ w)) ∨ Q i) ∧ (i <ᵇ w)) ≡ bitAt (insert o n v x) i
  at i (r-lo e) =
    trans (cong (λ c → (((bitAt x i ∧ (not (if c then false else (i ∸ o <ᵇ n)) ∧ (i <ᵇ w))) ∧ (i <ᵇ w)) ∨ ((if c then false else (bitAt v (i ∸ o) ∧ (i ∸ o <ᵇ n))) ∧ (i <ᵇ w))) ∧ (i <ᵇ w)) e)
      (trans (kept (bitAt x i) (i <ᵇ w) (bit-mask w x i lx)) (sym (ins-lo o n v x i e)))
  at .(o + j) (r-mid j refl e) =
    trans (cong₂ (λ c d → (((bitAt x (o + j) ∧ (not (if c then false else d) ∧ (o + j <ᵇ w))) ∧ (o + j <ᵇ w)) ∨ ((if c then false else (bitAt v (o + j ∸ o) ∧ d)) ∧ (o + j <ᵇ w))) ∧ (o + j <ᵇ w))
             (lt-f (NP.m≤m+n o j)) (trans (cong (_<ᵇ n) (NP.m+n∸m≡n o j)) e))
      (trans (new (bitAt x (o + j)) (bitAt v (o + j ∸ o)) (o + j <ᵇ w) (lt-t (NP.<-≤-trans (NP.+-monoʳ-< o (NP.<ᵇ⇒< j n (subst (λ b → Data.Bool.Base.T b) (sym e) _))) le)))
        (trans (cong (bitAt v) (NP.m+n∸m≡n o j)) (sym (ins-mid o n v x j e))))
  at .((o + n) + j) (r-hi j refl) =
    trans (cong₂ (λ c d → (((bitAt x i ∧ (not (if c then false else d) ∧ (i <ᵇ w))) ∧ (i <ᵇ w)) ∨ ((if c then false else (bitAt v (i ∸ o) ∧ d)) ∧ (i <ᵇ w))) ∧ (i <ᵇ w))
             (lt-f (NP.≤-trans (NP.m≤m+n o n) (NP.m≤m+n (o + n) j))) (past o n j))
      (trans (cong (λ b → (((bitAt x i ∧ (true ∧ (i <ᵇ w))) ∧ (i <ᵇ w)) ∨ (b ∧ (i <ᵇ w))) ∧ (i <ᵇ w)) (ff (bitAt v (i ∸ o))))
        (trans (kept (bitAt x i) (i <ᵇ w) (bit-mask w x i lx)) (sym (ins-hi o n v x j))))
    where i = (o + n) + j
