-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): a load stored back where it was
-- read writes the bytes it read. The output's call from a function of (1)
-- gives its callee each slot argument as the input's load of the slot, and
-- the callee's entry stores it at the same address (EntryMem's entry-mem).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Mem (cp : ℕ) (dn : Bool) where

open import Data.List.Base using (upTo)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.IR.Expr using (W)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Bits using (bitAt; bit-ext)
open import Anamorph.Flow.Sem using (storeAt)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB; bits-nB)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; byte<; sumB-lt; ldF; load-sum; low64; byteOf; byteOf<)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; regB<; byteOf-bit; reg-bit; above; byte-mid; stIn; sumB-cong)
open import Anamorph.Flow.Frame.Slots.Store cp dn using (sa-in; store-hb)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (accIdx; idx-nB)

-- ---------------------------------------------------------------------------
-- A region's number, byte by byte

br-at : ∀ β x n m → m < n → ∀ t → Dec (t < ℕ.suc cp) → bitAt (byteOf (regionV β x n) m) t ≡ bitAt (byteN β (x + m)) t
br-at β x n m m< t (yes t<) = trans (byteOf-bit (regionV β x n) m t t<) (reg-bit β x n m t m< t<)
br-at β x n m m< t (no t≮) =
  trans (above (ℕ.suc cp) (byteOf (regionV β x n) m) t (byteOf< (regionV β x n) m) (NP.≮⇒≥ t≮))
        (sym (above (ℕ.suc cp) (byteN β (x + m)) t (byte< β (x + m)) (NP.≮⇒≥ t≮)))

byte-region : ∀ β x n m → m < n → byteOf (regionV β x n) m ≡ byteN β (x + m)
byte-region β x n m m< = bit-ext _ _ (λ t → br-at β x n m m< t (t NP.<? ℕ.suc cp))

-- ---------------------------------------------------------------------------
-- A load of bytes not past 2^64: the region's number

ld-region : ∀ w x β → 0 < nB w → x + nB w ≤ 2 ^ 64 → (∀ a → β a ≡ + byteN β a)
          → mod2 (bits w) (ldF β x (accIdx w)) ≡ regionV β x (nB w)
ld-region w x β pos lim hb =
  trans (cong (λ z → mod2 (bits w) (ldF β x (upTo z))) (idx-nB w pos))
    (trans (cong (mod2 (bits w)) (load-sum β x (nB w) (λ i _ → hb (mod2 64 (+ x ℤ.+ + i)))))
      (trans (cong (λ z → mod2 (bits w) (+ z)) (sumB-cong _ _ (nB w) (λ i i< → cong (byteN β) (low64 x i (NP.<-≤-trans (NP.+-monoʳ-< x i<) lim)))))
        (mod2-id (bits w) (subst (λ z → regionV β x (nB w) < 2 ^ z) (sym (bits-nB w pos)) (sumB-lt (λ i → byteN β (x + i)) (nB w) (regB< β x))))))

-- ---------------------------------------------------------------------------
-- The load stored back

st-mid : ∀ w x (μ : ℕ → ℤ) v m → x + nB w ≤ 2 ^ 64 → m < nB w → byteN (stIn μ x (nB w) v) (x + m) ≡ byteOf v m
st-mid w x μ v m lim m< =
  subst (λ z → byteN (stIn μ z (nB w) v) (x + m) ≡ byteOf v m) (NP.+-identityʳ x) (byte-mid μ x (nB w) 0 (nB w) v m lim NP.≤-refl m<)

store-load : ∀ w x (β μ : ℕ → ℤ) m → 0 < nB w → x + nB w ≤ 2 ^ 64 → (∀ a → β a ≡ + byteN β a) → (∀ a → μ a ≡ + byteN μ a) → m < nB w
           → storeAt cp (bits w) x (mod2 (bits w) (ldF β x (accIdx w))) μ (x + m) ≡ β (x + m)
store-load w x β μ m pos lim hb hμ m< =
  trans (store-hb (bits w) x (mod2 (bits w) (ldF β x (accIdx w))) μ hμ (x + m))
    (trans (cong (λ f → + byteN f (x + m)) (sa-in w x (mod2 (bits w) (ldF β x (accIdx w))) μ pos))
      (trans (cong +_ (st-mid w x μ (mod2 (bits w) (ldF β x (accIdx w))) m lim m<))
        (trans (cong (λ v → + byteOf v m) (ld-region w x β pos lim hb))
          (trans (cong +_ (byte-region β x (nB w) m m<)) (sym (hb (x + m)))))))
