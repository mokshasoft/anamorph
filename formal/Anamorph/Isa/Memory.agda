-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- The IR's loads and stores are the manuals' (Anamorph.Isa.Op.Memory): of
-- the cells' number in a memory that holds what the machine's does, for an
-- access that does not run over the end of the addresses (2^64; where a
-- machine's own space is smaller, the specs say what one over its end
-- does).
module Anamorph.Isa.Memory where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; foldr; applyUpTo; upTo)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _≡ᵇ_; _⊔_; _/_; z≤n; s≤s)
open import Data.Nat.DivMod using (m*n/n≡m)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; mach; putByte; storeAt)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Isa.Op.Memory
open import Anamorph.Word using (mod2; shiftRℕ)
open import Anamorph.Word.Halves using (shift-+; shift-0)
open import Anamorph.Word.Laws using (mod2-id)

-- | The IR's memory holds the machine's.
SameCells : Mem → (ℕ → ℤ) → Set
SameCells m μ = ∀ a → μ a ≡ + m a

private
  cells : ∀ n cp → (suc n * suc cp) / suc cp ≡ suc n
  cells n cp = m*n/n≡m (suc n) (suc cp)

  in64 : ∀ a k i → k ≡ i → a + k < 2 ^ 64 → mod2 64 (+ a ℤ.+ + i) ≡ a + k
  in64 a k .k refl lt = mod2-id 64 lt

-- ---------------------------------------------------------------------------
-- Loads

module _ {cp : ℕ} (F : Floats cp) (σ : St) (m : Mem) (h : SameCells m (bytes σ)) where
  open Meaning (mach F σ) using (load)

  private
    c = suc cp
    G : ℕ → ℕ → ℤ → ℤ
    G x i s = bytes σ (mod2 64 (+ x ℤ.+ + i)) ℤ.* + (2 ^ (c * i)) ℤ.+ s

  -- the cells from the k-th on
  load-from : ∀ x n k f → (∀ i → f i ≡ k + i) → x + (k + n) ≤ 2 ^ 64
            → foldr (G x) (+ 0) (applyUpTo f n) ≡ + (2 ^ (c * k) * readLE c n m (x + k))
  load-from x zero    k f e le = cong +_ (sym (NP.*-zeroʳ (2 ^ (c * k))))
  load-from x (suc n) k f e le =
    trans (cong₂ (λ b s → b ℤ.* + (2 ^ (c * f 0)) ℤ.+ s)
             (trans (cong (bytes σ) (in64 x k (f 0) (sym e0) (NP.<-≤-trans (NP.+-monoʳ-< x (NP.m<m+n k (s≤s z≤n))) le))) (h (x + k)))
             (load-from x n (suc k) (λ i → f (suc i)) (λ i → trans (e (suc i)) (NP.+-suc k i)) (subst (λ z → x + z ≤ 2 ^ 64) (NP.+-suc k n) le)))
      (trans (cong (λ j → + m (x + k) ℤ.* + (2 ^ (c * j)) ℤ.+ + (2 ^ (c * suc k) * r)) e0)
        (trans (cong (ℤ._+ + (2 ^ (c * suc k) * r)) (sym (ℤP.pos-* (m (x + k)) (2 ^ (c * k)))))
          (cong +_ num)))
    where
    e0 : f 0 ≡ k
    e0 = trans (e 0) (NP.+-identityʳ k)
    r  = readLE c n m (x + suc k)
    P  = 2 ^ (c * k)
    pow : 2 ^ (c * suc k) ≡ P * 2 ^ c
    pow = trans (cong (2 ^_) (trans (NP.*-suc c k) (NP.+-comm c (c * k)))) (NP.^-distribˡ-+-* 2 (c * k) c)
    num : m (x + k) * P + 2 ^ (c * suc k) * r ≡ P * (m (x + k) + 2 ^ c * readLE c n m (suc (x + k)))
    num = trans (cong₂ _+_ (NP.*-comm (m (x + k)) P) (trans (cong (_* r) pow) (trans (NP.*-assoc P (2 ^ c) r) (cong (λ a → P * (2 ^ c * readLE c n m a)) (NP.+-suc x k)))))
            (sym (NP.*-distribˡ-+ P (m (x + k)) _))

  -- | A load of n cells, at least one.
  load-ok : ∀ n x → x + suc n ≤ 2 ^ 64 → load (suc n * c) x ≡ + readLE c (suc n) m x
  load-ok n x le =
    trans (cong (λ k → foldr (G x) (+ 0) (upTo (1 ⊔ k))) (cells n cp))
      (trans (load-from x (suc n) 0 (λ i → i) (λ i → refl) le)
        (cong +_ (trans (cong₂ _*_ (cong (2 ^_) (NP.*-zeroʳ c)) (cong (readLE c (suc n) m) (NP.+-identityʳ x))) (NP.*-identityˡ _))))

-- ---------------------------------------------------------------------------
-- Stores

module _ (cp : ℕ) (m : Mem) (μ : ℕ → ℤ) (h : SameCells m μ) where
  private c = suc cp

  store-from : ∀ a v n k f → (∀ i → f i ≡ k + i) → a + (k + n) ≤ 2 ^ 64
             → SameCells (writeLE c n (a + k) (shiftRℕ v (c * k)) m) (foldr (putByte cp a v) μ (applyUpTo f n))
  store-from a v zero    k f e le x = h x
  store-from a v (suc n) k f e le x =
    trans (cong₂ (λ y j → if x ≡ᵇ y then + mod2 c (+ shiftRℕ v (c * j)) else foldr (putByte cp a v) μ (applyUpTo (λ i → f (suc i)) n) x)
             (in64 a k (f 0) (sym e0) (NP.<-≤-trans (NP.+-monoʳ-< a (NP.m<m+n k (s≤s z≤n))) le)) e0)
      (trans (cong (λ z → if x ≡ᵇ a + k then + mod2 c (+ shiftRℕ v (c * k)) else z) rest) (out (x ≡ᵇ a + k)))
    where
    e0 : f 0 ≡ k
    e0 = trans (e 0) (NP.+-identityʳ k)
    later : Mem
    later = writeLE c n (suc (a + k)) (shiftRℕ (shiftRℕ v (c * k)) c) m
    rest : foldr (putByte cp a v) μ (applyUpTo (λ i → f (suc i)) n) x ≡ + later x
    rest = trans (store-from a v n (suc k) (λ i → f (suc i)) (λ i → trans (e (suc i)) (NP.+-suc k i)) (subst (λ z → a + z ≤ 2 ^ 64) (NP.+-suc k n) le) x)
             (cong₂ (λ y w → + writeLE c n y w m x) (NP.+-suc a k)
               (trans (cong (shiftRℕ v) (trans (NP.*-suc c k) (NP.+-comm c (c * k)))) (shift-+ v (c * k) c)))
    out : ∀ b → (if b then + mod2 c (+ shiftRℕ v (c * k)) else + later x) ≡ + (if b then mod2 c (+ shiftRℕ v (c * k)) else later x)
    out true  = refl
    out false = refl

  -- | A store of n cells, at least one.
  store-ok : ∀ n a v → a + suc n ≤ 2 ^ 64 → SameCells (writeLE c (suc n) a v m) (storeAt cp (suc n * c) a v μ)
  store-ok n a v le x =
    trans (cong (λ k → foldr (putByte cp a v) μ (upTo (1 ⊔ k)) x) (cells n cp))
      (trans (store-from a v (suc n) 0 (λ i → i) (λ i → refl) le x)
        (cong₂ (λ y w → + writeLE c (suc n) y w m x) (NP.+-identityʳ a) (trans (cong (shiftRℕ v) (NP.*-zeroʳ c)) (shift-0 v))))
