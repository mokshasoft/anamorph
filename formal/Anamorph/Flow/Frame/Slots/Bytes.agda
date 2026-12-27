-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- A load as cells (plan 0.16, framePass's step 3a): where the memory holds
-- cells of c bits (each below 2^c: `MemOk`, what a machine's memory is; c
-- is 8, but 16 on the word-addressed C28x), a load of k cells is their
-- little-endian sum, and its bit cj + t is bit t of its cell j. The slots'
-- variables are related to the frame's cells by these. ("byte": a cell.)
-- (cp: the cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)

module Anamorph.Flow.Frame.Slots.Bytes (cp : ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Bool.Properties using (∧-identityʳ)
open import Data.List.Base using (List; []; _∷_; foldr; applyUpTo)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _<ᵇ_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Function.Base using (_∘_)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; _:=_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.DivMod using (m%n<n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)
open import Data.Nat.Base using (_≡ᵇ_; _/_; _%_)
open import Data.Nat.Properties using (1+n≢0)
open import Data.Bool.Base using (if_then_else_)
open import Anamorph.Word.Insert using (if-T; if-F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; shiftRℕ)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)
open import Anamorph.Word.Bits using (bitAt; div-bit; mod-bit)
open import Anamorph.Word.Halves using (low-mod; high-div)
open import Anamorph.Word.Insert using (ltb-t)

-- ---------------------------------------------------------------------------
-- Bytes

-- a cell's bits
c : ℕ
c = suc cp

-- A byte's value, as the machine reads it.
byteN : (ℕ → ℤ) → ℕ → ℕ
byteN μ a = mod2 c (μ a)

byte< : ∀ μ a → byteN μ a < 2 ^ c
byte< μ a = mod2-< c (μ a)

-- The memory holds bytes.
MemOk : (ℕ → ℤ) → Set
MemOk μ = ∀ a → μ a ≡ + byteN μ a

-- k bytes, little-endian, the lowest first.
sumB : (ℕ → ℕ) → ℕ → ℕ
sumB B zero    = 0
sumB B (suc k) = B 0 + 2 ^ c * sumB (B ∘ suc) k

-- ---------------------------------------------------------------------------
-- The value and bits of a sum of bytes

lt-comb : ∀ a b m n → a < m → b < n → a + m * b < m * n
lt-comb a b m n a< b< =
  NP.<-≤-trans (NP.+-monoˡ-< (m * b) a<)
               (subst (_≤ m * n) (NP.*-suc m b) (NP.*-monoʳ-≤ m b<))

pow8 : ∀ k → 2 ^ c * 2 ^ (c * k) ≡ 2 ^ (c * suc k)
pow8 k = trans (sym (NP.^-distribˡ-+-* 2 c (c * k))) (cong (2 ^_) (sym (NP.*-suc c k)))

sumB-lt : ∀ B k → (∀ i → B i < 2 ^ c) → sumB B k < 2 ^ (c * k)
sumB-lt B zero    _ = subst (λ z → 0 < 2 ^ z) (sym (NP.*-zeroʳ c)) (s≤s z≤n)
sumB-lt B (suc k) h =
  subst (sumB B (suc k) <_) (pow8 k) (lt-comb (B 0) (sumB (B ∘ suc) k) (2 ^ c) (2 ^ (c * k)) (h 0) (sumB-lt (B ∘ suc) k (h ∘ suc)))

-- below w bits, a number's bits are its residue's
bit-low : ∀ w x i → i < w → bitAt x i ≡ bitAt (mod2 w (+ x)) i
bit-low w x i i< = sym (trans (mod-bit w x i) (trans (cong (bitAt x i ∧_) (ltb-t i w i<)) (∧-identityʳ (bitAt x i))))

eight : ∀ j t → c * suc j + t ≡ c + (c * j + t)
eight j t = trans (cong (_+ t) (NP.*-suc c j)) (NP.+-assoc c (c * j) t)

sumB-bit : ∀ B k j t → (∀ i → B i < 2 ^ c) → j < k → t < c → bitAt (sumB B k) (c * j + t) ≡ bitAt (B j) t
sumB-bit B (suc k) zero t h _ t< =
  trans (cong (λ z → bitAt (sumB B (suc k)) (z + t)) (NP.*-zeroʳ c))
  (trans (bit-low c (sumB B (suc k)) t t<) (cong (λ z → bitAt z t) (low-mod c (B 0) (sumB (B ∘ suc) k) (h 0))))
sumB-bit B (suc k) (suc j) t h (s≤s j<) t< =
  trans (cong (bitAt (sumB B (suc k))) (eight j t))
        (trans (sym (div-bit c (sumB B (suc k)) (c * j + t)))
               (trans (cong (λ z → bitAt z (c * j + t)) (high-div c (B 0) (sumB (B ∘ suc) k) (h 0)))
                      (sumB-bit (B ∘ suc) k j t (h ∘ suc) j< t<)))

-- ---------------------------------------------------------------------------
-- A load (Anamorph.IR.Eval's) as a sum of bytes

-- The load's sum over the byte numbers is, as Eval has it.
ldF : (ℕ → ℤ) → ℕ → List ℕ → ℤ
ldF β x is = foldr (λ i s → β (mod2 64 (+ x ℤ.+ + i)) ℤ.* + (2 ^ (c * i)) ℤ.+ s) (+ 0) is

-- the byte numbered i from x
byteFrom : (ℕ → ℤ) → ℕ → (ℕ → ℕ) → ℕ → ℕ
byteFrom β x f i = byteN β (mod2 64 (+ x ℤ.+ + f i))

ld-step : ∀ (b p s : ℕ) → + b ℤ.* + p ℤ.+ + s ≡ + (b * p + s)
ld-step b p s = trans (cong (ℤ._+ + s) (sym (ℤP.pos-* b p))) refl

ring-ld : ∀ b e p s → b * p + (e * p) * s ≡ p * (b + e * s)
ring-ld = solve 4 (λ b e p s → b :* p :+ (e :* p) :* s := p :* (b :+ e :* s)) refl

arith-ld : ∀ m p b s → p ≡ 2 ^ (c * m) → b * p + 2 ^ (c * suc m) * s ≡ 2 ^ (c * m) * (b + 2 ^ c * s)
arith-ld m p b s e = trans (cong₂ (λ u v → b * u + v * s) e (sym (pow8 m))) (ring-ld b (2 ^ c) (2 ^ (c * m)) s)

-- (each byte read a byte: MemOk where it reads)
ld-sum : ∀ β x n (f : ℕ → ℕ) m → (∀ i → i < n → β (mod2 64 (+ x ℤ.+ + f i)) ≡ + byteN β (mod2 64 (+ x ℤ.+ + f i)))
       → (∀ i → f i ≡ m + i)
       → ldF β x (applyUpTo f n) ≡ + (2 ^ (c * m) * sumB (byteFrom β x f) n)
ld-sum β x zero f m mo hf = cong +_ (sym (NP.*-zeroʳ (2 ^ (c * m))))
ld-sum β x (suc n) f m mo hf =
  trans (cong₂ (λ u v → u ℤ.* + (2 ^ (c * f 0)) ℤ.+ v) (mo 0 (s≤s z≤n))
               (ld-sum β x n (f ∘ suc) (suc m) (λ i i< → mo (suc i) (s≤s i<)) (λ i → trans (hf (suc i)) (NP.+-suc m i))))
        (trans (ld-step (byteFrom β x f 0) (2 ^ (c * f 0)) (2 ^ (c * suc m) * sumB (byteFrom β x (f ∘ suc)) n))
               (cong +_ (arith-ld m (2 ^ (c * f 0)) (byteFrom β x f 0) (sumB (byteFrom β x (f ∘ suc)) n) (cong (λ z → 2 ^ (c * z)) (trans (hf 0) (NP.+-identityʳ m))))))

-- A load of k bytes at x, each a byte: their sum.
load-sum : ∀ β x k → (∀ i → i < k → β (mod2 64 (+ x ℤ.+ + i)) ≡ + byteN β (mod2 64 (+ x ℤ.+ + i)))
         → ldF β x (applyUpTo (λ i → i) k) ≡ + sumB (byteFrom β x (λ i → i)) k
load-sum β x k mo = trans (ld-sum β x k (λ i → i) 0 mo (λ i → refl)) (cong +_ (trans (cong (λ z → 2 ^ z * sumB (byteFrom β x (λ i → i)) k) (NP.*-zeroʳ c)) (NP.*-identityˡ (sumB (byteFrom β x (λ i → i)) k))))

-- ---------------------------------------------------------------------------
-- A store (Flow.Sem's) as bytes, where its addresses do not pass 2^64

-- the byte numbered i of v
byteOf : ℕ → ℕ → ℕ
byteOf v i = (((v / 2 ^ (c * i)) ⦃ NP.m^n≢0 2 (c * i) ⦄) % 2 ^ c) ⦃ NP.m^n≢0 2 c ⦄

putB : ℕ → ℕ → ℕ → (ℕ → ℤ) → (ℕ → ℤ)
putB a v i m x = if x ≡ᵇ mod2 64 (+ a ℤ.+ + i) then + byteOf v i else m x

stF : ℕ → ℕ → (ℕ → ℤ) → List ℕ → (ℕ → ℤ)
stF a v μ is = foldr (putB a v) μ is

low64 : ∀ a i → a + i < 2 ^ 64 → mod2 64 (+ a ℤ.+ + i) ≡ a + i
low64 a i lt = mod2-id 64 lt

eqb-refl : ∀ m → (m ≡ᵇ m) ≡ true
eqb-refl zero    = refl
eqb-refl (suc m) = eqb-refl m

eqb-t : ∀ m n → m ≡ n → (m ≡ᵇ n) ≡ true
eqb-t m n refl = eqb-refl m

eqb-f′ : ∀ m n (b : Bool) → (m ≡ᵇ n) ≡ b → (m ≡ n → ⊥) → b ≡ false
eqb-f′ m n true e ne = ⊥-elim (ne (NP.≡ᵇ⇒≡ m n (subst T (sym e) tt)))
eqb-f′ m n false _ _ = refl

eqb-f : ∀ m n → (m ≡ n → ⊥) → (m ≡ᵇ n) ≡ false
eqb-f m n ne = eqb-f′ m n (m ≡ᵇ n) refl ne

-- the first byte's address is in range
lim0 : ∀ a m k f0 → f0 ≡ m + 0 → a + (m + suc k) ≤ 2 ^ 64 → a + f0 < 2 ^ 64
lim0 a m k f0 e lim = NP.<-≤-trans (NP.+-monoʳ-< a (subst (_< m + suc k) (sym e) (NP.+-monoʳ-< m (s≤s z≤n)))) lim

ne-addr : ∀ a m j f0 → f0 ≡ m + 0 → a + f0 < 2 ^ 64 → a + (m + suc j) ≡ mod2 64 (+ a ℤ.+ + f0) → ⊥
ne-addr a m j f0 e lt h = 1+n≢0 (NP.+-cancelˡ-≡ m (suc j) 0 (NP.+-cancelˡ-≡ a (m + suc j) (m + 0) (trans h (trans (low64 a f0 lt) (cong (λ z → a + z) e)))))

-- Each byte the store writes holds its byte of the value.
st-at : ∀ a v μ k (f : ℕ → ℕ) m j → (∀ i → f i ≡ m + i) → j < k → a + (m + k) ≤ 2 ^ 64
      → stF a v μ (applyUpTo f k) (a + (m + j)) ≡ + byteOf v (m + j)
st-at a v μ (suc k) f m zero hf _ lim =
  trans (if-T (eqb-t (a + (m + 0)) (mod2 64 (+ a ℤ.+ + f 0))
                     (sym (trans (low64 a (f 0) (lim0 a m k (f 0) (hf 0) lim)) (cong (λ z → a + z) (hf 0))))))
        (cong (λ z → + byteOf v z) (hf 0))
st-at a v μ (suc k) f m (suc j) hf (s≤s j<) lim =
  trans (if-F (eqb-f (a + (m + suc j)) (mod2 64 (+ a ℤ.+ + f 0)) (ne-addr a m j (f 0) (hf 0) (lim0 a m k (f 0) (hf 0) lim))))
        (trans (cong (stF a v μ (applyUpTo (f ∘ suc) k)) (cong (λ z → a + z) (NP.+-suc m j)))
               (trans (st-at a v μ k (f ∘ suc) (suc m) j (λ i → trans (hf (suc i)) (NP.+-suc m i)) j<
                             (subst (_≤ 2 ^ 64) (cong (λ z → a + z) (NP.+-suc m k)) lim))
                      (cong (λ z → + byteOf v z) (sym (NP.+-suc m j)))))

-- A byte the store does not write is as it was.
off-ne : ∀ a m k f0 x → f0 ≡ m + 0 → a + (m + suc k) ≤ 2 ^ 64 → (x < a + m ⊎ a + (m + suc k) ≤ x) → x ≡ mod2 64 (+ a ℤ.+ + f0) → ⊥
off-ne a m k f0 x e lim (inj₁ lt) h =
  NP.<-irrefl (trans h (trans (low64 a f0 (lim0 a m k f0 e lim)) (cong (λ z → a + z) (trans e (NP.+-identityʳ m))))) lt
off-ne a m k f0 x e lim (inj₂ ge) h =
  NP.<-irrefl (sym (trans h (trans (low64 a f0 (lim0 a m k f0 e lim)) (cong (λ z → a + z) (trans e (NP.+-identityʳ m))))))
              (NP.<-≤-trans (NP.+-monoʳ-< a (NP.m<m+n m (s≤s z≤n))) ge)

side-up : ∀ a m k x → (x < a + m ⊎ a + (m + suc k) ≤ x) → (x < a + suc m ⊎ a + (suc m + k) ≤ x)
side-up a m k x (inj₁ lt) = inj₁ (NP.<-≤-trans lt (NP.+-monoʳ-≤ a (NP.n≤1+n m)))
side-up a m k x (inj₂ ge) = inj₂ (subst (_≤ x) (cong (λ z → a + z) (NP.+-suc m k)) ge)

st-off : ∀ a v μ k (f : ℕ → ℕ) m x → (∀ i → f i ≡ m + i) → a + (m + k) ≤ 2 ^ 64 → (x < a + m ⊎ a + (m + k) ≤ x)
       → stF a v μ (applyUpTo f k) x ≡ μ x
st-off a v μ zero f m x hf lim side = refl
st-off a v μ (suc k) f m x hf lim side =
  trans (if-F (eqb-f x (mod2 64 (+ a ℤ.+ + f 0)) (off-ne a m k (f 0) x (hf 0) lim side)))
        (st-off a v μ k (f ∘ suc) (suc m) x (λ i → trans (hf (suc i)) (NP.+-suc m i))
                (subst (_≤ 2 ^ 64) (cong (λ z → a + z) (NP.+-suc m k)) lim)
                (side-up a m k x side))

-- After a store the memory still holds bytes.
byteOf< : ∀ v i → byteOf v i < 2 ^ c
byteOf< v i = m%n<n ((v / 2 ^ (c * i)) ⦃ NP.m^n≢0 2 (c * i) ⦄) (2 ^ c) ⦃ NP.m^n≢0 2 c ⦄

putB-ok′ : ∀ a v i m x (b : Bool) → (x ≡ᵇ mod2 64 (+ a ℤ.+ + i)) ≡ b → m x ≡ + byteN m x → putB a v i m x ≡ + byteN (putB a v i m) x
putB-ok′ a v i m x true e _ =
  trans (if-T e) (cong +_ (sym (trans (cong (mod2 c) (if-T e)) (mod2-id c (byteOf< v i)))))
putB-ok′ a v i m x false e ok =
  trans (if-F e) (trans ok (cong +_ (cong (mod2 c) (sym (if-F e)))))

-- A byte, after a store: a byte (each byte stored is one).
st-ok : ∀ a v μ (is : List ℕ) x → μ x ≡ + byteN μ x → stF a v μ is x ≡ + byteN (stF a v μ is) x
st-ok a v μ []       x mo = mo
st-ok a v μ (i ∷ is) x mo = putB-ok′ a v i (stF a v μ is) x (x ≡ᵇ mod2 64 (+ a ℤ.+ + i)) refl (st-ok a v μ is x mo)
