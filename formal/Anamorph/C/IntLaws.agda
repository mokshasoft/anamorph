-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.Syntax is compiled by agda2hs.)
--
-- Laws of C's integers (Anamorph.C.Int), for the printer's proof (plan
-- 0.16, section 4, C6b): a number a type holds is kept by its conversion
-- there (so by a cast), and an operation whose result the type holds is
-- defined. (Of types of one bit or more: every C type.)
module Anamorph.C.IntLaws where

open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤ᵇ⇒≤; <ᵇ⇒<; ≤-trans; m≤m+n)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Word using (mod2; signed; modulus)
open import Anamorph.Word.Laws using (mod2-id; signed-small; signed-neg)
open import Anamorph.C.Syntax using (CTy; Ty; sgn; bits)
open import Anamorph.C.Int

-- (the halves of a conjunction)
∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
∧-l {true} _ = refl

∧-r : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
∧-r {true} h = h

ft : ∀ {A : Set} → false ≡ true → A
ft ()

-- (a test that holds, as a proof)
lt-T : ∀ m n → (m ℕ.<ᵇ n) ≡ true → m < n
lt-T m n h = <ᵇ⇒< m n (subst T (sym h) tt)

le-T : ∀ m n → (m ℕ.≤ᵇ n) ≡ true → m ≤ n
le-T m n h = ≤ᵇ⇒≤ m n (subst T (sym h) tt)

-- (below half: below the whole)
half-< : ∀ v n → n < 2 ^ v → n < 2 ^ suc v
half-< v n h = ≤-trans h (m≤m+n (2 ^ v) (2 ^ v ℕ.+ 0))

-- (a negative number at least -k)
neg-ge : ∀ k j → (ℤ.- (+ k) ℤ.≤ᵇ -[1+ j ]) ≡ true → suc j ≤ k
neg-ge zero    j ()
neg-ge (suc m) j h = s≤s (le-T j m h)

-- A number the type holds, converted there, is that number.
num-conv : ∀ s v z → fits (Ty s (+ suc v)) z ≡ true → num (Ty s (+ suc v)) (conv (Ty s (+ suc v)) z) ≡ z
num-conv false v (+ n)     h = cong +_ (mod2-id (suc v) (lt-T n (2 ^ suc v) (∧-r h)))
num-conv false v -[1+ j ]  h = ft h
num-conv true  v (+ n)     h =
  trans (cong (signed (suc v)) (mod2-id (suc v) (half-< v n (lt-T n (2 ^ v) (∧-r h)))))
        (signed-small (suc v) n (lt-T n (2 ^ v) (∧-r h)))
num-conv true  v -[1+ j ]  h = signed-neg v j (neg-ge (2 ^ v) j (∧-l h))

-- So a cast to a type that holds the number keeps it.
cast-keep : ∀ s v from x → fits (Ty s (+ suc v)) (num from x) ≡ true → num (Ty s (+ suc v)) (cast (Ty s (+ suc v)) from x) ≡ num from x
cast-keep s v from x h = num-conv s v (num from x) h

-- (an operation's result the type holds: defined, that number)
result-fits : ∀ s v z → fits (Ty s (+ suc v)) z ≡ true → result (Ty s (+ suc v)) z ≡ just (conv (Ty s (+ suc v)) z)
result-fits false v z h = refl
result-fits true  v z h = cong (λ b → if b then just (conv (Ty true (+ suc v)) z) else nothing) h
