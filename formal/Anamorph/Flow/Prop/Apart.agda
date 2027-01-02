-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The three kinds of name propagation makes are apart, of every register:
-- a flag's variable ends in `_`, where a value is saved in `_was`, where a
-- flag is copied after a call in `_ret`.
module Anamorph.Flow.Prop.Apart where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
import Haskell.Prim as HPr

open import Anamorph.Flow.Prop

lastC : Char → String → Char
lastC d []       = d
lastC d (c ∷ cs) = lastC c cs

last-++ : ∀ d xs c cs → lastC d (xs ++ (c ∷ cs)) ≡ lastC c cs
last-++ d []       c cs = refl
last-++ d (x ∷ xs) c cs = last-++ x xs c cs

flag-last : ∀ n → lastC ' ' (flagVar n) ≡ '_'
flag-last n = last-++ ' ' (map (λ c → if c == '.' then '_' else c) n) '_' []

was-last : ∀ n → lastC ' ' (flagVar n ++ "_was") ≡ 's'
was-last n = last-++ ' ' (flagVar n) '_' ('w' ∷ 'a' ∷ 's' ∷ [])

ret-last : ∀ n → lastC ' ' (retName n) ≡ 't'
ret-last n = last-++ ' ' (flagVar n) '_' ('r' ∷ 'e' ∷ 't' ∷ [])

_≢ᶜ_ : Char → Char → Set
a ≢ᶜ b = a ≡ b → HPr.⊥

apart : ∀ {a b : Char} {x y : String} → lastC ' ' x ≡ a → lastC ' ' y ≡ b → a ≢ᶜ b → x ≡ y → HPr.⊥
apart p q n e = n (trans (sym p) (trans (cong (lastC ' ') e) q))

flag-was : ∀ a b → flagVar a ≡ flagVar b ++ "_was" → HPr.⊥
flag-was a b = apart (flag-last a) (was-last b) (λ ())

flag-ret : ∀ a b → flagVar a ≡ retName b → HPr.⊥
flag-ret a b = apart (flag-last a) (ret-last b) (λ ())

was-ret : ∀ a b → flagVar a ++ "_was" ≡ retName b → HPr.⊥
was-ret a b = apart (was-last a) (ret-last b) (λ ())
