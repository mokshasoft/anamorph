-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- A block, propagated: its statements in order,
-- the flags copied at its end, the bindings it ends with (endOut) and its
-- branch. Run in the second state from what is given on entry, it makes
-- the same calls, ends where the first ends, and what it ends with holds.
module Anamorph.Flow.Prop.Block where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse; length)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse; length) renaming (_++_ to _++ˡ_; foldl to foldlˡ)
open import Data.List.Properties using (++-assoc; reverse-++; ++-identityʳ; length-++)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.Prim using (subI; addI; leI)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Flags using (setsOf; in-++-inv; in-++ˡ; in-++ʰʳ)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps

-- ---------------------------------------------------------------------------
-- Lists

foldl-same : ∀ {A B : Set} (f : B → A → B) (e : B) (xs : List A) → HP.foldl f e xs ≡ foldlˡ f e xs
foldl-same f e []       = refl
foldl-same f e (x ∷ xs) = foldl-same f (f e x) xs

-- Haskell's reverse is the standard library's.
rev-same : ∀ {A : Set} (xs : List A) → HP.reverse xs ≡ reverse xs
rev-same xs = foldl-same (λ ys y → y ∷ ys) [] xs

-- What is in a list reversed is in it.
in-revl-c : ∀ {A : Set} {x : A} (acc : List A) (y : A) (xs : List A) → In x xs ⊎ In x (y ∷ acc) → In x (y ∷ xs) ⊎ In x acc
in-revl-c acc y xs (inj₁ t)            = inj₁ (in-there t)
in-revl-c acc y xs (inj₂ in-here)      = inj₁ in-here
in-revl-c acc y xs (inj₂ (in-there t)) = inj₂ t

in-revl : ∀ {A : Set} {x : A} (acc xs : List A) → In x (foldlˡ (λ ys y → y ∷ ys) acc xs) → In x xs ⊎ In x acc
in-revl acc []       t = inj₂ t
in-revl acc (y ∷ xs) t = in-revl-c acc y xs (in-revl (y ∷ acc) xs t)

in-rev-done : ∀ {A : Set} {x : A} {xs : List A} → In x xs ⊎ In x [] → In x xs
in-rev-done (inj₁ t) = t

in-rev : ∀ {A : Set} {x : A} (xs : List A) → In x (reverse xs) → In x xs
in-rev xs t = in-rev-done (in-revl [] xs t)

-- What all of a list passes, each passes.
all-in : ∀ {A : Set} (p : A → Bool) (xs : List A) (x : A) → all p xs ≡ True → In x xs → p x ≡ True
all-in p (y ∷ xs) x h in-here      = HT.fst (&&-T h)
all-in p (y ∷ xs) x h (in-there t) = all-in p xs x (HT.snd (&&-T {p y} h)) t

all-∈R : ∀ (p : Reg → Bool) (rs : List Reg) (r : Reg) → all p rs ≡ True → r ∈R rs → p r ≡ True
all-∈R p (q ∷ rs) r h here      = HT.fst (&&-T h)
all-∈R p (q ∷ rs) r h (there i) = all-∈R p rs r (HT.snd (&&-T {p q} h)) i

-- The names statements set, as endOut reads them.
sets-cm : ∀ (zs : List Stmt) → concatMap setNames zs ≡ setsOf zs
sets-cm []       = refl
sets-cm (s ∷ zs) = cong (setNames s ++_) (sets-cm zs)

-- ---------------------------------------------------------------------------
-- Lengths and what endOut takes

lengthI-len : ∀ {A : Set} (xs : List A) → lengthI xs ≡ + length xs
lengthI-len []       = refl
lengthI-len (x ∷ xs) = trans (cong (λ n → addI n (+ 1)) (lengthI-len xs)) (cong +_ (ℕP.+-comm (length xs) 1))

minus : ∀ (a b : ℕ) → (a ℕ.+ b) ⊖ b ≡ + a
minus a z      = trans (cong (_⊖ 0) (ℕP.+-identityʳ a)) refl
minus a (1+ b) = trans (cong (_⊖ 1+ b) (ℕP.+-suc a b)) (trans (ℤP.[1+m]⊖[1+n]≡m⊖n (a ℕ.+ b) b) (minus a b))

-- (a + b) - b is a.
sub-add : ∀ (a b : ℕ) → subI (+ (a ℕ.+ b)) (+ b) ≡ + a
sub-add a b = trans (ℤP.[+m]-[+n]≡m⊖n (a ℕ.+ b) b) (minus a b)

take-len : ∀ {A : Set} (zs ys : List A) → takeI (+ length zs) (zs ++ˡ ys) ≡ zs
take-len []       []       = refl
take-len []       (y ∷ ys) = refl
take-len (x ∷ zs) ys       = cong (x ∷_) (take-len zs ys)

-- What endOut takes of the statements: those the copies at the end added.
taken : ∀ {A : Set} (zs ys : List A) → takeI (subI (lengthI (zs ++ˡ ys)) (lengthI ys)) (zs ++ˡ ys) ≡ zs
taken zs ys =
  trans (cong (λ n → takeI n (zs ++ˡ ys))
              (trans (cong₂ subI (trans (lengthI-len (zs ++ˡ ys)) (cong +_ (length-++ zs))) (lengthI-len ys))
                     (sub-add (length zs) (length ys))))
        (take-len zs ys)
