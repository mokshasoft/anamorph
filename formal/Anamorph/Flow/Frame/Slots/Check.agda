-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, what the check gives (plan 0.16): each region of
-- a width of bytes, none named sp0, their names one each, those of two
-- apart, apart in memory too (at s0 plus their offsets).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Check (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; all; List; []; _∷_; _==_; iFoldableList)
open import Haskell.Prim using (magic)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _≤_; _<_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Anamorph.IR.Stmt using (Block)
open import Anamorph.Prim using (ltI)
open import Anamorph.Prim.Names.Laws using (neqS)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Frame.Sp using (SpCfg; sp0Name)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn

gpos-of : ∀ bs gs g → regionsOk bs gs ≡ True → In g gs → 0 < nB (rgW g)
gpos-of bs gs g ok i = nB-pos (rgW g) (&&-l _ _ (all-in _ gs (&&-r (regionsApart gs) _ ok) i))

nsp-of : ∀ bs gs g → regionsOk bs gs ≡ True → In g gs → rgName g ≡ sp0Name → ⊥
nsp-of bs gs g ok i e = magic (neqS (rgName g) sp0Name (&&-l (not (rgName g == sp0Name)) _ (&&-r (ltI (+ 0) (bytesOf (rgW g))) _ (all-in _ gs (&&-r (regionsApart gs) _ ok) i))) (sym e))

-- Names one each.
uniq-of : ∀ gs → regionsApart gs ≡ True → ∀ g h → In g gs → In h gs → rgName g ≡ rgName h → g ≡ h
uniq-of (x ∷ xs) ok .x .x in-here      in-here      e = refl
uniq-of (x ∷ xs) ok .x h  in-here      (in-there j) e =
  magic (neqS (rgName h) (rgName x) (&&-r _ _ (all-in _ xs (&&-l _ _ ok) j)) e)
uniq-of (x ∷ xs) ok g  .x (in-there i) in-here      e =
  magic (neqS (rgName g) (rgName x) (&&-r _ _ (all-in _ xs (&&-l _ _ ok) i)) (sym e))
uniq-of (x ∷ xs) ok g  h  (in-there i) (in-there j) e = uniq-of xs (&&-r _ _ ok) g h i j e

-- At s0 plus their offsets: apart.
module At (s0 : ℕ) (base : Region → ℕ) where

  conv : ∀ u v n bu bv → + s0 ℤ.+ u ≡ + bu → + s0 ℤ.+ v ≡ + bv → u ℤ.+ + n ℤ.≤ v → bu + n ≤ bv
  conv u v n bu bv eu ev le =
    ℤP.drop‿+≤+ (subst₂ ℤ._≤_ (trans (sym (ℤP.+-assoc (+ s0) u (+ n))) (cong (λ z → z ℤ.+ + n) eu)) ev (ℤP.+-monoʳ-≤ (+ s0) le))

  ab : ∀ g h → + s0 ℤ.+ rgOff g ≡ + base g → + s0 ℤ.+ rgOff h ≡ + base h
     → (rgOff h ℤ.+ + nB (rgW h) ℤ.≤ rgOff g) ⊎ (rgOff g ℤ.+ + nB (rgW g) ℤ.≤ rgOff h) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g)
  ab g h eg eh (inj₁ le) = inj₂ (conv (rgOff h) (rgOff g) (nB (rgW h)) (base h) (base g) eh eg le)
  ab g h eg eh (inj₂ le) = inj₁ (conv (rgOff g) (rgOff h) (nB (rgW g)) (base g) (base h) eg eh le)

  apart-base : ∀ g h → + s0 ℤ.+ rgOff g ≡ + base g → + s0 ℤ.+ rgOff h ≡ + base h → apart (rgOff h) (bytesOf (rgW h)) g ≡ True
             → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g)
  apart-base g h eg eh ap = ab g h eg eh (apart-ok (rgOff h) (nB (rgW h)) g (subst (λ z → apart (rgOff h) z g ≡ True) (bytes-nat (rgW h)) ap))

  swap : ∀ {A B : Set} → A ⊎ B → B ⊎ A
  swap (inj₁ a) = inj₂ a
  swap (inj₂ b) = inj₁ b

  sep-of : ∀ gs → regionsApart gs ≡ True → (∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
         → ∀ g h → In g gs → In h gs → (rgName g ≡ rgName h → ⊥) → (base g + nB (rgW g) ≤ base h) ⊎ (base h + nB (rgW h) ≤ base g)
  sep-of (x ∷ xs) ok bat .x .x in-here      in-here      ne = ⊥-elim (ne refl)
  sep-of (x ∷ xs) ok bat .x h  in-here      (in-there j) ne =
    apart-base x h (bat x in-here) (bat h (in-there j)) (&&-l _ _ (all-in _ xs (&&-l _ _ ok) j))
  sep-of (x ∷ xs) ok bat g  .x (in-there i) in-here      ne =
    swap (apart-base x g (bat x in-here) (bat g (in-there i)) (&&-l _ _ (all-in _ xs (&&-l _ _ ok) i)))
  sep-of (x ∷ xs) ok bat g  h  (in-there i) (in-there j) ne = sep-of xs (&&-r _ _ ok) (λ k t → bat k (in-there t)) g h i j ne
