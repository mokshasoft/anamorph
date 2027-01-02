-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bits.Live, which agda2hs compiles.)
--
-- Two states alike on what is asked of each register (Flow.Bits.Live's
-- LiveB), and what being alike on the sets the analysis makes gives: alike
-- on what was added, and on what was there before.
module Anamorph.Flow.Bits.Asks where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; _^_; ⊥)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (fromMaybe)
open import Data.Bool.Base using (_∨_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Bits.Live
open import Anamorph.Flow.Bits.Sound using (Alike)
open import Anamorph.Flow.Bits.Trim using (eqI-≡; within)
open import Anamorph.Flow.Sem using (regs; St)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; eqS; eqS-refl; if-F; if-T; ∈-∷)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)
open import Anamorph.Prim.Names.NameMaps using (Ins; lookup-insert)
open import Anamorph.Word using (mod2; orN)
open import Anamorph.Word.Bits using (bitAt; bitAt-0; orN-bit)
open import Anamorph.Word.Mask

-- Two contents of a register, as asked: the same, or alike on the mask (as
-- 64 bits: no register is wider). No mask is negative: of one, the same.
AskEq : Ask → ℤ → ℤ → Set
AskEq Every            x y = x ≡ y
AskEq (Only (+ m))     x y = On m (mod2 64 x) (mod2 64 y)
AskEq (Only -[1+ _ ])  x y = x ≡ y

same-ask : ∀ a {x y} → x ≡ y → AskEq a x y
same-ask Every           e = e
same-ask (Only (+ m))    e = on-≡ m (cong (mod2 64) e)
same-ask (Only -[1+ _ ]) e = e

ask-on : ∀ m {x y} → AskEq (Only m) x y → On ∣ m ∣ (mod2 64 x) (mod2 64 y)
ask-on (+ m)    p = p
ask-on -[1+ m ] p = on-≡ ∣ -[1+ m ] ∣ (cong (mod2 64) p)

no-ask : ∀ a → noAsk a ≡ True → ∀ {x y} → AskEq a x y
no-ask Every ()
no-ask (Only m) h {x} {y} = subst (λ k → AskEq (Only k) x y) (sym (eqI-≡ m (+ 0) h)) (λ i t → none (trans (sym t) (bitAt-0 i)))
  where none : ∀ {A : Set} → True ≡ False → A
        none ()

-- Alike on more, alike on less.
le-ask : ∀ a b → leAsk a b ≡ True → ∀ {x y} → AskEq b x y → AskEq a x y
le-ask a                Every           _ p = same-ask a p
le-ask Every            (Only _)        ()
le-ask (Only m)         (Only -[1+ k ]) _ p = same-ask (Only m) p
le-ask (Only (+ m))     (Only (+ k))    h p = on-sub (within m k h) p
le-ask (Only -[1+ m ])  (Only (+ k))    ()

joinˡ : ∀ a b {x y} → AskEq (joinAsk a b) x y → AskEq a x y
joinˡ Every            _               p = p
joinˡ (Only m)         Every           p = same-ask (Only m) p
joinˡ (Only (+ m))     (Only (+ k))    p = on-sub (λ i t → trans (orN-bit m k i) (cong (_∨ bitAt k i) t)) p
joinˡ (Only (+ m))     (Only -[1+ k ]) p = same-ask (Only (+ m)) p
joinˡ (Only -[1+ m ])  (Only (+ k))    p = p
joinˡ (Only -[1+ m ])  (Only -[1+ k ]) p = p

joinʳ : ∀ a b {x y} → AskEq (joinAsk a b) x y → AskEq b x y
joinʳ Every            b               p = same-ask b p
joinʳ (Only _)         Every           p = p
joinʳ (Only (+ m))     (Only (+ k))    p =
  on-sub (λ i t → trans (orN-bit m k i) (trans (cong (bitAt m i ∨_) t) (BP.∨-zeroʳ (bitAt m i)))) p
joinʳ (Only (+ m))     (Only -[1+ k ]) p = p
joinʳ (Only -[1+ m ])  (Only (+ k))    p = same-ask (Only (+ k)) p
joinʳ (Only -[1+ m ])  (Only -[1+ k ]) p = p

-- ---------------------------------------------------------------------------
-- States

Alikes : LiveB → St → St → Set
Alikes l σ τ = ∀ n → AskEq (askAt n l) (regs σ n) (regs τ n)

module _ {σ τ : St} where
  At : String → Ask → Set
  At n a = AskEq a (regs σ n) (regs τ n)

  -- What was added, and what was there.
  add-alike : ∀ n a l → Alikes (addAsk n a l) σ τ → At n a × Alikes l σ τ
  add-alike n a l h = by (bool (noAsk a))
    where
    by : noAsk a ≡ True ⊎ noAsk a ≡ False → At n a × Alikes l σ τ
    by (inj₁ t) = no-ask a t , subst (λ m → Alikes m σ τ) (if-T t) h
    by (inj₂ f) = joinˡ a (askAt n l) at-n , rest
      where
      j : Ask
      j = joinAsk a (askAt n l)
      h′ : Alikes (insertNM n j l) σ τ
      h′ = subst (λ m → Alikes m σ τ) (if-F f) h
      hit : ∀ k → (k == n) ≡ True → At k j
      hit k e = subst (λ q → At k (fromMaybe (Only (+ 0)) q)) (trans (lookup-insert k n j l) (if-T e)) (h′ k)
      at-n : At n j
      at-n = hit n (Anamorph.Prim.Names.Laws.eqS-refl n)
        where import Anamorph.Prim.Names.Laws
      rest : Alikes l σ τ
      rest k = by′ (bool (k == n))
        where
        by′ : (k == n) ≡ True ⊎ (k == n) ≡ False → At k (askAt k l)
        by′ (inj₁ e) = subst (λ q → At q (askAt q l)) (sym (eqS k n e)) (joinʳ a (askAt n l) at-n)
        by′ (inj₂ e) = subst (λ q → At k (fromMaybe (Only (+ 0)) q)) (trans (lookup-insert k n j l) (if-F e)) (h′ k)

  need-alike : ∀ ns l → Alikes (addNeed ns l) σ τ → Alike ns σ τ × Alikes l σ τ
  need-alike []               l h = (λ ()) , h
  need-alike ((n HT., m) ∷ ns) l h =
    let (p , q)   = add-alike n (Only m) (addNeed ns l) h
        (ps , q′) = need-alike ns l q
    in (λ { in-here → ask-on m p ; (in-there i) → ps i }) , q′

  whole-alike : ∀ ns → Alikes (wholeS ns) σ τ → ∀ n → n ∈N ns → regs σ n ≡ regs τ n
  whole-alike ns h n i = at (has ns i)
    where
    at : ∀ {q} → lookupNM n (wholeS ns) ≡ q → At n (fromMaybe (Only (+ 0)) q)
    at e = subst (λ q → At n (fromMaybe (Only (+ 0)) q)) e (h n)
    has : ∀ s → n ∈N s → lookupNM n (wholeS s) ≡ HM.Just Every
    has (j ∷ s) t = on-j (bool (n == j))
      where
      later : (n == j) ≡ False → n ≡ j ⊎ n ∈N s → n ∈N s
      later f (inj₁ refl) = none (trans (sym (eqS-refl n)) f)
        where none : ∀ {A : Set} → True ≡ False → A
              none ()
      later f (inj₂ u) = u
      on-j : (n == j) ≡ True ⊎ (n == j) ≡ False → lookupNM n (wholeS (j ∷ s)) ≡ HM.Just Every
      on-j (inj₁ e) = trans (lookup-insert n j Every (wholeS s)) (if-T e)
      on-j (inj₂ f) = trans (lookup-insert n j Every (wholeS s)) (trans (if-F f) (has s (later f (∈-∷ n j s t))))

  join-alike : ∀ a b → Alikes (joinB a b) σ τ → (∀ {n q} → In (n HT., q) a → At n q) × Alikes b σ τ
  join-alike []               b h = (λ ()) , h
  join-alike ((n HT., q) ∷ a) b h =
    let (p , r)   = add-alike n q (joinB a b) h
        (ps , r′) = join-alike a b r
    in (λ { in-here → p ; (in-there i) → ps i }) , r′

  -- Alike on each pair of a map, alike on it.
  pairs-alike : ∀ a → (∀ {n q} → In (n HT., q) a → At n q) → Alikes a σ τ
  pairs-alike a h n = by (lookupNM n a) refl
    where
    open import Anamorph.Prim.Names.NameMaps using (lookup-in)
    by : ∀ r → lookupNM n a ≡ r → At n (fromMaybe (Only (+ 0)) r)
    by HM.Nothing  _ = no-ask (Only (+ 0)) refl {regs σ n} {regs τ n}
    by (HM.Just q) e = h (lookup-in n a q e)

  le-alike : ∀ a b → leB a b ≡ True → Alikes b σ τ → Alikes a σ τ
  le-alike a b h p = pairs-alike a (each a h)
    where
    each : ∀ a → leB a b ≡ True → ∀ {n q} → In (n HT., q) a → At n q
    each ((n HT., q) ∷ a) t in-here      = le-ask q (askAt n b) (proj₁ (split t)) (p n)
      where split : ∀ {x y} → (x && y) ≡ True → (x ≡ True) × (y ≡ True)
            split {True} {True} _ = refl , refl
    each ((n HT., q) ∷ a) t (in-there i) = each a (proj₂ (split t)) i
      where split : ∀ {x y} → (x && y) ≡ True → (x ≡ True) × (y ≡ True)
            split {True} {True} _ = refl , refl
