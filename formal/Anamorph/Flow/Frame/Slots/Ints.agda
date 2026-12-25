-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a's check, as facts (plan 0.16, "How step 3 is
-- built"): an access inside a region is at a byte offset d of it, its
-- bytes within the region's; apart, its bytes and the region's share none;
-- a width's bytes as a natural.
module Anamorph.Flow.Frame.Slots.Ints where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; List; []; _∷_; Maybe; Just; Nothing; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (T)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim using (leI; ltI; addI; subI)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Frame.Slots using (Region; rgOff; rgW; rgName; bytesOf; rgEnd; inside; apart; regionAt)

-- ---------------------------------------------------------------------------
-- Booleans

&&-l : ∀ (a b : Bool) → (a && b) ≡ True → a ≡ True
&&-l True  b e = refl

&&-r : ∀ (a b : Bool) → (a && b) ≡ True → b ≡ True
&&-r True  b e = e

||-or : ∀ (a b : Bool) → (a || b) ≡ True → a ≡ True ⊎ b ≡ True
||-or True  b e = inj₁ refl
||-or False b e = inj₂ e

not-T : ∀ (a : Bool) → not a ≡ True → a ≡ False
not-T False e = refl

all-in : ∀ {A : Set} (p : A → Bool) (xs : List A) {x : A} → all p xs ≡ True → In x xs → p x ≡ True
all-in p (y ∷ ys) h in-here      = &&-l (p y) (all p ys) h
all-in p (y ∷ ys) h (in-there i) = all-in p ys (&&-r (p y) (all p ys) h) i

if-T′ : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ True → (if b then x else y) ≡ x
if-T′ True refl = refl

if-F′ : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ False → (if b then x else y) ≡ y
if-F′ False refl = refl

-- ---------------------------------------------------------------------------
-- Integers

le-ok : ∀ {a b} → leI a b ≡ True → a ℤ.≤ b
le-ok {a} {b} h = ℤP.≤ᵇ⇒≤ (subst T (sym h) tt)

lt-ok : ∀ {a b} → ltI a b ≡ True → a ℤ.< b
lt-ok {a} {b} h = ℤP.<ᵇ⇒< (subst T (sym h) tt)

-- A width's bytes.
nB : W → ℕ
nB W1  = 0
nB W8  = 1
nB W16 = 2
nB W32 = 4
nB W64 = 8

bytes-nat : ∀ w → bytesOf w ≡ + nB w
bytes-nat W1  = refl
bytes-nat W8  = refl
bytes-nat W16 = refl
bytes-nat W32 = refl
bytes-nat W64 = refl

bits-nB : ∀ w → 0 < nB w → bits w ≡ 8 * nB w
bits-nB W8  _ = refl
bits-nB W16 _ = refl
bits-nB W32 _ = refl
bits-nB W64 _ = refl

nB-pos : ∀ w → ltI (+ 0) (bytesOf w) ≡ True → 0 < nB w
nB-pos w h = ℤP.drop‿+<+ (subst (+ 0 ℤ.<_) (bytes-nat w) (lt-ok h))

nB-≤8 : ∀ w → nB w ≤ 8
nB-≤8 W1  = z≤n
nB-≤8 W8  = s≤s z≤n
nB-≤8 W16 = s≤s (s≤s z≤n)
nB-≤8 W32 = s≤s (s≤s (s≤s (s≤s z≤n)))
nB-≤8 W64 = NP.≤-refl

-- ---------------------------------------------------------------------------
-- Inside a region: at a natural offset d of it, its bytes within.

record Inside (c : ℤ) (n : ℕ) (g : Region) : Set where
  constructor ins
  field
    in-d  : ℕ
    in-at : c ≡ rgOff g ℤ.+ + in-d
    in-le : in-d + n ≤ nB (rgW g)
open Inside public

-- Integer steps.
zcancel : ∀ a z → ℤ.- a ℤ.+ (a ℤ.+ z) ≡ z
zcancel a z = trans (sym (ℤP.+-assoc (ℤ.- a) a z)) (trans (cong (ℤ._+ z) (ℤP.+-inverseˡ a)) (ℤP.+-identityˡ z))

zminus : ∀ a b → (a ℤ.+ b) ℤ.- a ≡ b
zminus a b = trans (cong (ℤ._- a) (ℤP.+-comm a b)) (trans (ℤP.+-assoc b a (ℤ.- a)) (trans (cong (λ zz → b ℤ.+ zz) (ℤP.+-inverseʳ a)) (ℤP.+-identityʳ b)))

zback : ∀ a c → a ℤ.+ (c ℤ.- a) ≡ c
zback a c = trans (ℤP.+-comm a (c ℤ.- a)) (trans (ℤP.+-assoc c (ℤ.- a) a) (trans (cong (λ zz → c ℤ.+ zz) (ℤP.+-inverseˡ a)) (ℤP.+-identityʳ c)))

cancel-≤ : ∀ a x y → a ℤ.+ x ℤ.≤ a ℤ.+ y → x ℤ.≤ y
cancel-≤ a x y le = subst₂ ℤ._≤_ (zcancel a x) (zcancel a y) (ℤP.+-monoʳ-≤ (ℤ.- a) le)

sub-nat : ∀ (a c : ℤ) → a ℤ.≤ c → Σ ℕ (λ d → c ≡ a ℤ.+ + d)
sub-nat a c le = ℤ.∣ c ℤ.- a ∣ , sym (trans (cong (λ zz → a ℤ.+ zz) (ℤP.0≤i⇒+∣i∣≡i (ℤP.i≤j⇒0≤j-i le))) (zback a c))

inside-at : ∀ c n g d → c ≡ rgOff g ℤ.+ + d → c ℤ.+ + n ℤ.≤ rgEnd g → d + n ≤ nB (rgW g)
inside-at c n g d e hi =
  ℤP.drop‿+≤+ (cancel-≤ (rgOff g) (+ (d + n)) (+ nB (rgW g))
    (subst₂ ℤ._≤_ (trans (cong (ℤ._+ + n) e) (trans (ℤP.+-assoc (rgOff g) (+ d) (+ n)) (cong (λ zz → rgOff g ℤ.+ zz) (sym (ℤP.pos-+ d n)))))
                  (cong (λ zz → rgOff g ℤ.+ zz) (bytes-nat (rgW g))) hi))

inside-of : ∀ c n g → rgOff g ℤ.≤ c → c ℤ.+ + n ℤ.≤ rgEnd g → Inside c n g
inside-of c n g lo hi = ins (proj₁ (sub-nat (rgOff g) c lo)) (proj₂ (sub-nat (rgOff g) c lo)) (inside-at c n g (proj₁ (sub-nat (rgOff g) c lo)) (proj₂ (sub-nat (rgOff g) c lo)) hi)

inside-ok : ∀ c n g → inside c (+ n) g ≡ True → Inside c n g
inside-ok c n g h = inside-of c n g (le-ok (&&-l _ _ h)) (le-ok (&&-r (leI (rgOff g) c) _ h))

-- Apart from a region: before it or after it.
apart-by : ∀ c n g → leI (c ℤ.+ + n) (rgOff g) ≡ True ⊎ leI (rgEnd g) c ≡ True → (c ℤ.+ + n ℤ.≤ rgOff g) ⊎ (rgOff g ℤ.+ + nB (rgW g) ℤ.≤ c)
apart-by c n g (inj₁ a) = inj₁ (le-ok a)
apart-by c n g (inj₂ b) = inj₂ (subst (ℤ._≤ c) (cong (λ zz → rgOff g ℤ.+ zz) (bytes-nat (rgW g))) (le-ok b))

apart-ok : ∀ c n g → apart c (+ n) g ≡ True → (c ℤ.+ + n ℤ.≤ rgOff g) ⊎ (rgOff g ℤ.+ + nB (rgW g) ℤ.≤ c)
apart-ok c n g h = apart-by c n g (||-or (leI (c ℤ.+ + n) (rgOff g)) (leI (rgEnd g) c) h)

-- The region an access is found inside: one of them, the access inside it.
ra-step : ∀ h hs c n {g} (b : Bool) → inside c n h ≡ b → (regionAt hs c n ≡ Just g → In g hs × inside c n g ≡ True)
        → (if b then Just h else regionAt hs c n) ≡ Just g → In g (h ∷ hs) × inside c n g ≡ True
ra-step h hs c n True  eb ih refl = in-here , eb
ra-step h hs c n False eb ih e    = in-there (proj₁ (ih e)) , proj₂ (ih e)

regionAt-ok : ∀ gs c n {g} → regionAt gs c n ≡ Just g → In g gs × inside c n g ≡ True
regionAt-ok (h ∷ hs) c n e = ra-step h hs c n (inside c n h) refl (regionAt-ok hs c n) e
