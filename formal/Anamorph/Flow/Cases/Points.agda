-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- The values in x (plan 0.16, section 3; Anamorph.Flow.Cases): x plus
-- constants, extended, goes up by one with x except where it reaches one
-- of the values it is pulled back from, or 0 (where it wraps): those are
-- its points (pullX). So between two points it is x plus a constant.
module Anamorph.Flow.Cases.Points where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

open import Haskell.Prim using (if_then_else_)
import Haskell.Prim.List as HL
import Haskell.Prim.Maybe as HM
open import Haskell.Prim.Maybe using (maybe)

open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW; bitsI-ok; half)
open import Anamorph.Prim using (ltI; leI; addI; subI; pow2; divI)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2; modulus; signed)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; widen; signed-small; signed-big)
open import Anamorph.Word.Arith using (mod2-+ʳ; mod2--ˡ)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)
open import Anamorph.Flow.Cases using (XE; XV; XAdd; XZ; XS; widthX; evalXI; pullX; backS; backsS)

-- ---------------------------------------------------------------------------
-- Small things

T-true : ∀ {b} → T b → b ≡ true
T-true {true} _ = refl

<ᵇ-by : ∀ m n → n ≤ m → (b : Bool) → (m ℕ.<ᵇ n) ≡ b → (m ℕ.<ᵇ n) ≡ false
<ᵇ-by m n le false e = e
<ᵇ-by m n le true  e = ⊥-elim (NP.<⇒≱ (NP.<ᵇ⇒< m n (subst T (sym e) tt)) le)

<ᵇ-false : ∀ {m n} → n ≤ m → (m ℕ.<ᵇ n) ≡ false
<ᵇ-false {m} {n} le = <ᵇ-by m n le (m ℕ.<ᵇ n) refl

true≢false : true ≡ false → ⊥
true≢false ()

bits-suc : ∀ w → bits w ≡ suc (bits w ∸ 1)
bits-suc W1  = refl
bits-suc W8  = refl
bits-suc W16 = refl
bits-suc W32 = refl
bits-suc W64 = refl

-- ---------------------------------------------------------------------------
-- Membership

in-map : ∀ (f : ℤ → ℤ) {a} (xs : List ℤ) → In a xs → In (f a) (HL.map f xs)
in-map f (x ∷ xs) in-here      = in-here
in-map f (x ∷ xs) (in-there i) = in-there (in-map f xs i)

filter-by : ∀ (p : ℤ → Bool) (a y : ℤ) (ys : List ℤ) → p a ≡ true → In a (y ∷ ys)
          → (In a ys → In a (HL.filter p ys)) → (b : Bool) → p y ≡ b → In a (HL.filter p (y ∷ ys))
filter-by p a y ys pa in-here      ih true  e = subst (λ z → In a (if z then y ∷ HL.filter p ys else HL.filter p ys)) (sym e) in-here
filter-by p a y ys pa (in-there i) ih true  e = subst (λ z → In a (if z then y ∷ HL.filter p ys else HL.filter p ys)) (sym e) (in-there (ih i))
filter-by p a y ys pa in-here      ih false e = ⊥-elim (true≢false (trans (sym pa) e))
filter-by p a y ys pa (in-there i) ih false e = subst (λ z → In a (if z then y ∷ HL.filter p ys else HL.filter p ys)) (sym e) (ih i)

filter-in : ∀ (p : ℤ → Bool) {a} (ys : List ℤ) → p a ≡ true → In a ys → In a (HL.filter p ys)
filter-in p {a} (y ∷ ys) pa i = filter-by p a y ys pa i (filter-in p ys pa) (p y) refl

maybe-there : ∀ {q} {R : List ℤ} (m : HM.Maybe ℤ) → In q R → In q (maybe R (λ z → z ∷ R) m)
maybe-there HM.Nothing  i = i
maybe-there (HM.Just _) i = in-there i

in-backs : ∀ s h size {p q} (xs : List ℤ) → backS s h size p ≡ HM.Just q → In p xs → In q (backsS s h size xs)
in-backs s h size {q = q} (x ∷ xs) e in-here =
  subst (λ m → In q (maybe (backsS s h size xs) (λ z → z ∷ backsS s h size xs) m)) (sym e) in-here
in-backs s h size (x ∷ xs) e (in-there i) = maybe-there (backS s h size x) (in-backs s h size xs e i)

-- ---------------------------------------------------------------------------
-- Words

swap : ∀ r m b → (r ℤ.+ m) ℤ.+ b ≡ (r ℤ.+ b) ℤ.+ m
swap r m b = trans (ℤP.+-assoc r m b) (trans (cong (λ z → r ℤ.+ z) (ℤP.+-comm m b)) (sym (ℤP.+-assoc r b m)))

minus-plus : ∀ r t → (r ℤ.- t) ℤ.+ t ≡ r
minus-plus r t = trans (ℤP.+-assoc r (ℤ.- t) t) (trans (cong (λ z → r ℤ.+ z) (ℤP.+-inverseˡ t)) (ℤP.+-identityʳ r))

pow-pos : ∀ W → 0 < 2 ^ W
pow-pos W = NP.m^n>0 2 W

-- A word and a multiple of 2^W: the word.
mod2-uniq : ∀ W y k → y < 2 ^ W → mod2 W (+ y ℤ.+ k ℤ.* + (2 ^ W)) ≡ y
mod2-uniq W y k lt = trans (%ℕ-+ℤkd (+ y) k (2 ^ W) ⦃ NP.m^n≢0 2 W ⦄) (mod2-id W lt)

quo : ℕ → ℤ → ℤ
quo W a = (a ℤ./ℕ (2 ^ W)) ⦃ NP.m^n≢0 2 W ⦄

mod2-parts : ∀ W a → a ≡ + mod2 W a ℤ.+ quo W a ℤ.* + (2 ^ W)
mod2-parts W a = a≡a%ℕn+[a/ℕn]*n a (2 ^ W) ⦃ NP.m^n≢0 2 W ⦄

mod2-M : ∀ W → mod2 W (+ (2 ^ W)) ≡ 0
mod2-M W =
  trans (cong (mod2 W) (sym (trans (ℤP.+-identityˡ (+ 1 ℤ.* + (2 ^ W))) (ℤP.*-identityˡ (+ (2 ^ W))))))
        (mod2-uniq W 0 (+ 1) (pow-pos W))

succ-eq : ∀ W a → a ℤ.+ + 1 ≡ + suc (mod2 W a) ℤ.+ quo W a ℤ.* + (2 ^ W)
succ-eq W a =
  trans (cong (ℤ._+ + 1) (mod2-parts W a))
        (trans (swap (+ mod2 W a) (quo W a ℤ.* + (2 ^ W)) (+ 1))
               (cong (λ t → + t ℤ.+ quo W a ℤ.* + (2 ^ W)) (NP.+-comm (mod2 W a) 1)))

succ-by : ∀ W a → (mod2 W (a ℤ.+ + 1) ≡ 0 → ⊥) → suc (mod2 W a) < 2 ^ W ⊎ suc (mod2 W a) ≡ 2 ^ W
        → mod2 W (a ℤ.+ + 1) ≡ suc (mod2 W a)
succ-by W a nz (inj₁ lt) = trans (cong (mod2 W) (succ-eq W a)) (mod2-uniq W (suc (mod2 W a)) (quo W a) lt)
succ-by W a nz (inj₂ eq) =
  ⊥-elim (nz (trans (cong (mod2 W) (succ-eq W a))
                    (trans (%ℕ-+ℤkd (+ suc (mod2 W a)) (quo W a) (2 ^ W) ⦃ NP.m^n≢0 2 W ⦄)
                           (trans (cong (λ t → mod2 W (+ t)) eq) (mod2-M W)))))

-- One more, at W bits: one more, where it does not wrap to 0.
succ-mod : ∀ W a → (mod2 W (a ℤ.+ + 1) ≡ 0 → ⊥) → mod2 W (a ℤ.+ + 1) ≡ suc (mod2 W a)
succ-mod W a nz = succ-by W a nz (NP.m≤n⇒m<n∨m≡n (mod2-< W a))

-- a - b, a below b, at W bits.
sub-eq : ∀ W a b → b ≤ 2 ^ W → + a ℤ.- + b ≡ + ((2 ^ W ∸ b) ℕ.+ a) ℤ.+ -1ℤ ℤ.* + (2 ^ W)
sub-eq W a b le =
  trans (ℤP.[+m]-[+n]≡m⊖n a b)
  (trans (sym (ℤP.+-cancelˡ-⊖ (2 ^ W ∸ b) a b))
  (trans (cong (λ t → ((2 ^ W ∸ b) ℕ.+ a) ⊖ t) (NP.m∸n+n≡m le))
  (trans (sym (ℤP.[+m]-[+n]≡m⊖n ((2 ^ W ∸ b) ℕ.+ a) (2 ^ W)))
         (cong (λ t → + ((2 ^ W ∸ b) ℕ.+ a) ℤ.+ t) (sym (ℤP.-1*i≡-i (+ (2 ^ W))))))))

sub-lt : ∀ W a b → b ≤ 2 ^ W → a < b → (2 ^ W ∸ b) ℕ.+ a < 2 ^ W
sub-lt W a b le lt = subst ((2 ^ W ∸ b) ℕ.+ a <_) (NP.m∸n+n≡m le) (NP.+-monoʳ-< (2 ^ W ∸ b) lt)

sub-mod : ∀ W a b → b ≤ 2 ^ W → a < b → mod2 W (+ a ℤ.- + b) ≡ (2 ^ W ∸ b) ℕ.+ a
sub-mod W a b le lt = trans (cong (mod2 W) (sub-eq W a b le)) (mod2-uniq W _ -1ℤ (sub-lt W a b le lt))

-- ---------------------------------------------------------------------------
-- The values in x, on naturals

evalN : XE → ℕ → ℕ
evalN (XV _)       v = v
evalN (XAdd q w k) v = mod2 (bits w) (+ evalN q v ℤ.+ + mod2 (bits w) k)
evalN (XZ _ q)     v = evalN q v
evalN (XS w q)     v = mod2 (bits w) (signed (bits (widthX q)) (evalN q v))

-- Well formed, with x of width wx: what is added is of its width, what is
-- extended is no wider than what it is extended to.
WF : W → XE → Set
WF wx (XV w)       = w ≡ wx
WF wx (XAdd q w _) = WF wx q × widthX q ≡ w
WF wx (XZ w q)     = WF wx q × bits (widthX q) ≤ bits w
WF wx (XS w q)     = WF wx q × bits (widthX q) ≤ bits w

rng : ∀ {wx} q {v} → WF wx q → v < 2 ^ bits wx → evalN q v < 2 ^ bits (widthX q)
rng (XV w)       refl     lt = lt
rng (XAdd q w k) {v} (_ , _)  _  = mod2-< (bits w) (+ evalN q v ℤ.+ + mod2 (bits w) k)
rng (XZ w q)     (wf , le) lt = widen le (rng q wf lt)
rng (XS w q)     {v} (_ , _)  _  = mod2-< (bits w) (signed (bits (widthX q)) (evalN q v))

xi : ∀ {wx} q {v} → WF wx q → v < 2 ^ bits wx → evalXI q (+ v) ≡ + evalN q v
xi (XV w)       _         _  = refl
xi (XAdd q w k) {v} (wf , _) lt =
  trans (cong (λ z → mod2I (bitsI w) (addI z (mod2I (bitsI w) k))) (xi q wf lt))
        (trans (cong (λ z → mod2I (bitsI w) (addI (+ evalN q v) z)) (mod2I-okW w k)) (mod2I-okW w (+ evalN q v ℤ.+ + mod2 (bits w) k)))
xi (XZ w q)     (wf , _) lt = xi q wf lt
xi (XS w q)     {v} (wf , _) lt =
  trans (cong (λ z → mod2I (bitsI w) (signedI (bitsI (widthX q)) z)) (xi q wf lt))
        (trans (cong (mod2I (bitsI w)) (signedI-okW (widthX q) (evalN q v) (rng q wf lt))) (mod2I-okW w (signed (bits (widthX q)) (evalN q v))))

-- ---------------------------------------------------------------------------
-- One step up

Up : XE → List ℤ → ℕ → Set
Up q ps v = (evalN q (suc v) ≡ suc (evalN q v)) × (In (+ evalN q (suc v)) (+ 0 ∷ ps) → ⊥)

-- x + k
fA : W → ℤ → ℤ → ℤ
fA w k p = mod2I (bitsI w) (subI p k)

back-n : ∀ W k y → y < 2 ^ W → mod2 W (+ mod2 W (+ y ℤ.+ + mod2 W k) ℤ.- k) ≡ y
back-n W k y lt =
  trans (mod2--ˡ W (+ y ℤ.+ + mod2 W k) k)
  (trans (cong (mod2 W) (swap (+ y) (+ mod2 W k) (ℤ.- k)))
  (trans (mod2-+ʳ W (+ y ℤ.- k) k)
  (trans (cong (mod2 W) (minus-plus (+ y) k)) (mod2-id W lt))))

back-A : ∀ w k y → y < 2 ^ bits w → fA w k (+ mod2 (bits w) (+ y ℤ.+ + mod2 (bits w) k)) ≡ + y
back-A w k y lt = trans (mod2I-okW w (subI (+ mod2 (bits w) (+ y ℤ.+ + mod2 (bits w) k)) k)) (cong +_ (back-n (bits w) k y lt))

eq-suc : ∀ y K → + suc y ℤ.+ + K ≡ (+ y ℤ.+ + K) ℤ.+ + 1
eq-suc y K = cong +_ (sym (NP.+-comm (y ℕ.+ K) 1))

-- (x + k at the next value is no point: nor is the one it is pulled from)
nin-A : ∀ q k ps v → evalN q (suc v) < 2 ^ bits (widthX q)
      → (In (+ evalN q (suc v)) (+ 0 ∷ HL.map (fA (widthX q) k) (+ 0 ∷ ps)) → ⊥)
      → In (+ mod2 (bits (widthX q)) (+ evalN q (suc v) ℤ.+ + mod2 (bits (widthX q)) k)) (+ 0 ∷ ps) → ⊥
nin-A q k ps v lt nin i =
  nin (in-there (subst (λ z → In z (HL.map (fA (widthX q) k) (+ 0 ∷ ps))) (back-A (widthX q) k _ lt)
                       (in-map (fA (widthX q) k) (+ 0 ∷ ps) i)))

up-A : ∀ W y0 y1 K (ps : List ℤ) → y1 ≡ suc y0 → (In (+ mod2 W (+ y1 ℤ.+ + K)) (+ 0 ∷ ps) → ⊥)
     → mod2 W (+ y1 ℤ.+ + K) ≡ suc (mod2 W (+ y0 ℤ.+ + K))
up-A W y0 y1 K ps e nin =
  trans (cong (mod2 W) (trans (cong (λ t → + t ℤ.+ + K) e) (eq-suc y0 K)))
        (succ-mod W (+ y0 ℤ.+ + K)
                  (λ z → nin (subst (λ t → In (+ t) (+ 0 ∷ ps))
                                    (sym (trans (cong (mod2 W) (trans (cong (λ t → + t ℤ.+ + K) e) (eq-suc y0 K))) z)) in-here)))

add-up : ∀ q k ps v → evalN q (suc v) < 2 ^ bits (widthX q)
       → Up q (HL.map (fA (widthX q) k) (+ 0 ∷ ps)) v → Up (XAdd q (widthX q) k) ps v
add-up q k ps v lt (e , nin) =
  up-A (bits (widthX q)) (evalN q v) (evalN q (suc v)) (mod2 (bits (widthX q)) k) ps e (nin-A q k ps v lt nin) ,
  nin-A q k ps v lt nin

-- x zero-extended
gZ : XE → ℤ → Bool
gZ q p = ltI p (pow2 (bitsI (widthX q)))

gZ-true : ∀ q y → y < 2 ^ bits (widthX q) → gZ q (+ y) ≡ true
gZ-true q y lt = trans (cong (λ b → ltI (+ y) (pow2 b)) (bitsI-ok (widthX q))) (T-true (NP.<⇒<ᵇ lt))

zx-up : ∀ w q ps v → evalN q (suc v) < 2 ^ bits (widthX q) → Up q (HL.filter (gZ q) (+ 0 ∷ ps)) v → Up (XZ w q) ps v
zx-up w q ps v lt (e , nin) = e , (λ i → nin (in-there (filter-in (gZ q) (+ 0 ∷ ps) (gZ-true q _ lt) i)))

-- x sign-extended: below half it is itself, from half on itself less 2^Wq
sS hS : XE → ℤ
sS q = pow2 (bitsI (widthX q))
hS q = divI (sS q) (+ 2)

zS : W → ℤ
zS w = pow2 (bitsI w)

sS-eq : ∀ q → sS q ≡ + (2 ^ bits (widthX q))
sS-eq q = cong pow2 (bitsI-ok (widthX q))

zS-eq : ∀ w → zS w ≡ + (2 ^ bits w)
zS-eq w = cong pow2 (bitsI-ok w)

hS-eq : ∀ q → hS q ≡ + (2 ^ (bits (widthX q) ∸ 1))
hS-eq q =
  trans (cong (λ b → divI (pow2 b) (+ 2)) (bitsI-ok (widthX q)))
        (cong +_ (trans (cong (λ n → 2 ^ n ℕ./ 2) (bits-suc (widthX q))) (half (bits (widthX q) ∸ 1))))

-- 2^Wq is twice half of it
two-h : ∀ w → 2 ^ bits w ≡ 2 ^ (bits w ∸ 1) ℕ.+ 2 ^ (bits w ∸ 1)
two-h w = trans (cong (2 ^_) (bits-suc w)) (cong (λ t → 2 ^ (bits w ∸ 1) ℕ.+ t) (NP.+-identityʳ (2 ^ (bits w ∸ 1))))

half-le : ∀ w → 2 ^ (bits w ∸ 1) ≤ 2 ^ bits w
half-le w = subst (2 ^ (bits w ∸ 1) ≤_) (sym (two-h w)) (NP.m≤m+n _ _)

backS-low : ∀ s h size p → ltI p h ≡ true → backS s h size p ≡ HM.Just p
backS-low s h size p e =
  subst (λ b → (if b then HM.Just p else (if leI (subI size h) p then HM.Just (addI (subI p size) s) else HM.Nothing)) ≡ HM.Just p)
        (sym e) refl

backS-high : ∀ s h size p q → ltI p h ≡ false → leI (subI size h) p ≡ true → addI (subI p size) s ≡ q → backS s h size p ≡ HM.Just q
backS-high s h size p q e1 e2 e3 =
  subst (λ b → (if b then HM.Just p else (if leI (subI size h) p then HM.Just (addI (subI p size) s) else HM.Nothing)) ≡ HM.Just q)
        (sym e1)
        (subst (λ b → (if b then HM.Just (addI (subI p size) s) else HM.Nothing) ≡ HM.Just q) (sym e2) (cong HM.Just e3))

lt-W : ∀ w q y → bits (widthX q) ≤ bits w → y < 2 ^ (bits (widthX q) ∸ 1) → y < 2 ^ bits w
lt-W w q y le lt = NP.<-≤-trans lt (NP.≤-trans (half-le (widthX q)) (NP.^-monoʳ-≤ 2 le))

small-S : ∀ w q y → bits (widthX q) ≤ bits w → y < 2 ^ (bits (widthX q) ∸ 1)
        → mod2 (bits w) (signed (bits (widthX q)) y) ≡ y
small-S w q y le lt = trans (cong (mod2 (bits w)) (signed-small (bits (widthX q)) y lt)) (mod2-id (bits w) (lt-W w q y le lt))

big-S : ∀ w q y → bits (widthX q) ≤ bits w → 2 ^ (bits (widthX q) ∸ 1) ≤ y → y < 2 ^ bits (widthX q)
      → mod2 (bits w) (signed (bits (widthX q)) y) ≡ (2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y
big-S w q y le ge lt =
  trans (cong (mod2 (bits w)) (signed-big (bits (widthX q)) y ge)) (sub-mod (bits w) y (2 ^ bits (widthX q)) (NP.^-monoʳ-≤ 2 le) lt)

-- 2^W less half of 2^Wq: 2^W less 2^Wq, and half of it.
mh-eq : ∀ w q → bits (widthX q) ≤ bits w
      → 2 ^ bits w ∸ 2 ^ (bits (widthX q) ∸ 1) ≡ (2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ 2 ^ (bits (widthX q) ∸ 1)
mh-eq w q le =
  trans (cong (_∸ 2 ^ (bits (widthX q) ∸ 1))
              (sym (trans (NP.+-assoc (2 ^ bits w ∸ 2 ^ bits (widthX q)) (2 ^ (bits (widthX q) ∸ 1)) (2 ^ (bits (widthX q) ∸ 1)))
                          (trans (cong ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+_) (sym (two-h (widthX q))))
                                 (NP.m∸n+n≡m (NP.^-monoʳ-≤ 2 le))))))
        (NP.m+n∸n≡m ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ 2 ^ (bits (widthX q) ∸ 1)) (2 ^ (bits (widthX q) ∸ 1)))

high-lt : ∀ w q y1 → bits (widthX q) ≤ bits w → 2 ^ (bits (widthX q) ∸ 1) ≤ y1
        → ltI (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1)) (hS q) ≡ false
high-lt w q y1 le ge =
  trans (cong (ltI (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1))) (hS-eq q))
        (<ᵇ-false (NP.≤-trans ge (NP.m≤n+m y1 (2 ^ bits w ∸ 2 ^ bits (widthX q)))))

high-le : ∀ w q y1 → bits (widthX q) ≤ bits w → 2 ^ (bits (widthX q) ∸ 1) ≤ y1
        → leI (subI (zS w) (hS q)) (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1)) ≡ true
high-le w q y1 le ge =
  trans (cong₂ (λ a b → leI (subI a b) (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1))) (zS-eq w) (hS-eq q))
  (trans (cong (λ z → leI z (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1)))
               (trans (ℤP.[+m]-[+n]≡m⊖n (2 ^ bits w) (2 ^ (bits (widthX q) ∸ 1)))
                      (ℤP.⊖-≥ (NP.≤-trans (half-le (widthX q)) (NP.^-monoʳ-≤ 2 le)))))
         (T-true (NP.≤⇒≤ᵇ (subst (_≤ (2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1) (sym (mh-eq w q le))
                                 (NP.+-monoʳ-≤ (2 ^ bits w ∸ 2 ^ bits (widthX q)) ge)))))

high-back : ∀ w q y1 → bits (widthX q) ≤ bits w
          → addI (subI (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1)) (zS w)) (sS q) ≡ + y1
high-back w q y1 le =
  trans (cong₂ (λ a b → addI (subI (+ ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1)) a) b) (zS-eq w) (sS-eq q))
  (trans (cong (ℤ._+ + (2 ^ bits (widthX q)))
               (trans (ℤP.[+m]-[+n]≡m⊖n ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1) (2 ^ bits w))
               (trans (cong (λ t → ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+ y1) ⊖ t) (sym (NP.m∸n+n≡m (NP.^-monoʳ-≤ 2 le))))
                      (ℤP.+-cancelˡ-⊖ (2 ^ bits w ∸ 2 ^ bits (widthX q)) y1 (2 ^ bits (widthX q))))))
  (trans (ℤP.distribˡ-⊖-+-pos (2 ^ bits (widthX q)) y1 (2 ^ bits (widthX q)))
  (trans (ℤP.⊖-≥ (NP.m≤n+m (2 ^ bits (widthX q)) y1))
         (cong +_ (NP.m+n∸n≡m y1 (2 ^ bits (widthX q)))))))

lt-eb : ∀ y h → (y ℕ.<ᵇ h) ≡ true → y < h
lt-eb y h eb = NP.<ᵇ⇒< y h (subst T (sym eb) tt)

SX : W → XE → List ℤ → List ℤ
SX w q ps = hS q ∷ backsS (sS q) (hS q) (zS w) (+ 0 ∷ ps)

sx-low : ∀ w q ps v → bits (widthX q) ≤ bits w → (evalN q (suc v) ℕ.<ᵇ 2 ^ (bits (widthX q) ∸ 1)) ≡ true
       → evalN q (suc v) ≡ suc (evalN q v) → (In (+ evalN q (suc v)) (+ 0 ∷ SX w q ps) → ⊥) → Up (XS w q) ps v
sx-low w q ps v le eb e nin =
  trans (small-S w q (evalN q (suc v)) le (lt-eb (evalN q (suc v)) (2 ^ (bits (widthX q) ∸ 1)) eb))
        (trans e (cong suc (sym (small-S w q (evalN q v) le (NP.<⇒≤ (subst (_< 2 ^ (bits (widthX q) ∸ 1)) e (lt-eb (evalN q (suc v)) (2 ^ (bits (widthX q) ∸ 1)) eb))))))) ,
  (λ i → nin (in-there (in-there (in-backs (sS q) (hS q) (zS w) (+ 0 ∷ ps)
                                    (backS-low (sS q) (hS q) (zS w) (+ evalN q (suc v)) (trans (cong (ltI (+ evalN q (suc v))) (hS-eq q)) eb))
                                    (subst (λ t → In (+ t) (+ 0 ∷ ps)) (small-S w q (evalN q (suc v)) le (lt-eb (evalN q (suc v)) (2 ^ (bits (widthX q) ∸ 1)) eb)) i)))))

ge-eb : ∀ y h → (y ℕ.<ᵇ h) ≡ false → h ≤ y
ge-eb y h eb = NP.≮⇒≥ (λ l → true≢false (trans (sym (T-true (NP.<⇒<ᵇ l))) eb))

-- (half itself is a point)
ne-h : ∀ w q ps y1 → (In (+ y1) (+ 0 ∷ SX w q ps) → ⊥) → y1 ≡ 2 ^ (bits (widthX q) ∸ 1) → ⊥
ne-h w q ps y1 nin z = nin (in-there (subst (λ t → In t (SX w q ps)) (sym (trans (cong +_ z) (sym (hS-eq q)))) in-here))

sx-high : ∀ w q ps v → bits (widthX q) ≤ bits w → evalN q (suc v) < 2 ^ bits (widthX q)
        → 2 ^ (bits (widthX q) ∸ 1) < evalN q (suc v)
        → evalN q (suc v) ≡ suc (evalN q v) → (In (+ evalN q (suc v)) (+ 0 ∷ SX w q ps) → ⊥) → Up (XS w q) ps v
sx-high w q ps v le lt gt e nin =
  trans (big-S w q (evalN q (suc v)) le (NP.<⇒≤ gt) lt)
        (trans (cong ((2 ^ bits w ∸ 2 ^ bits (widthX q)) ℕ.+_) e)
               (trans (NP.+-suc (2 ^ bits w ∸ 2 ^ bits (widthX q)) (evalN q v))
                      (cong suc (sym (big-S w q (evalN q v) le (ℕ.s≤s⁻¹ (subst (2 ^ (bits (widthX q) ∸ 1) <_) e gt))
                                                 (NP.<-trans (NP.n<1+n (evalN q v)) (subst (_< 2 ^ bits (widthX q)) e lt))))))) ,
  (λ i → nin (in-there (in-there (in-backs (sS q) (hS q) (zS w) (+ 0 ∷ ps)
                                    (backS-high (sS q) (hS q) (zS w) _ (+ evalN q (suc v))
                                                (high-lt w q (evalN q (suc v)) le (NP.<⇒≤ gt))
                                                (high-le w q (evalN q (suc v)) le (NP.<⇒≤ gt))
                                                (high-back w q (evalN q (suc v)) le))
                                    (subst (λ t → In (+ t) (+ 0 ∷ ps)) (big-S w q (evalN q (suc v)) le (NP.<⇒≤ gt) lt) i)))))

sx-by : ∀ w q ps v → bits (widthX q) ≤ bits w → evalN q (suc v) < 2 ^ bits (widthX q)
      → evalN q (suc v) ≡ suc (evalN q v) → (In (+ evalN q (suc v)) (+ 0 ∷ SX w q ps) → ⊥)
      → (b : Bool) → (evalN q (suc v) ℕ.<ᵇ 2 ^ (bits (widthX q) ∸ 1)) ≡ b → Up (XS w q) ps v
sx-by w q ps v le lt e nin true  eb = sx-low w q ps v le eb e nin
sx-by w q ps v le lt e nin false eb =
  sx-high w q ps v le lt
    (NP.≤∧≢⇒< (ge-eb (evalN q (suc v)) (2 ^ (bits (widthX q) ∸ 1)) eb) (λ z → ne-h w q ps (evalN q (suc v)) nin (sym z))) e nin

sx-up : ∀ w q ps v → bits (widthX q) ≤ bits w → evalN q (suc v) < 2 ^ bits (widthX q)
      → Up q (SX w q ps) v → Up (XS w q) ps v
sx-up w q ps v le lt (e , nin) = sx-by w q ps v le lt e nin (evalN q (suc v) ℕ.<ᵇ 2 ^ (bits (widthX q) ∸ 1)) refl

-- ---------------------------------------------------------------------------
-- The step

-- At the next value of x, where it is no point of q pulled back from ps,
-- q is one more, and none of 0 and ps.
step : ∀ {wx} q ps v → WF wx q → suc v < 2 ^ bits wx → (In (+ suc v) (pullX q ps) → ⊥) → Up q ps v
step (XV w)       ps v wf        lt nin = refl , nin
step (XAdd q w k) ps v (wf , refl) lt nin =
  add-up q k ps v (rng q wf lt) (step q (HL.map (fA (widthX q) k) (+ 0 ∷ ps)) v wf lt nin)
step (XZ w q)     ps v (wf , le) lt nin =
  zx-up w q ps v (rng q wf lt) (step q (HL.filter (gZ q) (+ 0 ∷ ps)) v wf lt nin)
step (XS w q)     ps v (wf , le) lt nin =
  sx-up w q ps v le (rng q wf lt) (step q (SX w q ps) v wf lt nin)
