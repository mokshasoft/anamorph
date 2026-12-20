-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: see Anamorph.IR.Eval.)
--
-- A typed expression's value fits its width: if e ∶ w and e has a value,
-- it is below 2^w (Typed.hs: "@Expr 'W16@ is a 16-bit value, an integer
-- in [0, 2^16)"). The rules of the simplifier lean on it: x + 0 is x only
-- for an x that is already a word.
module Anamorph.IR.Range where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_; _∧_; _∨_; _xor_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _≡ᵇ_; _<ᵇ_; _%_; _/_; _+_; z≤n; s≤s)
open import Data.Nat.DivMod using (m/n≤m; m%n<n)
open import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing
open import Anamorph.Word
open import Anamorph.Word.Laws using (mod2-<; widen)

-- ---------------------------------------------------------------------------
-- Widths

<W-bits : ∀ {v w} → v <W w → bits v < bits w
<W-bits 1<8   = <ᵇ⇒< 1 8 tt
<W-bits 1<16  = <ᵇ⇒< 1 16 tt
<W-bits 1<32  = <ᵇ⇒< 1 32 tt
<W-bits 1<64  = <ᵇ⇒< 1 64 tt
<W-bits 8<16  = <ᵇ⇒< 8 16 tt
<W-bits 8<32  = <ᵇ⇒< 8 32 tt
<W-bits 8<64  = <ᵇ⇒< 8 64 tt
<W-bits 16<32 = <ᵇ⇒< 16 32 tt
<W-bits 16<64 = <ᵇ⇒< 16 64 tt
<W-bits 32<64 = <ᵇ⇒< 32 64 tt

-- widthOf says what the relation says.
widthOf-sound : ∀ {e w} → e ∶ w → widthOf e ≡ w
widthOf-sound (tConst _)     = refl
widthOf-sound tReg           = refl
widthOf-sound (tMem _)       = refl
widthOf-sound (tBin ta _)    = widthOf-sound ta
widthOf-sound (tShift ta _)  = widthOf-sound ta
widthOf-sound (tRel _ _)     = refl
widthOf-sound (tLogic _ _)   = refl
widthOf-sound (tNot _)       = refl
widthOf-sound (tUn ta)       = widthOf-sound ta
widthOf-sound (tZExt _ _)    = refl
widthOf-sound (tSExt _ _)    = refl
widthOf-sound (tTrunc _ _)   = refl
widthOf-sound (tSel _ ta _)  = widthOf-sound ta
widthOf-sound tUnk           = refl

-- ---------------------------------------------------------------------------
-- Taking a value apart

map-just : ∀ {A B : Set} (f : A → B) (m : Maybe A) {r} →
           map f m ≡ just r → ∃[ x ] (m ≡ just x × f x ≡ r)
map-just f (just x) refl = x , refl , refl
map-just f nothing  ()

bind-just : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {r} →
            (m >>= f) ≡ just r → ∃[ x ] (m ≡ just x × f x ≡ just r)
bind-just (just x) f eq = x , refl , eq
bind-just nothing  f ()

if-just : ∀ {A : Set} (c : Bool) (m n : Maybe A) {r} →
          (if c then m else n) ≡ just r → m ≡ just r ⊎ n ≡ just r
if-just true  m n eq = inj₁ eq
if-just false m n eq = inj₂ eq

-- ---------------------------------------------------------------------------
-- Counts are at most the width, and the width is below 2^w

n<2^n : ∀ n → n < 2 ^ n
n<2^n zero    = s≤s z≤n
n<2^n (suc n) =                       -- 1 + suc n ≤ 2^n + 2^n = 2^(suc n)
  ≤-trans (≤-reflexive (+-comm 1 (suc n)))
    (≤-trans (+-mono-≤ (n<2^n n) (m^n>0 2 n))
             (≤-reflexive (cong (λ m → 2 ^ n + m) (sym (+-identityʳ (2 ^ n))))))

-- (an odd/even bit is at most 1)
%2≤1 : ∀ x → x % 2 ≤ 1
%2≤1 x = ≤-pred (m%n<n x 2)

popcnt-≤ : ∀ w x → popcnt w x ≤ w
popcnt-≤ zero    x = z≤n
popcnt-≤ (suc w) x = +-mono-≤ (%2≤1 x) (popcnt-≤ w (x / 2))

ctz-≤ : ∀ w x → ctz w x ≤ w
ctz-≤ zero    x = z≤n
ctz-≤ (suc w) x with x % 2 ≡ᵇ 1
... | true  = z≤n
... | false = s≤s (ctz-≤ w (x / 2))

clzFrom-≤ : ∀ x i → clzFrom x i ≤ i
clzFrom-≤ x zero    = z≤n
clzFrom-≤ x (suc i) with shiftRℕ x i % 2 ≡ᵇ 1
... | true  = z≤n
... | false = s≤s (clzFrom-≤ x i)

-- ---------------------------------------------------------------------------
-- Each operator gives a word

1≤2^ : ∀ w → 0 < 2 ^ w
1≤2^ w = m^n>0 2 w

udiv-< : ∀ w x y {r} → udiv w x y ≡ just r → r < modulus w
udiv-< w x (suc y) refl = mod2-< w (+ (x / suc y))

umod-< : ∀ w x y {r} → umod w x y ≡ just r → r < modulus w
umod-< w x (suc y) refl = mod2-< w (+ (x % suc y))

sdivOf-< : ∀ f w p q {r} → sdivOf f w p q ≡ just r → r < modulus w
sdivOf-< f w p (+ suc n) refl = mod2-< w (f p (+ suc n))
sdivOf-< f w p -[1+ zero ] eq with isMin w p
sdivOf-< f w p -[1+ zero ] refl | false = mod2-< w (f p -[1+ zero ])
sdivOf-< f w p -[1+ suc n ] refl = mod2-< w (f p -[1+ suc n ])

module _ (M : Machine) where
  open Machine M
  open Meaning M

  bool-< : ∀ b → bool b < 2
  bool-< true  = s≤s (s≤s z≤n)
  bool-< false = s≤s z≤n

  binOp-< : ∀ o {w x y r} → binOp o w x y ≡ just r → r < 2 ^ w
  binOp-< Add    {w} {x} {y} refl = mod2-< w (+ x ℤ.+ + y)
  binOp-< Sub    {w} {x} {y} refl = mod2-< w (+ x ℤ.- + y)
  binOp-< Mul    {w} {x} {y} refl = mod2-< w (+ x ℤ.* + y)
  binOp-< And    {w} {x} {y} refl = mod2-< w (+ bitwise _∧_ w x y)
  binOp-< Or     {w} {x} {y} refl = mod2-< w (+ bitwise _∨_ w x y)
  binOp-< Xor    {w} {x} {y} refl = mod2-< w (+ bitwise _xor_ w x y)
  binOp-< UDiv   {w} {x} {y} eq = udiv-< w x y eq
  binOp-< UMod   {w} {x} {y} eq = umod-< w x y eq
  binOp-< SDiv   {w} {x} {y} eq = sdivOf-< tdiv w (signed w x) (signed w y) eq
  binOp-< SMod   {w} {x} {y} eq = sdivOf-< tmod w (signed w x) (signed w y) eq
  binOp-< UMulHi {w} {x} {y} refl = mod2-< w (shiftRℤ (+ x ℤ.* + y) w)
  binOp-< SMulHi {w} {x} {y} refl = mod2-< w (shiftRℤ (signed w x ℤ.* signed w y) w)
  binOp-< (Fp o) eq   = fpArith-< eq

  -- (a right shift needs a word to start from)
  shOp-< : ∀ o w x k → x < 2 ^ w → shOp o w x k < 2 ^ w
  shOp-< Shl w x k _ with k <ᵇ w
  ... | true  = mod2-< w (+ (x ℕ.* 2 ^ k))
  ... | false = 1≤2^ w
  shOp-< Shr w x k x< with k <ᵇ w
  ... | true  = ≤-<-trans (m/n≤m x (modulus k) ⦃ m^n≢0 2 k ⦄) x<
  ... | false = 1≤2^ w
  shOp-< Sar w x k _ = mod2-< w (shiftRℤ (signed w x) (if k <ᵇ w then k else w))

  unOp-< : ∀ o w x {r} → unOp o w x ≡ just r → r < 2 ^ w
  unOp-< Neg    w x refl = mod2-< w (ℤ.- + x)
  unOp-< Inv    w x refl = mod2-< w (ℤ.- + x ℤ.- + 1)
  unOp-< Popcnt w x refl = ≤-<-trans (popcnt-≤ w x) (n<2^n w)
  unOp-< Ctz    w x refl = ≤-<-trans (ctz-≤ w x) (n<2^n w)
  unOp-< Clz    w x refl = ≤-<-trans (clzFrom-≤ x w) (n<2^n w)
  unOp-< Sat32  w x refl = mod2-< w ((ℤ.- + 2147483648) ℤ.⊔ ((+ 2147483647) ℤ.⊓ signed w x))
  unOp-< (FpTo o) w x eq with w ≡ᵇ 64 in is64
  ... | true  = subst (λ v → _ < 2 ^ v) (sym (≡ᵇ⇒≡ w 64 (subst T (sym is64) tt))) (fpFun-< eq)

  logic-< : ∀ c m {r} → (if c then map (λ y → bool (nonzero y)) m else just 0) ≡ just r → r < 2
  logic-< true  m eq with map-just _ m eq
  ... | y , _ , refl = bool-< (nonzero y)
  logic-< false m refl = s≤s z≤n

  logic′-< : ∀ c m {r} → (if c then just 1 else map (λ y → bool (nonzero y)) m) ≡ just r → r < 2
  logic′-< true  m refl = s≤s (s≤s z≤n)
  logic′-< false m eq with map-just _ m eq
  ... | y , _ , refl = bool-< (nonzero y)

  -- ---------------------------------------------------------------------------
  -- The lemma

  range : ∀ {e w x} → e ∶ w → eval e ≡ just x → x < 2 ^ bits w
  range (tConst {w} {n} _) refl = mod2-< (bits w) (+ n)
  range (tReg {r}) refl = mod2-< (bits (regW r)) (reg (regName r))
  range (tMem {w} {a} _) eq with map-just _ (eval a) eq
  ... | x , _ , refl = mod2-< (bits w) (load (bits w) x)
  range (tBin {o} {a} {b} ta tb) eq with bind-just (eval a) _ eq
  ... | x , _ , eq₁ with bind-just (eval b) _ eq₁
  ... | y , _ , eq₂ = subst (λ v → _ < 2 ^ bits v) (widthOf-sound ta) (binOp-< o eq₂)
  range (tShift {o} {a} {c} ta tc) eq with bind-just (eval a) _ eq
  ... | x , ea , eq₁ with map-just _ (eval c) eq₁
  ... | k , _ , refl = subst (λ v → shOp o (bits (widthOf a)) x k < 2 ^ bits v) (widthOf-sound ta)
                         (shOp-< o _ x k (subst (λ v → x < 2 ^ bits v) (sym (widthOf-sound ta)) (range ta ea)))
  range (tRel {o} {a} {b} _ _) eq with bind-just (eval a) _ eq
  ... | x , _ , eq₁ with bind-just (eval b) _ eq₁
  ... | y , _ , eq₂ with map-just bool (relOp o (bits (widthOf a)) x y) eq₂
  ... | v , _ , refl = bool-< v
  range (tLogic {LAnd} {a} {b} _ _) eq with bind-just (eval a) _ eq
  ... | x , _ , eq₁ = logic-< (nonzero x) (eval b) eq₁
  range (tLogic {LOr} {a} {b} _ _) eq with bind-just (eval a) _ eq
  ... | x , _ , eq₁ = logic′-< (nonzero x) (eval b) eq₁
  range (tNot {a} _) eq with map-just _ (eval a) eq
  ... | x , _ , refl = bool-< (x ≡ᵇ 0)
  range (tUn {o} {a} ta) eq with bind-just (eval a) _ eq
  ... | x , _ , eq₁ = subst (λ v → _ < 2 ^ bits v) (widthOf-sound ta) (unOp-< o _ x eq₁)
  range (tZExt v<w ta) eq = widen (<⇒≤ (<W-bits v<w)) (range ta eq)
  range (tSExt {w} {v} {a} _ _) eq with map-just _ (eval a) eq
  ... | x , _ , refl = mod2-< (bits w) (signed (bits (widthOf a)) x)
  range (tTrunc {w} {v} {a} _ _) eq with map-just _ (eval a) eq
  ... | x , _ , refl = mod2-< (bits w) (+ x)
  range (tSel {c} {a} {b} _ ta tb) eq with bind-just (eval c) _ eq
  ... | v , _ , eq₁ with if-just (nonzero v) (eval a) (eval b) eq₁
  ... | inj₁ ea = range ta ea
  ... | inj₂ eb = range tb eb
  range tUnk ()
