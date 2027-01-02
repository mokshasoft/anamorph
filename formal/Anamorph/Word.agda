{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Words of w bits: the values of the IR.
--
-- A value of width w is a natural number in [0, 2^w), as in
-- core/Disasm/IR/Typed/Eval.hs, and every operation here is written the way
-- the evaluator computes it: the result as an integer, then `mod2 w`. So
-- this module is the evaluator's arithmetic, one function for each case of
-- `evalT`, and the laws (Anamorph.Word.Laws) are about these.
--
-- From the word library of the author's Once compiler (Once.Spec.Word:
-- words as residues, width a parameter, CompCert's model), with the IR's
-- own choices where they differ: a division by zero has no value here
-- (Once gives -1), and the bitwise operations are the IR's.
module Anamorph.Word where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not; _xor_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; sign; _◃_)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _^_; _<ᵇ_; _≡ᵇ_; nonZero)
open import Data.Nat.DivMod using (_%_; _/_)
open import Data.Nat.Properties using (m^n≢0)
import Data.Sign.Base as Sign

-- ---------------------------------------------------------------------------
-- Reduction and reading

-- 2^w, never zero.
modulus : ℕ → ℕ
modulus w = 2 ^ w

-- `mod2 w`: an integer reduced into [0, 2^w) (Haskell's `mod` by 2^w).
mod2 : ℕ → ℤ → ℕ
mod2 w z = (z %ℕ modulus w) ⦃ m^n≢0 2 w ⦄

-- Division by 2^k, rounding down (Haskell's shiftR), of an integer and of
-- a natural number.
shiftRℤ : ℤ → ℕ → ℤ
shiftRℤ z k = (z /ℕ modulus k) ⦃ m^n≢0 2 k ⦄

shiftRℕ : ℕ → ℕ → ℕ
shiftRℕ x k = (x / modulus k) ⦃ m^n≢0 2 k ⦄

-- A value read as a signed w-bit number (Eval.hs's `signed`).
signed : ℕ → ℕ → ℤ
signed w x = if x <ᵇ 2 ^ (w ∸ 1) then + x else + x ℤ.- + modulus w

-- ---------------------------------------------------------------------------
-- Operators of one width (Eval.hs: Bin, Un)

add sub mul : ℕ → ℕ → ℕ → ℕ
add w x y = mod2 w (+ x ℤ.+ + y)
sub w x y = mod2 w (+ x ℤ.- + y)
mul w x y = mod2 w (+ x ℤ.* + y)

neg inv : ℕ → ℕ → ℕ
neg w x = mod2 w (ℤ.- + x)
inv w x = mod2 w (ℤ.- + x ℤ.- + 1)        -- Haskell's complement x = -x - 1

-- Bitwise, of naturals (Haskell's .&., .|., xor on non-negative
-- integers), a bit at a time from the bottom until both are 0: no operation
-- here sets a bit where both are clear. The fuel, m + n, is never what stops
-- it (a number m has at most m bits); it only shows Agda that it stops. No
-- with and no where (Once's docs/performance-patterns.md A1, A2): the stop
-- is decided by bitsAt, given the value of x + y.
odd : ℕ → Bool
odd n = n % 2 ≡ᵇ 1

bit : Bool → ℕ
bit b = if b then 1 else 0

bitsOf : (Bool → Bool → Bool) → ℕ → ℕ → ℕ → ℕ
bitsAt : (Bool → Bool → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ

bitsOf f zero    x y = 0
bitsOf f (suc k) x y = bitsAt f k x y (x ℕ.+ y)

-- s is x + y: 0 exactly when both are.
bitsAt f k x y zero    = 0
bitsAt f k x y (suc _) = bit (f (odd x) (odd y)) ℕ.+ 2 ℕ.* bitsOf f k (x / 2) (y / 2)

andN orN xorN : ℕ → ℕ → ℕ
andN m n = bitsOf _∧_ (m ℕ.+ n) m n
orN  m n = bitsOf _∨_ (m ℕ.+ n) m n
xorN m n = bitsOf _xor_ (m ℕ.+ n) m n

and or xor : ℕ → ℕ → ℕ → ℕ
and w x y = mod2 w (+ andN x y)
or  w x y = mod2 w (+ orN x y)
xor w x y = mod2 w (+ xorN x y)

-- Unsigned division: by zero, no value.
udiv umod : ℕ → ℕ → ℕ → Maybe ℕ
udiv w x zero      = nothing
udiv w x y@(suc _) = just (mod2 w (+ (x / y)))
umod w x zero      = nothing
umod w x y@(suc _) = just (mod2 w (+ (x % y)))

-- Division truncating toward zero (C, Haskell's quot and rem), of integers.
tdiv tmod : ℤ → ℤ → ℤ
tdiv a b = (sign a Sign.* sign b) ◃ (∣ a ∣ ÷ ∣ b ∣)
  where _÷_ : ℕ → ℕ → ℕ
        n ÷ zero    = zero
        n ÷ (suc d) = n / suc d
tmod a b = sign a ◃ (∣ a ∣ ⁒ ∣ b ∣)
  where _⁒_ : ℕ → ℕ → ℕ
        n ⁒ zero    = n
        n ⁒ (suc d) = n % suc d

-- Signed division: by zero, or the most negative value by -1, no value.
isMin : ℕ → ℤ → Bool
isMin w (+ _)    = false
isMin w -[1+ n ] = suc n ≡ᵇ 2 ^ (w ∸ 1)

-- (Of the operands read as signed: p / q.)
sdivOf : (ℤ → ℤ → ℤ) → ℕ → ℤ → ℤ → Maybe ℕ
sdivOf f w p (+ zero)    = nothing
sdivOf f w p -[1+ zero ] = if isMin w p then nothing else just (mod2 w (f p -[1+ zero ]))
sdivOf f w p q           = just (mod2 w (f p q))

sdivBy : (ℤ → ℤ → ℤ) → ℕ → ℕ → ℕ → Maybe ℕ
sdivBy f w x y = sdivOf f w (signed w x) (signed w y)

sdiv smod : ℕ → ℕ → ℕ → Maybe ℕ
sdiv = sdivBy tdiv
smod = sdivBy tmod

-- The high w bits of the 2w-bit product (an arithmetic shift right by w).
umulhi smulhi : ℕ → ℕ → ℕ → ℕ
umulhi w x y = mod2 w (shiftRℤ (+ x ℤ.* + y) w)
smulhi w x y = mod2 w (shiftRℤ (signed w x ℤ.* signed w y) w)

-- ---------------------------------------------------------------------------
-- Shifts (Eval.hs: Shift): a count of w or more gives 0, or the sign in
-- every bit (Sar).

shl shr sar : ℕ → ℕ → ℕ → ℕ
shl w x k = if k <ᵇ w then mod2 w (+ (x ℕ.* 2 ^ k)) else 0
shr w x k = if k <ᵇ w then shiftRℕ x k else 0
sar w x k = mod2 w (shiftRℤ (signed w x) (if k <ᵇ w then k else w))

-- ---------------------------------------------------------------------------
-- Counting (Eval.hs: Un)

-- Set bits among the low w.
popcnt : ℕ → ℕ → ℕ
popcnt zero    x = 0
popcnt (suc w) x = x % 2 ℕ.+ popcnt w (x / 2)

-- Zero bits from the bottom, up to w (w for 0).
ctz : ℕ → ℕ → ℕ
ctz zero    x = 0
ctz (suc w) x = if x % 2 ≡ᵇ 1 then 0 else suc (ctz w (x / 2))

-- Zero bits from the top of w bits (w for 0).
-- Bits i-1 .. 0 of x, from the top: how many are zero before a one.
clzFrom : ℕ → ℕ → ℕ
clzFrom x zero    = 0
clzFrom x (suc i) = if shiftRℕ x i % 2 ≡ᵇ 1 then 0 else suc (clzFrom x i)

clz : ℕ → ℕ → ℕ
clz w x = clzFrom x w

-- How many bits a natural needs: 0 for 0 (Haskell: the length of
-- takeWhile (> 0) (iterate (`div` 2) n)). The fuel, n, is never what stops
-- it.
bitLenF : ℕ → ℕ → ℕ
bitLenF zero    n = 0
bitLenF (suc f) n = if n ≡ᵇ 0 then 0 else suc (bitLenF f (n / 2))

bitLen : ℕ → ℕ
bitLen n = bitLenF n n

-- The nearest signed 32-bit number, at width w.
sat32 : ℕ → ℕ → ℕ
sat32 w x = mod2 w ((ℤ.- + 2147483648) ℤ.⊔ ((+ 2147483647) ℤ.⊓ signed w x))

-- ---------------------------------------------------------------------------
-- Changing width (Eval.hs: ZExt keeps the value; SExt reads it as signed;
-- Trunc keeps the low bits). From width v to width w.

zext : ℕ → ℕ → ℕ → ℕ
zext v w x = x

sext trunc : ℕ → ℕ → ℕ → ℕ
sext  v w x = mod2 w (signed v x)
trunc v w x = mod2 w (+ x)

-- ---------------------------------------------------------------------------
-- Comparisons (Eval.hs: Rel): signed ones read both as signed w-bit values.

ult ule : ℕ → ℕ → Bool
ult x y = x <ᵇ y
ule x y = x <ᵇ suc y

slt sle : ℕ → ℕ → ℕ → Bool
slt w x y = signed w x ℤ.<ᵇ signed w y
sle w x y = signed w x ℤ.≤ᵇ signed w y

-- | w bits of v from bit o.
slice : ℕ → ℕ → ℕ → ℕ
slice o w v = mod2 w (+ shiftRℕ v o)
