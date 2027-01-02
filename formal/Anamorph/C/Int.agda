-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.Syntax is compiled by agda2hs.)
--
-- C's integers: the expressions the printer
-- writes, with C11's meaning (6.3.1, 6.5) where int has `ib` bits (16 or
-- 32: the machine's). A value is its type and its bit pattern (a natural
-- number below 2^bits, as Anamorph.Word's), its number the pattern read
-- as the type says. An expression's type is static (`tyOf`); its value is
-- a pattern of that type, or nothing where C leaves the behaviour
-- undefined: an overflow of a signed operation, a shift by a negative
-- count or one of the type's width or more, a negative number shifted
-- left, a division by zero, the least number divided by -1.
--
-- Where C says the implementation defines it, GCC's, Clang's and TI's
-- documented choice (formal/TRUSTED.md): a number converted to a signed
-- type it does not fit is reduced modulo 2^bits, and `>>` of a negative
-- number is arithmetic.
module Anamorph.C.Int where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _≤ᵇ_; _<ᵇ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _∸_; _≡ᵇ_)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Char using (Char)

open import Anamorph.C.Syntax
open import Anamorph.Word using (mod2; signed; andN; orN; xorN; tdiv; tmod; shiftRℤ; inv; clz; ctz; popcnt; umulhi; smulhi; sat32; shl; shr; sar)

-- ---------------------------------------------------------------------------
-- Types (Anamorph.C.Syntax's)

-- The promotions (6.3.1.1): a type narrower than int is int (int holds
-- all of its values); any other is itself.
prom : ℕ → CTy → CTy
prom ib (Ty s w) = if ℤ.∣ w ∣ ℕ.<ᵇ ib then Ty true (+ ib) else Ty s w

-- The usual arithmetic conversions (6.3.1.8) of two promoted types: of
-- two widths, the wider (its rank is greater, and a signed one holds every
-- value of a narrower unsigned one); of one width, unsigned if either is.
common : CTy → CTy → CTy
common (Ty s w) (Ty t v) =
  if ℤ.∣ w ∣ ℕ.<ᵇ ℤ.∣ v ∣ then Ty t v else if ℤ.∣ v ∣ ℕ.<ᵇ ℤ.∣ w ∣ then Ty s w else Ty (s ∧ t) w

-- int.
intT : ℕ → CTy
intT ib = Ty true (+ ib)

-- ---------------------------------------------------------------------------
-- Values

-- The number a pattern of the type is.
num : CTy → ℕ → ℤ
num (Ty true  w) x = signed ℤ.∣ w ∣ x
num (Ty false w) x = + x

-- The pattern of a number converted to the type (6.3.1.3: modulo 2^bits
-- to an unsigned type; to a signed one, the implementations' choice).
conv : CTy → ℤ → ℕ
conv t z = mod2 ℤ.∣ bits t ∣ z

-- Whether the type holds the number.
fits : CTy → ℤ → Bool
fits (Ty true  w) z = (ℤ.- + (2 ^ (ℤ.∣ w ∣ ∸ 1)) ≤ᵇ z) ∧ (z <ᵇ + (2 ^ (ℤ.∣ w ∣ ∸ 1)))
fits (Ty false w) z = (+ 0 ≤ᵇ z) ∧ (z <ᵇ + (2 ^ ℤ.∣ w ∣))

-- A pattern of one type converted to another.
cast : CTy → CTy → ℕ → ℕ
cast to from x = conv to (num from x)

-- (an operation's result: in the type, or for a signed one, undefined
-- where it does not fit)
result : CTy → ℤ → Maybe ℕ
result t z = if sgn t then (if fits t z then just (conv t z) else nothing) else just (conv t z)

-- ---------------------------------------------------------------------------
-- Expressions

-- What a variable and memory hold: each its pattern.
record CEnv : Set where
  field
    var  : List Char → ℕ
    load : ℕ → ℕ → ℕ      -- bits, address
    addr : List Char → ℕ  -- the address of an object in memory, by its name
open CEnv public

-- (a helper's shift of a value of w bits)
shvOf : CSh → ℕ → ℕ → ℕ → ℕ
shvOf CSl = shl
shvOf CSr = shr
shvOf CSa = sar

-- (a helper's quotient of two numbers of 32 bits, by zero 0)
udz sdz : ℕ → ℕ → ℕ
udz x 0       = 0
udz x (suc y) = x ℕ./ suc y
sdz x y = if y ≡ᵇ 0 then 0 else if y ≡ᵇ 4294967295 then mod2 32 (+ 0 ℤ.- + x) else mod2 32 (tdiv (signed 32 x) (signed 32 y))

-- (`san`: a signed left shift as the compilers' sanitizers check it, for
-- the test against them, tools/cint-agrees.py: undefined only of a negative
-- number or where a bit goes past the width, not into the sign bit. C11's
-- rule, `san` false, is the model's.)
module SemWith (ib : ℕ) (ρ : CEnv) (san : Bool) where

  -- Each expression's type.
  tyOf : CE → CTy
  tyBin : COp → CTy → CTy → CTy
  tyOf (ELit _ t)    = t
  tyOf (EVar _ t)    = prom ib t
  tyOf (ELoad t _)   = prom ib t
  tyOf (EGlob _ t)   = prom ib t
  tyOf (EPVar _ t)   = prom ib t
  tyOf (EPAt _ _ _ _ t) = prom ib t
  tyOf (EIx _ _ _ _ _ _ t) = prom ib t
  tyOf (EPIx _ _ _ _ t) = prom ib t
  tyOf (EUnk _ t) = prom ib t
  tyOf (ECast t _)   = prom ib t
  tyOf (EBin o a b)  = tyBin o (tyOf a) (tyOf b)
  tyOf (EUn CNot _)  = intT ib
  tyOf (EUn CNeg a)  = tyOf a
  tyOf (EUn CInv a)  = tyOf a
  tyOf (EUn (CClz _) _) = Ty false (+ 64)
  tyOf (EUn (CCtz _) _) = Ty false (+ 64)
  tyOf (EUn (CPop _) _) = Ty false (+ 64)
  tyOf (EUn (CSat _) _) = Ty false (+ 64)
  tyOf (ESel _ a b)  = common (tyOf a) (tyOf b)
  -- (a shift has its left operand's type; a comparison and a logical
  -- operator, int)
  tyBin CShl  a _ = a
  tyBin CShr  a _ = a
  tyBin CLt   _ _ = intT ib
  tyBin CLe   _ _ = intT ib
  tyBin CGt   _ _ = intT ib
  tyBin CGe   _ _ = intT ib
  tyBin CEq   _ _ = intT ib
  tyBin CNe   _ _ = intT ib
  tyBin CLAnd _ _ = intT ib
  tyBin CLOr  _ _ = intT ib
  tyBin CAdd  a b = common a b
  tyBin CSub  a b = common a b
  tyBin CMul  a b = common a b
  tyBin CDiv  a b = common a b
  tyBin CMod  a b = common a b
  tyBin CAnd  a b = common a b
  tyBin COr   a b = common a b
  tyBin CXor  a b = common a b
  tyBin (CMulHi _ _) _ _ = Ty false (+ 64)
  tyBin (CShv _ _) _ _ = Ty false (+ 64)
  tyBin CUdz _ _ = Ty false (+ 32)
  tyBin CSdz _ _ = Ty false (+ 32)

  -- (a truth as int)
  truth : Bool → ℕ
  truth b = if b then 1 else 0

  -- The arithmetic of the usual conversions' type t, of the operands'
  -- numbers there.
  arith : COp → CTy → ℤ → ℤ → Maybe ℕ
  arith CAdd t x y = result t (x ℤ.+ y)
  arith CSub t x y = result t (x ℤ.- y)
  arith CMul t x y = result t (x ℤ.* y)
  arith CDiv t x (+ zero) = nothing
  arith CDiv t x y = result t (tdiv x y)
  arith CMod t x (+ zero) = nothing
  arith CMod t x y = if fits t (tdiv x y) then just (conv t (tmod x y)) else nothing
  arith CAnd t x y = just (andN (conv t x) (conv t y))
  arith COr  t x y = just (orN (conv t x) (conv t y))
  arith CXor t x y = just (xorN (conv t x) (conv t y))
  arith CLt  t x y = just (truth (x <ᵇ y))
  arith CLe  t x y = just (truth (x ≤ᵇ y))
  arith CGt  t x y = just (truth (y <ᵇ x))
  arith CGe  t x y = just (truth (y ≤ᵇ x))
  arith CEq  t x y = just (truth ((x ≤ᵇ y) ∧ (y ≤ᵇ x)))
  arith CNe  t x y = just (truth (not ((x ≤ᵇ y) ∧ (y ≤ᵇ x))))
  arith CShl  _ _ _ = nothing
  arith CShr  _ _ _ = nothing
  arith CLAnd _ _ _ = nothing
  arith CLOr  _ _ _ = nothing
  arith (CMulHi _ _) _ _ _ = nothing
  arith (CShv _ _) _ _ _ = nothing
  arith CUdz _ _ _ = nothing
  arith CSdz _ _ _ = nothing

  -- A shift (6.5.7): of the promoted left operand t by a count c.
  shiftL shiftR : CTy → ℤ → ℤ → Maybe ℕ
  shiftL t x -[1+ _ ] = nothing
  shiftL t x (+ c) =
    if ℤ.∣ bits t ∣ ℕ.≤ᵇ c then nothing
    else if sgn t then (if x <ᵇ + 0 then nothing
                        else if san then (if x ℤ.* + (2 ^ c) <ᵇ + (2 ^ ℤ.∣ bits t ∣) then just (conv t (x ℤ.* + (2 ^ c))) else nothing)
                        else result t (x ℤ.* + (2 ^ c)))
    else just (conv t (x ℤ.* + (2 ^ c)))
  shiftR t x -[1+ _ ] = nothing
  shiftR t x (+ c) = if ℤ.∣ bits t ∣ ℕ.≤ᵇ c then nothing else just (conv t (shiftRℤ x c))

  -- Each expression's value: a pattern of its type, or nothing
  -- (undefined).
  eval : CE → Maybe ℕ
  evalBin : COp → CE → CE → Maybe ℕ
  evalUn : CUop → CE → Maybe ℕ
  -- (both operands, then the operation in their common type)
  both : COp → CE → CE → Maybe ℕ

  eval (ELit (+ k) t)    = just (conv t (+ k))
  eval (ELit -[1+ _ ] _) = nothing
  eval (EVar v t)    = just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (var ρ v))))
  eval (ELoad t a)   = eval a >>= λ x → just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (load ρ ℤ.∣ bits t ∣ x))))
  eval (EPAt v aw o _ t) = just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (load ρ ℤ.∣ bits t ∣ (mod2 ℤ.∣ aw ∣ (+ var ρ v ℤ.+ o))))))
  eval (EIx nm aw i sc o _ t) = eval i >>= λ v →
    just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (load ρ ℤ.∣ bits t ∣ (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (tyOf i) v))))))
  eval (EPIx v aw i sc t) = eval i >>= λ x →
    just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (load ρ ℤ.∣ bits t ∣ (mod2 ℤ.∣ aw ∣ (+ var ρ v ℤ.+ sc ℤ.* num (tyOf i) x))))))
  eval (EUnk _ _)    = nothing
  eval (EPVar v t)   = just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ var ρ v)))
  eval (EGlob v t)   = just (cast (prom ib t) t (mod2 ℤ.∣ bits t ∣ (+ (load ρ ℤ.∣ bits t ∣ (addr ρ v)))))
  eval (ECast t a)   = eval a >>= λ x → just (cast (prom ib t) t (cast t (tyOf a) x))
  eval (EBin o a b)  = evalBin o a b
  eval (EUn o a)     = evalUn o a
  eval (ESel c a b)  =
    eval c >>= λ x → if x ≡ᵇ 0
      then (eval b >>= λ y → just (cast (common (tyOf a) (tyOf b)) (tyOf b) y))
      else (eval a >>= λ y → just (cast (common (tyOf a) (tyOf b)) (tyOf a) y))

  -- (&& and ||: the right operand only where the left does not decide)
  evalBin CLAnd a b = eval a >>= λ x → if x ≡ᵇ 0 then just 0 else (eval b >>= λ y → just (truth (not (y ≡ᵇ 0))))
  evalBin CLOr  a b = eval a >>= λ x → if x ≡ᵇ 0 then (eval b >>= λ y → just (truth (not (y ≡ᵇ 0)))) else just 1
  evalBin CShl  a b = eval a >>= λ x → eval b >>= λ y → shiftL (tyOf a) (num (tyOf a) x) (num (tyOf b) y)
  evalBin CShr  a b = eval a >>= λ x → eval b >>= λ y → shiftR (tyOf a) (num (tyOf a) x) (num (tyOf b) y)
  evalBin CAdd  a b = both CAdd a b
  evalBin CSub  a b = both CSub a b
  evalBin CMul  a b = both CMul a b
  evalBin CDiv  a b = both CDiv a b
  evalBin CMod  a b = both CMod a b
  evalBin CAnd  a b = both CAnd a b
  evalBin COr   a b = both COr a b
  evalBin CXor  a b = both CXor a b
  evalBin CLt   a b = both CLt a b
  evalBin CLe   a b = both CLe a b
  evalBin CGt   a b = both CGt a b
  evalBin CGe   a b = both CGe a b
  evalBin CEq   a b = both CEq a b
  evalBin CNe   a b = both CNe a b
  evalBin (CShv k n) a b =
    eval a >>= λ x → eval b >>= λ y →
      just (mod2 ℤ.∣ n ∣ (+ shvOf k ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x) (cast (Ty false (+ 64)) (tyOf b) y)))
  evalBin (CMulHi s n) a b =
    eval a >>= λ x → eval b >>= λ y →
      just ((if s then smulhi else umulhi) ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x) (cast (Ty false (+ 64)) (tyOf b) y))

  evalBin CUdz a b =
    eval a >>= λ x → eval b >>= λ y → just (udz (cast (Ty false (+ 32)) (tyOf a) x) (cast (Ty false (+ 32)) (tyOf b) y))
  evalBin CSdz a b =
    eval a >>= λ x → eval b >>= λ y → just (sdz (cast (Ty false (+ 32)) (tyOf a) x) (cast (Ty false (+ 32)) (tyOf b) y))

  both o a b =
    eval a >>= λ x → eval b >>= λ y →
      arith o (common (tyOf a) (tyOf b))
        (num (common (tyOf a) (tyOf b)) (cast (common (tyOf a) (tyOf b)) (tyOf a) x))
        (num (common (tyOf a) (tyOf b)) (cast (common (tyOf a) (tyOf b)) (tyOf b) y))

  evalUn CNeg a = eval a >>= λ x → result (tyOf a) (ℤ.- num (tyOf a) x)
  evalUn CInv a = eval a >>= λ x → just (inv ℤ.∣ bits (tyOf a) ∣ x)
  evalUn CNot a = eval a >>= λ x → just (truth (x ≡ᵇ 0))
  evalUn (CClz n) a = eval a >>= λ x → just (clz ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x))
  evalUn (CCtz n) a = eval a >>= λ x → just (ctz ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x))
  evalUn (CPop n) a = eval a >>= λ x → just (popcnt ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x))
  evalUn (CSat n) a = eval a >>= λ x → just (sat32 ℤ.∣ n ∣ (cast (Ty false (+ 64)) (tyOf a) x))

  -- The address a pointer expression gives (addresses of aw bits): the
  -- variable's; some elements on from it; a number converted (as the
  -- implementations do, in a flat memory: its pattern).
  evalP : PE → Maybe ℕ
  evalP (PVar q)          = just (var ρ q)
  evalP (PStep q aw j sz) = just (mod2 ℤ.∣ aw ∣ (+ var ρ q ℤ.+ j ℤ.* sz))
  evalP (PCast _ aw e)    = eval e >>= λ x → just (mod2 ℤ.∣ aw ∣ (num (tyOf e) x))

-- The model: C11's rules.
module Sem (ib : ℕ) (ρ : CEnv) = SemWith ib ρ false
