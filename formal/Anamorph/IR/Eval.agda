-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Expr, whose COMPILE pragmas --safe
-- refuses; formal/check.sh refuses what --safe would instead.)
--
-- What an expression means: core/Disasm/IR/Typed/Eval.hs (`evalT`), a case
-- of it for each case here, over the words of Anamorph.Word. The machine
-- (registers, memory, and the float operations, which Disasm.IR.Float
-- computes with the host's IEEE arithmetic) is a parameter: the rules of
-- the simplifier keep the value whatever it is.
--
-- Two cases differ from Eval.hs outside the words only: `popCount x` there
-- counts every set bit of the integer, `popcnt w` the low w; and Eval.hs's
-- `signed` reduces x mod 2^w first. Every operand is a word
-- (Anamorph.IR.Range), so the two agree on every typed expression.
module Anamorph.IR.Eval where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; upTo; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≡ᵇ_; _<_)
open import Data.Nat.DivMod using (_/_)
open import Data.Char.Base using (Char)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word

-- ---------------------------------------------------------------------------
-- The machine

-- What Eval.hs reads from its state `St`, and Disasm.IR.Float. Register and
-- memory contents are integers there too, reduced where they are read.
-- The float operations give w-bit patterns: their range is part of what
-- the machine promises.
record Machine : Set where
  field
    reg     : List Char → ℤ          -- by name (agda2hs: String = List Char)
    byte    : ℕ → ℤ
    -- a memory cell's bits less one: the ISA's address unit (8 bits but
    -- on the word-addressed C28x, 16); a cell at each address
    cellP   : ℕ
    fpArith : FpOp → ℕ → ℕ → ℕ → Maybe ℕ
    fpRel   : FpRel → ℕ → ℕ → ℕ → Maybe Bool
    fpFun   : FpFun → ℕ → Maybe ℕ
    fpArith-< : ∀ {o w x y r} → fpArith o w x y ≡ just r → r < 2 ^ w
    fpFun-<   : ∀ {o x r} → fpFun o x ≡ just r → r < 2 ^ 64

module Meaning (M : Machine) where
  open Machine M

  bool : Bool → ℕ
  bool true  = 1
  bool false = 0

  nonzero : ℕ → Bool
  nonzero x = not (x ≡ᵇ 0)

  -- A w-bit load at x: w/c cells of c bits (at least one), little-endian, each at an
  -- address reduced to 64 bits.
  load : ℕ → ℕ → ℤ
  load w x = foldr (λ i s → byte (mod2 64 (+ x ℤ.+ + i)) ℤ.* + (2 ^ (suc cellP ℕ.* i)) ℤ.+ s)
                   (+ 0) (upTo (ℕ._⊔_ 1 (w / suc cellP)))

  binOp : BinOp → ℕ → ℕ → ℕ → Maybe ℕ
  binOp Add    w x y = just (add w x y)
  binOp Sub    w x y = just (sub w x y)
  binOp Mul    w x y = just (mul w x y)
  binOp And    w x y = just (and w x y)
  binOp Or     w x y = just (or w x y)
  binOp Xor    w x y = just (xor w x y)
  binOp UDiv   w x y = udiv w x y
  binOp UMod   w x y = umod w x y
  binOp SDiv   w x y = sdiv w x y
  binOp SMod   w x y = smod w x y
  binOp UMulHi w x y = just (umulhi w x y)
  binOp SMulHi w x y = just (smulhi w x y)
  binOp (Fp o) w x y = fpArith o w x y

  shOp : ShOp → ℕ → ℕ → ℕ → ℕ
  shOp Shl = shl
  shOp Shr = shr
  shOp Sar = sar

  relOp : RelOp → ℕ → ℕ → ℕ → Maybe Bool
  relOp Eq       w x y = just (x ≡ᵇ y)
  relOp Ne       w x y = just (not (x ≡ᵇ y))
  relOp Lt       w x y = just (slt w x y)
  relOp Gt       w x y = just (slt w y x)
  relOp Le       w x y = just (sle w x y)
  relOp Ge       w x y = just (sle w y x)
  relOp ULt      w x y = just (ult x y)
  relOp UGt      w x y = just (ult y x)
  relOp ULe      w x y = just (ule x y)
  relOp UGe      w x y = just (ule y x)
  relOp (FpIs o) w x y = fpRel o w x y

  unOp : UnOp → ℕ → ℕ → Maybe ℕ
  unOp Neg      w x = just (neg w x)
  unOp Inv      w x = just (inv w x)
  unOp Popcnt   w x = just (popcnt w x)
  unOp Ctz      w x = just (ctz w x)
  unOp Clz      w x = just (clz w x)
  unOp Sat32    w x = just (sat32 w x)
  unOp (FpTo o) w x = if w ≡ᵇ 64 then fpFun o x else nothing

  eval : Expr → Maybe ℕ
  eval (Const w k)   = just (mod2 (bits w) k)
  eval (RegE r)      = just (mod2 (bits (regW r)) (reg (regName r)))
  eval (MemE w a)    = map (λ x → mod2 (bits w) (load (bits w) x)) (eval a)
  eval (Bin o a b)   = eval a >>= λ x → eval b >>= λ y → binOp o (bits (widthOf a)) x y
  eval (Shift o a c) = eval a >>= λ x → map (shOp o (bits (widthOf a)) x) (eval c)
  eval (Rel o a b)   = eval a >>= λ x → eval b >>= λ y →
                         map bool (relOp o (bits (widthOf a)) x y)
  eval (Logic LAnd a b) = eval a >>= λ x →
                            if nonzero x then map (λ y → bool (nonzero y)) (eval b) else just 0
  eval (Logic LOr a b)  = eval a >>= λ x →
                            if nonzero x then just 1 else map (λ y → bool (nonzero y)) (eval b)
  eval (Not a)       = map (λ x → bool (x ≡ᵇ 0)) (eval a)
  eval (Un o a)      = eval a >>= unOp o (bits (widthOf a))
  eval (ZExt w a)    = eval a
  eval (SExt w a)    = map (sext (bits (widthOf a)) (bits w)) (eval a)
  eval (Trunc w a)   = map (trunc (bits (widthOf a)) (bits w)) (eval a)
  eval (Sel c a b)   = eval c >>= λ v → if nonzero v then eval a else eval b
  eval (Unk _ _)     = nothing
