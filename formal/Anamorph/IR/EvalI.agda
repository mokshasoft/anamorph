-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The evaluator that runs (plan 0.16, section 2, "fold evaluates"):
-- core/Disasm/IR/Typed/Eval.hs case by case, on Integer, over the
-- primitives of Anamorph.Prim, compiled by agda2hs. The simplifier's `fold`
-- runs it on closed expressions. Anamorph.IR.EvalI.Model proves it gives
-- what the model (Anamorph.IR.Eval) gives, on every typed expression.
--
-- The machine is a record of functions, as the model's: the Haskell builds
-- it from Disasm.IR.Eval's state and Disasm.IR.Float.
module Anamorph.IR.EvalI where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.Prim

-- ---------------------------------------------------------------------------
-- The machine

record MachineI : Set where
  no-eta-equality
  field
    regI     : String → Integer
    byteI    : Integer → Integer
    fpArithI : FpOp → Integer → Integer → Integer → Maybe Integer
    fpRelI   : FpRel → Integer → Integer → Integer → Maybe Bool
    fpFunI   : FpFun → Integer → Maybe Integer
open MachineI public
{-# COMPILE AGDA2HS MachineI #-}

-- ---------------------------------------------------------------------------
-- Maybe, written out (the proofs match on these, not on instances)

mapJ : {a b : Set} → (a → b) → Maybe a → Maybe b
mapJ _ Nothing  = Nothing
mapJ f (Just x) = Just (f x)
{-# COMPILE AGDA2HS mapJ #-}

bindJ : {a b : Set} → Maybe a → (a → Maybe b) → Maybe b
bindJ Nothing  _ = Nothing
bindJ (Just x) k = k x
{-# COMPILE AGDA2HS bindJ #-}

-- ---------------------------------------------------------------------------
-- Words

bitsI : W → Integer
bitsI W1  = 1
bitsI W8  = 8
bitsI W16 = 16
bitsI W32 = 32
bitsI W64 = 64
{-# COMPILE AGDA2HS bitsI #-}

-- | x reduced into [0, 2^n).
mod2I : Integer → Integer → Integer
mod2I n x = modI x (pow2 n)
{-# COMPILE AGDA2HS mod2I #-}

-- A result at a width.
atWidth : Integer → Maybe Integer → Maybe Integer
atWidth _ Nothing  = Nothing
atWidth w (Just z) = Just (mod2I w z)
{-# COMPILE AGDA2HS atWidth #-}

-- The machine with each float result at its width (an arithmetic result
-- at the operation's, a function's at 64 bits).
guardI : MachineI → MachineI
guardI m = record
  { regI     = regI m
  ; byteI    = byteI m
  ; fpArithI = λ o w x y → atWidth w (fpArithI m o w x y)
  ; fpRelI   = fpRelI m
  ; fpFunI   = λ o x → atWidth 64 (fpFunI m o x) }
{-# COMPILE AGDA2HS guardI #-}


-- | v, a word below m = 2^n, read as signed.
signedOf : Integer → Integer → Integer
signedOf m v = if leI (divI m 2) v then subI v m else v
{-# COMPILE AGDA2HS signedOf #-}

-- | The n-bit value x read as signed (Eval.hs's signed: reduced first).
signedI : Integer → Integer → Integer
signedI n x = signedOf (pow2 n) (mod2I n x)
{-# COMPILE AGDA2HS signedI #-}

boolI : Bool → Integer
boolI True  = 1
boolI False = 0
{-# COMPILE AGDA2HS boolI #-}

nonzeroI : Integer → Bool
nonzeroI x = not (eqI x 0)
{-# COMPILE AGDA2HS nonzeroI #-}

-- ---------------------------------------------------------------------------
-- Loads: w/8 bytes (at least one), little-endian, each at an address
-- reduced to 64 bits.

byteIdx : W → List Integer
byteIdx W1  = 0 ∷ []
byteIdx W8  = 0 ∷ []
byteIdx W16 = 0 ∷ 1 ∷ []
byteIdx W32 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
byteIdx W64 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []
{-# COMPILE AGDA2HS byteIdx #-}

loadFrom : MachineI → Integer → List Integer → Integer
loadFrom _ _ []       = 0
loadFrom m x (i ∷ is) = addI (mulI (byteI m (mod2I 64 (addI x i))) (pow2 (mulI 8 i))) (loadFrom m x is)
{-# COMPILE AGDA2HS loadFrom #-}

loadI : MachineI → W → Integer → Integer
loadI m w x = loadFrom m x (byteIdx w)
{-# COMPILE AGDA2HS loadI #-}

-- ---------------------------------------------------------------------------
-- Operators, at width w (in bits)

okI : Integer → Integer → Maybe Integer
okI w x = Just (mod2I w x)
{-# COMPILE AGDA2HS okI #-}

-- | Signed division of p by q (the operands read as signed): by zero, or
-- the most negative value by -1, no value.
sdivOfI : (Integer → Integer → Integer) → Integer → Integer → Integer → Maybe Integer
sdivOfI f w p q =
  if eqI q 0 || (eqI q (negI 1) && eqI p (negI (pow2 (subI w 1)))) then Nothing
  else Just (mod2I w (f p q))
{-# COMPILE AGDA2HS sdivOfI #-}

udivI : (Integer → Integer → Integer) → Integer → Integer → Integer → Maybe Integer
udivI f w x y = if eqI y 0 then Nothing else okI w (f x y)
{-# COMPILE AGDA2HS udivI #-}

binOpI : MachineI → BinOp → Integer → Integer → Integer → Maybe Integer
binOpI _ Add    w x y = okI w (addI x y)
binOpI _ Sub    w x y = okI w (subI x y)
binOpI _ Mul    w x y = okI w (mulI x y)
binOpI _ And    w x y = okI w (andI x y)
binOpI _ Or     w x y = okI w (orI x y)
binOpI _ Xor    w x y = okI w (xorI x y)
binOpI _ UDiv   w x y = udivI quotI w x y
binOpI _ UMod   w x y = udivI remI w x y
binOpI _ SDiv   w x y = sdivOfI quotI w (signedI w x) (signedI w y)
binOpI _ SMod   w x y = sdivOfI remI w (signedI w x) (signedI w y)
binOpI _ UMulHi w x y = okI w (divI (mulI x y) (pow2 w))
binOpI _ SMulHi w x y = okI w (divI (mulI (signedI w x) (signedI w y)) (pow2 w))
binOpI m (Fp o) w x y = fpArithI m o w x y
{-# COMPILE AGDA2HS binOpI #-}

shOpI : ShOp → Integer → Integer → Integer → Integer
shOpI Shl w x k = if leI w k then 0 else mod2I w (mulI x (pow2 k))
shOpI Shr w x k = if leI w k then 0 else divI x (pow2 k)
shOpI Sar w x k = mod2I w (divI (signedI w x) (pow2 (minI k w)))
{-# COMPILE AGDA2HS shOpI #-}

relOpI : MachineI → RelOp → Integer → Integer → Integer → Maybe Bool
relOpI _ Eq       _ x y = Just (eqI x y)
relOpI _ Ne       _ x y = Just (not (eqI x y))
relOpI _ Lt       w x y = Just (ltI (signedI w x) (signedI w y))
relOpI _ Gt       w x y = Just (ltI (signedI w y) (signedI w x))
relOpI _ Le       w x y = Just (leI (signedI w x) (signedI w y))
relOpI _ Ge       w x y = Just (leI (signedI w y) (signedI w x))
relOpI _ ULt      _ x y = Just (ltI x y)
relOpI _ UGt      _ x y = Just (ltI y x)
relOpI _ ULe      _ x y = Just (leI x y)
relOpI _ UGe      _ x y = Just (leI y x)
relOpI m (FpIs o) w x y = fpRelI m o w x y
{-# COMPILE AGDA2HS relOpI #-}

unOpI : MachineI → UnOp → Integer → Integer → Maybe Integer
unOpI _ Neg      w x = Just (mod2I w (negI x))
unOpI _ Inv      w x = Just (mod2I w (subI (negI x) 1))
unOpI _ Popcnt   w x = Just (popcntI w x)
unOpI _ Ctz      w x = Just (ctzI w x)
unOpI _ Clz      w x = Just (clzI w x)
unOpI _ Sat32    w x = Just (mod2I w (maxI (negI 2147483648) (minI 2147483647 (signedI w x))))
unOpI m (FpTo o) w x = if eqI w 64 then fpFunI m o x else Nothing
{-# COMPILE AGDA2HS unOpI #-}

-- ---------------------------------------------------------------------------
-- The evaluator

-- (The second operand of LAnd and LOr, given the first's value.)
andThen orElse : Integer → Maybe Integer → Maybe Integer
andThen x mb = if nonzeroI x then mapJ (λ y → boolI (nonzeroI y)) mb else Just 0
orElse  x mb = if nonzeroI x then Just 1 else mapJ (λ y → boolI (nonzeroI y)) mb
{-# COMPILE AGDA2HS andThen #-}
{-# COMPILE AGDA2HS orElse #-}

choose : Integer → Maybe Integer → Maybe Integer → Maybe Integer
choose v ma mb = if nonzeroI v then ma else mb
{-# COMPILE AGDA2HS choose #-}

evalI : MachineI → Expr → Maybe Integer
evalI _ (Const w k)      = Just (mod2I (bitsI w) k)
evalI m (RegE r)         = Just (mod2I (bitsI (regW r)) (regI m (regName r)))
evalI m (MemE w a)       = mapJ (λ x → mod2I (bitsI w) (loadI m w x)) (evalI m a)
evalI m (Bin o a b)      = bindJ (evalI m a) (λ x → bindJ (evalI m b) (λ y → binOpI m o (bitsI (widthOf a)) x y))
evalI m (Shift o a c)    = bindJ (evalI m a) (λ x → mapJ (shOpI o (bitsI (widthOf a)) x) (evalI m c))
evalI m (Rel o a b)      = bindJ (evalI m a) (λ x → bindJ (evalI m b) (λ y →
                             mapJ boolI (relOpI m o (bitsI (widthOf a)) x y)))
evalI m (Logic LAnd a b) = bindJ (evalI m a) (λ x → andThen x (evalI m b))
evalI m (Logic LOr a b)  = bindJ (evalI m a) (λ x → orElse x (evalI m b))
evalI m (Not a)          = mapJ (λ x → boolI (eqI x 0)) (evalI m a)
evalI m (Un o a)         = bindJ (evalI m a) (unOpI m o (bitsI (widthOf a)))
evalI m (ZExt _ a)       = evalI m a
evalI m (SExt w a)       = mapJ (λ x → mod2I (bitsI w) (signedI (bitsI (widthOf a)) x)) (evalI m a)
evalI m (Trunc w a)      = mapJ (mod2I (bitsI w)) (evalI m a)
evalI m (Sel c a b)      = bindJ (evalI m c) (λ v → choose v (evalI m a) (evalI m b))
evalI _ (Unk _ _)        = Nothing
{-# COMPILE AGDA2HS evalI #-}
