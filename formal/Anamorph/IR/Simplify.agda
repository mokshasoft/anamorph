-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The simplifier of typed expressions (core/Disasm/IR/Typed/Simplify.hs),
-- rule for rule, compiled by agda2hs.
--
-- Each rule of Simplify.hs is a function here that either rewrites or
-- gives `next`, the result of the rules after it: a Haskell case with
-- guards, which falls through to the next alternative when a guard fails,
-- is a chain of them, in the same order. So each rule is proved on its own:
-- if `next` is right, so is what the rule gives.
--
-- What differs from Simplify.hs:
--  * Fuel. bin re-associates (bin Or (bin Or x y) k) and calls itself on
--    terms no smaller, and notE and logicE call each other; Agda wants to
--    see them stop. They take fuel, a depth of nested calls (`deep`, 1024,
--    far above any seen); with none left a node is built as it is, which
--    is sound: only how much is simplified could differ.
--  * The machine. fold evaluates closed nodes with Anamorph.IR.EvalI, whose
--    float operations are a parameter (Simplify.hs takes Disasm.IR.Float's).
--  * Widths are values (the spike's choice): where Simplify.hs compares
--    type-level widths (testEquality), this compares them with eqW.
module Anamorph.IR.Simplify where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal
open import Anamorph.IR.EvalI
open import Anamorph.Prim

-- ---------------------------------------------------------------------------
-- Fuel

data Fuel : Set where
  Done : Fuel
  More : Fuel → Fuel
{-# COMPILE AGDA2HS Fuel #-}

dbl : Fuel → Fuel
dbl Done     = Done
dbl (More f) = More (More (dbl f))
{-# COMPILE AGDA2HS dbl #-}

-- | 1024 nested calls.
deep : Fuel
deep = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (More Done))))))))))
{-# COMPILE AGDA2HS deep #-}

-- ---------------------------------------------------------------------------
-- Small things

orElseM : Maybe Expr → Expr → Expr
orElseM (Just e) _ = e
orElseM Nothing  d = d
{-# COMPILE AGDA2HS orElseM #-}

-- | A constant of width w, reduced (Typed.hs's cnst).
cnst : W → Integer → Expr
cnst w k = Const w (mod2I (bitsI w) k)
{-# COMPILE AGDA2HS cnst #-}

-- | A constant at the width of an expression.
kOf : Expr → Integer → Expr
kOf e k = cnst (widthOf e) k
{-# COMPILE AGDA2HS kOf #-}

onesW : W → Integer
onesW w = subI (pow2 (bitsI w)) 1
{-# COMPILE AGDA2HS onesW #-}

ones : Expr → Integer
ones e = onesW (widthOf e)
{-# COMPILE AGDA2HS ones #-}

-- | The constant k.
isK : Integer → Expr → Bool
isK k (Const _ v) = eqI v k
isK _ _           = False
{-# COMPILE AGDA2HS isK #-}

isConst : Expr → Bool
isConst (Const _ _) = True
isConst _           = False
{-# COMPILE AGDA2HS isConst #-}

-- | No register, memory or unknown inside.
closed : Expr → Bool
closed (Const _ _)   = True
closed (RegE _)      = False
closed (MemE _ _)    = False
closed (Unk _ _)     = False
closed (Bin _ a b)   = closed a && closed b
closed (Shift _ a c) = closed a && closed c
closed (Rel _ a b)   = closed a && closed b
closed (Logic _ a b) = closed a && closed b
closed (Not a)       = closed a
closed (Un _ a)      = closed a
closed (ZExt _ a)    = closed a
closed (SExt _ a)    = closed a
closed (Trunc _ a)   = closed a
closed (Sel c a b)   = closed c && closed a && closed b
{-# COMPILE AGDA2HS closed #-}

-- | Evaluates to the same value every time: no memory read, nothing unknown.
stable : Expr → Bool
stable (Const _ _)   = True
stable (RegE _)      = True
stable (MemE _ _)    = False
stable (Unk _ _)     = False
stable (Bin _ a b)   = stable a && stable b
stable (Shift _ a c) = stable a && stable c
stable (Rel _ a b)   = stable a && stable b
stable (Logic _ a b) = stable a && stable b
stable (Not a)       = stable a
stable (Un _ a)      = stable a
stable (ZExt _ a)    = stable a
stable (SExt _ a)    = stable a
stable (Trunc _ a)   = stable a
stable (Sel c a b)   = stable c && stable a && stable b
{-# COMPILE AGDA2HS stable #-}

-- | A node whose operands are all constants becomes its value.
foldWith : Expr → Maybe Integer → Expr
foldWith e (Just v) = Const (widthOf e) v
foldWith e Nothing  = e
{-# COMPILE AGDA2HS foldWith #-}

fold : MachineI → Expr → Expr
fold m e = if closed e && not (isConst e) then foldWith e (evalI m e) else e
{-# COMPILE AGDA2HS fold #-}

-- ---------------------------------------------------------------------------
-- Widths

zextTo sextTo truncTo : W → Expr → Maybe Expr
zextTo v e = if eqW (widthOf e) v then Just e else if ltW (widthOf e) v then Just (ZExt v e) else Nothing
sextTo v e = if eqW (widthOf e) v then Just e else if ltW (widthOf e) v then Just (SExt v e) else Nothing
truncTo v e = if eqW (widthOf e) v then Just e else if ltW v (widthOf e) then Just (Trunc v e) else Nothing
{-# COMPILE AGDA2HS zextTo #-}
{-# COMPILE AGDA2HS sextTo #-}
{-# COMPILE AGDA2HS truncTo #-}

-- (Widths are totally ordered: the last fallback is never taken.)
resize sresize : W → Expr → Expr
resize v e = orElseM (zextTo v e) (orElseM (truncTo v e) e)
sresize v e = orElseM (sextTo v e) (orElseM (truncTo v e) e)
{-# COMPILE AGDA2HS resize #-}
{-# COMPILE AGDA2HS sresize #-}

-- ---------------------------------------------------------------------------
-- Bounds on the value

-- (Of a shift by k, given the operand's bound.)
bbShr : Integer → Integer → Integer
bbShr b k = maxI 0 (subI b (minI 64 k))
{-# COMPILE AGDA2HS bbShr #-}

bbShl : W → Integer → Integer → Integer
bbShl w b k = minI (bitsI w) (addI b (minI 64 k))
{-# COMPILE AGDA2HS bbShl #-}

-- | An upper bound on the number of significant bits: the value is below
-- 2^(bitsBound e).
bitsBound : Expr → Integer
bitsBound (Const _ k)               = bitLenI k
bitsBound (ZExt _ a)                = bitsBound a
bitsBound (Bin And a b)             = minI (bitsBound a) (bitsBound b)
bitsBound (Bin Or a b)              = maxI (bitsBound a) (bitsBound b)
bitsBound (Bin Xor a b)             = maxI (bitsBound a) (bitsBound b)
bitsBound (Bin UDiv a _)            = bitsBound a
bitsBound (Bin UMod a b)            = minI (bitsBound a) (bitsBound b)
bitsBound (Shift Shr a (Const _ k)) = bbShr (bitsBound a) k
bitsBound (Shift Shl a (Const _ k)) = bbShl (widthOf a) (bitsBound a) k
bitsBound e                         = bitsI (widthOf e)
{-# COMPILE AGDA2HS bitsBound #-}

-- | The bits that can be set: the value never has another one.
mayBits : Expr → Integer
mayBits (Const _ k)               = k
mayBits (ZExt _ a)                = mayBits a
mayBits (Bin And a b)             = andI (mayBits a) (mayBits b)
mayBits (Bin Or a b)              = orI (mayBits a) (mayBits b)
mayBits (Bin Xor a b)             = orI (mayBits a) (mayBits b)
mayBits (Shift Shr a (Const _ k)) =
  if ltI k 64 then divI (mayBits a) (pow2 k) else subI (pow2 (bbShr (bitsBound a) k)) 1
mayBits (Shift Shl a (Const _ k)) =
  if ltI k 64 then andI (mulI (mayBits a) (pow2 k)) (ones a) else subI (pow2 (bbShl (widthOf a) (bitsBound a) k)) 1
mayBits e                         = subI (pow2 (bitsBound e)) 1
{-# COMPILE AGDA2HS mayBits #-}

-- | x * c, also written as a shift.
multiple : Expr → Maybe (Expr × Integer)
multiple (Bin Mul x (Const _ c))   = Just (x , c)
multiple (Shift Shl x (Const _ k)) = if ltI k 16 then Just (x , pow2 k) else Nothing
multiple _                         = Nothing
{-# COMPILE AGDA2HS multiple #-}

isMask : Expr → Bool
isMask (Const w k) = eqI k 0 || eqI k (onesW w)
isMask _             = False
{-# COMPILE AGDA2HS isMask #-}

-- ---------------------------------------------------------------------------
-- Conditions

opposite : RelOp → Maybe RelOp
opposite Eq  = Just Ne
opposite Ne  = Just Eq
opposite Lt  = Just Ge
opposite Ge  = Just Lt
opposite Gt  = Just Le
opposite Le  = Just Gt
opposite ULt = Just UGe
opposite UGe = Just ULt
opposite UGt = Just ULe
opposite ULe = Just UGt
opposite _   = Nothing
{-# COMPILE AGDA2HS opposite #-}

float : Expr → Bool
float (Rel (FpIs _) _ _) = True
float (Not x)            = float x
float (Logic _ x y)      = float x && float y
float _                  = False
{-# COMPILE AGDA2HS float #-}

isRel : Expr → Bool
isRel (Rel _ _ _)       = True
isRel (Not (Rel _ _ _)) = True
isRel (Logic _ x y)     = (float x || float y) && isRel x && isRel y
isRel _                 = False
{-# COMPILE AGDA2HS isRel #-}

-- | Whether e says only that operands of a comparison of floats are no
-- NaNs (x == x), each operand one `operand` accepts.
only : (Expr → Bool) → Expr → Bool
only operand (Rel (FpIs FEq) x x') = eqE x x' && operand x
only operand (Logic LAnd a b)      = only operand a && only operand b
only _       _                     = False
{-# COMPILE AGDA2HS only #-}

-- | A width a float has.
floatW : W → Bool
floatW W32 = True
floatW W64 = True
floatW _   = False
{-# COMPILE AGDA2HS floatW #-}

-- (Of operands of width w: division by zero has no value, nor a float
-- operation whose result is a NaN; a comparison of floats has one at the
-- widths of floats.)
totalOp : BinOp → W → Bool
totalOp UDiv   _ = False
totalOp UMod   _ = False
totalOp SDiv   _ = False
totalOp SMod   _ = False
totalOp (Fp _) _ = False
totalOp _      _ = True
{-# COMPILE AGDA2HS totalOp #-}

totalRel : RelOp → W → Bool
totalRel (FpIs _) w = floatW w
totalRel _        _ = True
{-# COMPILE AGDA2HS totalRel #-}

totalUn : UnOp → W → Bool
totalUn (FpTo _) _ = False
totalUn _        _ = True
{-# COMPILE AGDA2HS totalUn #-}

-- | Has a value wherever its registers and memory do: no hole, no
-- division, no float operation but a comparison.
total : Expr → Bool
total (Const _ _)   = True
total (RegE _)      = True
total (MemE _ a)    = total a
total (Unk _ _)     = False
total (Bin o a b)   = totalOp o (widthOf a) && total a && total b
total (Shift _ a c) = total a && total c
total (Rel o a b)   = totalRel o (widthOf a) && total a && total b
total (Logic _ a b) = total a && total b
total (Not a)       = total a
total (Un o a)      = totalUn o (widthOf a) && total a
total (ZExt _ a)    = total a
total (SExt _ a)    = total a
total (Trunc _ a)   = total a
total (Sel c a b)   = total c && total a && total b
{-# COMPILE AGDA2HS total #-}

-- (The operands of the comparison are total: where a NaN stops the checks
-- early, the original reads no further, and the comparison reads both; one
-- with no value would make the whole have none. Found proving the rule.)
numbers : Expr → Expr → Bool
numbers p (Rel (FpIs _) u v) = stable u && stable v && total u && total v && only (λ x → eqE x u || eqE x v) p
numbers _ _                  = False
{-# COMPILE AGDA2HS numbers #-}

-- (The rules that call nothing.)

mapRel : Maybe RelOp → Expr → Expr → Maybe Expr
mapRel (Just o) x y = Just (Rel o x y)
mapRel Nothing  _ _ = Nothing
{-# COMPILE AGDA2HS mapRel #-}

rZeroR rZeroL rOneR rOneL rMulZeroR rMulZeroL : Expr → Expr → Expr → Expr
rZeroR x b next = if isK 0 b then x else next
rZeroL a y next = if isK 0 a then y else next
rOneR x b next = if isK 1 b then x else next
rOneL a y next = if isK 1 a then y else next
rMulZeroR x b next = if isK 0 b && stable x then kOf x 0 else next
rMulZeroL a y next = if isK 0 a && stable y then kOf y 0 else next
{-# COMPILE AGDA2HS rZeroR #-}
{-# COMPILE AGDA2HS rZeroL #-}
{-# COMPILE AGDA2HS rOneR #-}
{-# COMPILE AGDA2HS rOneL #-}
{-# COMPILE AGDA2HS rMulZeroR #-}
{-# COMPILE AGDA2HS rMulZeroL #-}

rMulMulR rMulMulL : Expr → Expr → Expr → Expr
rMulMulR (Bin Mul x (Const _ c)) (Const _ k) _ = Bin Mul x (kOf x (mulI c k))
rMulMulR _                       _           next = next
rMulMulL (Const _ k) (Bin Mul x (Const _ c)) _ = Bin Mul x (kOf x (mulI c k))
rMulMulL _           _                       next = next
{-# COMPILE AGDA2HS rMulMulR #-}
{-# COMPILE AGDA2HS rMulMulL #-}

-- (And, x, Const q) | q == ones x: all of x.
rAllOnes : Expr → Expr → Expr → Expr
rAllOnes x (Const _ q) next = if eqI q (ones x) then x else next
rAllOnes _ _           next = next
{-# COMPILE AGDA2HS rAllOnes #-}

-- (And, x, Const q): a mask that keeps every bit x can have, or none.
rMask : Expr → Expr → Expr → Expr
rMask x (Const _ q) next =
  if eqI (andI (mayBits x) q) (mayBits x) then x
  else if eqI (andI (mayBits x) q) 0 && stable x then kOf x 0
  else next
rMask _ _ next = next
{-# COMPILE AGDA2HS rMask #-}

-- x - x, x & x, x | x, x ^ x (test al, al).
rSubSelf rSelf rXorSelf : Expr → Expr → Expr → Expr
rSubSelf x y next = if eqE x y && stable x then kOf x 0 else next
rSelf x y next = if eqE x y && stable x then x else next
rXorSelf x y next = if eqE x y && stable x then kOf x 0 else next
{-# COMPILE AGDA2HS rSubSelf #-}
{-# COMPILE AGDA2HS rSelf #-}
{-# COMPILE AGDA2HS rXorSelf #-}

-- Compiler idioms, exact at w bits: x - (x / k) * k  is  x % k.
rUModL rUModR rSModL rSModR : Expr → Expr → Expr → Expr
rUModL x (Bin Mul (Const _ k) (Bin UDiv x' (Const _ k'))) next =
  if eqE x x' && eqI k k' then Bin UMod x (kOf x k) else next
rUModL _ _ next = next
rUModR x (Bin Mul (Bin UDiv x' (Const _ k')) (Const _ k)) next =
  if eqE x x' && eqI k k' then Bin UMod x (kOf x k) else next
rUModR _ _ next = next
rSModL x (Bin Mul (Const _ k) (Bin SDiv x' (Const _ k'))) next =
  if eqE x x' && eqI k k' then Bin SMod x (kOf x k) else next
rSModL _ _ next = next
rSModR x (Bin Mul (Bin SDiv x' (Const _ k')) (Const _ k)) next =
  if eqE x x' && eqI k k' then Bin SMod x (kOf x k) else next
rSModR _ _ next = next
{-# COMPILE AGDA2HS rUModL #-}
{-# COMPILE AGDA2HS rUModR #-}
{-# COMPILE AGDA2HS rSModL #-}
{-# COMPILE AGDA2HS rSModR #-}

-- Conditions joined with a constant.
lAndK0 lAndK lAndK1 lOrK0 lOrK lOrK0R : Expr → Expr → Expr → Expr
lAndK0 a _ next = if isK 0 a then cnst W1 0 else next
lAndK a y next = if isConst a then y else next
lAndK1 x b next = if isK 1 b then x else next
lOrK0 a y next = if isK 0 a then y else next
lOrK a _ next = if isConst a then cnst W1 1 else next
lOrK0R x b next = if isK 0 b then x else next
{-# COMPILE AGDA2HS lAndK0 #-}
{-# COMPILE AGDA2HS lAndK #-}
{-# COMPILE AGDA2HS lAndK1 #-}
{-# COMPILE AGDA2HS lOrK0 #-}
{-# COMPILE AGDA2HS lOrK #-}
{-# COMPILE AGDA2HS lOrK0R #-}

-- What is said of two floats says that neither is a NaN.
lAndNums : Expr → Expr → Expr → Expr
lAndNums p q next = if numbers p q then q else if numbers q p then p else next
{-# COMPILE AGDA2HS lAndNums #-}

-- x < y || x == y  is  x <= y; x >= y && x != y  is  x > y.
lOrRel lAndRel : Expr → Expr → Expr → Expr
lOrRel (Rel ULt x y) (Rel Eq x' y') next =
  if eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')
  then Rel ULe x y else next
lOrRel _ _ next = next
lAndRel (Rel UGe x y) (Rel Ne x' y') next =
  if eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')
  then Rel UGt x y else next
lAndRel _ _ next = next
{-# COMPILE AGDA2HS lOrRel #-}
{-# COMPILE AGDA2HS lAndRel #-}

-- ---------------------------------------------------------------------------
-- The rules, and what calls itself
--
-- Each rule's last argument is what the rules after it give.

mutual
  -- | Two operands of one width, both simplified already.
  bin : Fuel → BinOp → Expr → Expr → Expr
  bin Done     o   a b = Bin o a b
  bin (More f) Add a b = binAdd f a b
  bin (More f) Sub a b = binSub f a b
  bin (More f) Mul a b = binMul f a b
  bin (More f) And a b = binAnd f a b
  bin (More f) Or  a b = binOr f a b
  bin (More f) Xor a b = binXor f a b
  bin (More _) o   a b = Bin o a b

  binAdd binSub binMul binAnd binOr binXor : Fuel → Expr → Expr → Expr
  binAdd f a b =
    rZeroR a b (rZeroL a b (rAddConst f a b (rAddAdd f a b (rAddSub f a b
      (rAddShl f a b (rAddMul f a b (Bin Add a b)))))))
  binSub f a b =
    rZeroR a b (rSubAdd f a b (rSubSub f a b (rSubSelf a b
      (rUModL a b (rUModR a b (rSModL a b (rSModR a b
      (rSubShl f a b (Bin Sub a b)))))))))
  binMul _ a b =
    rOneR a b (rOneL a b (rMulZeroR a b (rMulZeroL a b
      (rMulMulR a b (rMulMulL a b (Bin Mul a b))))))
  binAnd f a b =
    rAllOnes a b (rAndAnd f a b (rMask a b (rAndOr f a b (rAndOrK f a b
      (rAndAssocL f a b (rAndAssocR f a b (rAndSelL f a b (rAndSelR f a b
      (rSelf a b (Bin And a b))))))))))
  binOr f a b =
    rZeroR a b (rZeroL a b (rOrAnds f a b (rOrOrK f a b (rOrAssocL f a b
      (rOrAssocR f a b (rOrSels f a b (rOrSelsR f a b (rSelf a b (Bin Or a b)))))))))
  binXor _ a b =
    rZeroR a b (rZeroL a b (rXorSelf a b (Bin Xor a b)))

  -- (Add, Const p, y) | not (closed y): the constant goes last.
  rAddConst : Fuel → Expr → Expr → Expr → Expr
  rAddConst f (Const _ p) y next = if not (closed y) then bin f Add y (kOf y p) else next
  rAddConst _ _           _ next = next

  rAddAdd rAddSub rSubAdd rSubSub : Fuel → Expr → Expr → Expr → Expr
  rAddAdd f (Bin Add x (Const _ p)) (Const _ q) _ = bin f Add x (kOf x (addI p q))
  rAddAdd _ _                       _           next = next
  rAddSub f (Bin Sub x (Const _ p)) (Const _ q) _ = bin f Add x (kOf x (subI q p))
  rAddSub _ _                       _           next = next
  rSubAdd f (Bin Add x (Const _ p)) (Const _ q) _ = bin f Add x (kOf x (subI p q))
  rSubAdd _ _                       _           next = next
  rSubSub f (Bin Sub x (Const _ p)) (Const _ q) _ = bin f Sub x (kOf x (addI p q))
  rSubSub _ _                       _           next = next

  -- x + (x << k), x * c + x * c', (x << k) - x: multiplications.
  rAddShl : Fuel → Expr → Expr → Expr → Expr
  rAddShl f x (Shift Shl x' (Const _ k)) next =
    if eqE x x' && ltI 0 k && ltI k 16 then bin f Mul x (kOf x (addI (pow2 k) 1)) else next
  rAddShl _ _ _ next = next

  rAddMul : Fuel → Expr → Expr → Expr → Expr
  rAddMul f a b next = rAddMulOf f (multiple a) (multiple b) next

  rAddMulOf : Fuel → Maybe (Expr × Integer) → Maybe (Expr × Integer) → Expr → Expr
  rAddMulOf f (Just (x , c)) (Just (x' , c')) next = if eqE x x' then bin f Mul x (kOf x (addI c c')) else next
  rAddMulOf _ _              _                next = next

  rSubShl : Fuel → Expr → Expr → Expr → Expr
  rSubShl f (Shift Shl x (Const _ k)) x' next =
    if eqE x x' && ltI 0 k && ltI k 16 then bin f Mul x (kOf x (subI (pow2 k) 1)) else next
  rSubShl _ _ _ next = next

  -- Masks.
  rAndAnd : Fuel → Expr → Expr → Expr → Expr
  rAndAnd f (Bin And x (Const _ p)) (Const _ q) _ = bin f And x (kOf x (andI p q))
  rAndAnd _ _                       _           next = next

  -- A register written in halves, (x & 0xffff0000) | (y & 0xffff): a mask
  -- takes one side away.
  rAndOr : Fuel → Expr → Expr → Expr → Expr
  rAndOr f (Bin Or x y) (Const _ q) next =
    if eqI (andI (mayBits x) q) 0 && stable x then bin f And y (kOf y q)
    else if eqI (andI (mayBits y) q) 0 && stable y then bin f And x (kOf x q)
    else next
  rAndOr _ _ _ next = next

  rAndOrK : Fuel → Expr → Expr → Expr → Expr
  rAndOrK f (Bin Or x (Const _ p)) (Const _ q) _ = bin f Or (bin f And x (kOf x q)) (kOf x (andI p q))
  rAndOrK _ _                      _           next = next

  rOrAnds : Fuel → Expr → Expr → Expr → Expr
  rOrAnds f (Bin And x (Const _ p)) (Bin And x' (Const _ q)) next =
    if eqE x x' && stable x then bin f And x (kOf x (orI p q)) else next
  rOrAnds _ _ _ next = next

  rOrOrK : Fuel → Expr → Expr → Expr → Expr
  rOrOrK f (Bin Or x (Const _ p)) (Const _ q) _ = bin f Or x (kOf x (orI p q))
  rOrOrK _ _                      _           next = next

  rOrAssocL rOrAssocR rAndAssocL rAndAssocR : Fuel → Expr → Expr → Expr → Expr
  rOrAssocL f (Bin Or x (Const _ p)) y _ = bin f Or (bin f Or x y) (kOf x p)
  rOrAssocL _ _                      _ next = next
  rOrAssocR f x (Bin Or y (Const _ p)) _ = bin f Or (bin f Or x y) (kOf x p)
  rOrAssocR _ _ _                      next = next
  rAndAssocL f (Bin And x (Const _ p)) y _ = bin f And (bin f And x y) (kOf x p)
  rAndAssocL _ _                       _ next = next
  rAndAssocR f x (Bin And y (Const _ p)) _ = bin f And (bin f And x y) (kOf x p)
  rAndAssocR _ _ _                       next = next

  -- A comparison made a mask, to choose with.
  rAndSelL rAndSelR : Fuel → Expr → Expr → Expr → Expr
  rAndSelL f (Sel c p q) x next =
    if isMask p && isMask q && stable x then sel f c (bin f And x p) (bin f And x q) else next
  rAndSelL _ _ _ next = next
  rAndSelR f x (Sel c p q) next =
    if isMask p && isMask q && stable x then sel f c (bin f And x p) (bin f And x q) else next
  rAndSelR _ _ _ next = next

  rOrSels rOrSelsR : Fuel → Expr → Expr → Expr → Expr
  rOrSels f (Sel c x z) (Sel c' z' y) next =
    if isK 0 z && isK 0 z' && eqE c c' && stable c then sel f c x y else next
  rOrSels _ _ _ next = next
  rOrSelsR f (Sel c z y) (Sel c' x z') next =
    if isK 0 z && isK 0 z' && eqE c c' && stable c then sel f c x y else next
  rOrSelsR _ _ _ next = next

  -- | Choose a or b by c, simplified already.
  sel : Fuel → Expr → Expr → Expr → Expr
  sel _ (Const _ k) a b = if eqI k 0 then b else a
  sel f c a b =
    if eqE a b then a
    else if eqW (widthOf a) W1 && isK 1 a && isK 0 b then c
    else if eqW (widthOf a) W1 && isK 0 a && isK 1 b then notE f c
    else Sel c a b

  -- | The opposite of a condition.
  notE : Fuel → Expr → Expr
  notE _ (Rel o x y)   = orElseM (mapRel (opposite o) x y) (Not (Rel o x y))
  notE _ (Not x)       = x
  notE f (Logic o x y) = if isRel x && isRel y then notLogic f o x y else Not (Logic o x y)
  notE _ a             = Not a

  notLogic : Fuel → LogOp → Expr → Expr → Expr
  notLogic Done     o    x y = Not (Logic o x y)
  notLogic (More f) LAnd x y = logicE f LOr (notE f x) (notE f y)
  notLogic (More f) LOr  x y = logicE f LAnd (notE f x) (notE f y)

  -- | Two conditions joined, both simplified already.
  logicE : Fuel → LogOp → Expr → Expr → Expr
  logicE f LAnd a b =
    lAndK0 a b (lAndK a b (lAndK1 a b (lAndAbsR f a b (lAndAbsL f a b
      (lAndNums a b (lAndRel a b (Logic LAnd a b)))))))
  logicE f LOr a b =
    lOrK0 a b (lOrK a b (lOrK0R a b (lOrAbsR f a b (lOrAbsL f a b
      (lOrNotR f a b (lOrNotL f a b (lOrRel a b (Logic LOr a b))))))))

  -- p || !p && q  is  p || q; p && (!p || q)  is  p && q. What the
  -- original reads only when another condition holds stays behind it:
  -- (!p || r) && p is p && r, not r && p, whose r may be a load that p
  -- guards; and p, which the original need not read (!p and r false),
  -- must have a value (a bug, found proving the rules).
  lOrAbsR lOrAbsL lAndAbsR lAndAbsL : Fuel → Expr → Expr → Expr → Expr
  lOrAbsR f p (Logic LAnd q r) next =
    if stable p && eqE r (notE f p) then logicE f LOr p q
    else if stable p && eqE q (notE f p) then logicE f LOr p r
    else next
  lOrAbsR _ _ _ next = next
  lOrAbsL f (Logic LAnd q r) p next =
    if stable p && eqE r (notE f p) then logicE f LOr q p
    else if stable p && total p && eqE q (notE f p) then logicE f LOr p r
    else next
  lOrAbsL _ _ _ next = next
  lAndAbsR f p (Logic LOr q r) next =
    if stable p && eqE r (notE f p) then logicE f LAnd p q
    else if stable p && eqE q (notE f p) then logicE f LAnd p r
    else next
  lAndAbsR _ _ _ next = next
  lAndAbsL f (Logic LOr q r) p next =
    if stable p && eqE r (notE f p) then logicE f LAnd q p
    else if stable p && total p && eqE q (notE f p) then logicE f LAnd p r
    else next
  lAndAbsL _ _ _ next = next

  -- What is said of two floats says that neither is a NaN.
  lOrNotR lOrNotL : Fuel → Expr → Expr → Expr → Expr
  lOrNotR f p (Not q) next = if numbers (notE f p) q then Not q else next
  lOrNotR _ _ _       next = next
  lOrNotL f (Not p) q next = if numbers (notE f q) p then Not p else next
  lOrNotL _ _ _       next = next

{-# COMPILE AGDA2HS bin #-}
{-# COMPILE AGDA2HS binAdd #-}
{-# COMPILE AGDA2HS binSub #-}
{-# COMPILE AGDA2HS binMul #-}
{-# COMPILE AGDA2HS binAnd #-}
{-# COMPILE AGDA2HS binOr #-}
{-# COMPILE AGDA2HS binXor #-}
{-# COMPILE AGDA2HS rAddConst #-}
{-# COMPILE AGDA2HS rAddAdd #-}
{-# COMPILE AGDA2HS rAddSub #-}
{-# COMPILE AGDA2HS rSubAdd #-}
{-# COMPILE AGDA2HS rSubSub #-}
{-# COMPILE AGDA2HS rAddShl #-}
{-# COMPILE AGDA2HS rAddMul #-}
{-# COMPILE AGDA2HS rAddMulOf #-}
{-# COMPILE AGDA2HS rSubShl #-}
{-# COMPILE AGDA2HS rAndAnd #-}
{-# COMPILE AGDA2HS rAndOr #-}
{-# COMPILE AGDA2HS rAndOrK #-}
{-# COMPILE AGDA2HS rOrAnds #-}
{-# COMPILE AGDA2HS rOrOrK #-}
{-# COMPILE AGDA2HS rOrAssocL #-}
{-# COMPILE AGDA2HS rOrAssocR #-}
{-# COMPILE AGDA2HS rAndAssocL #-}
{-# COMPILE AGDA2HS rAndAssocR #-}
{-# COMPILE AGDA2HS rAndSelL #-}
{-# COMPILE AGDA2HS rAndSelR #-}
{-# COMPILE AGDA2HS rOrSels #-}
{-# COMPILE AGDA2HS rOrSelsR #-}
{-# COMPILE AGDA2HS sel #-}
{-# COMPILE AGDA2HS notE #-}
{-# COMPILE AGDA2HS notLogic #-}
{-# COMPILE AGDA2HS logicE #-}
{-# COMPILE AGDA2HS lOrAbsR #-}
{-# COMPILE AGDA2HS lOrAbsL #-}
{-# COMPILE AGDA2HS lAndAbsR #-}
{-# COMPILE AGDA2HS lAndAbsL #-}
{-# COMPILE AGDA2HS lOrNotR #-}
{-# COMPILE AGDA2HS lOrNotL #-}

-- ---------------------------------------------------------------------------
-- Shifts, comparisons

-- | A shift count, of its own width (a sum of two counts need not fit in
-- either's).
count : Integer → Expr
count = cnst W8
{-# COMPILE AGDA2HS count #-}

-- (_, x, Const 0): no shift.
sZero : Expr → Expr → Expr → Expr
sZero x c next = if isK 0 c then x else next
{-# COMPILE AGDA2HS sZero #-}

sShlMul : Expr → Integer → Expr → Expr
sShlMul (Bin Mul x (Const _ k)) n next = if ltI n 16 then Bin Mul x (kOf x (mulI k (pow2 n))) else next
sShlMul _ _ next = next
{-# COMPILE AGDA2HS sShlMul #-}

-- Two shifts the same way.
-- The bits of x's width that are left n lower.
lowBits : Expr → Integer → Expr
lowBits x n = kOf x (subI (pow2 (subI (bitsI (widthOf x)) n)) 1)
{-# COMPILE AGDA2HS lowBits #-}

sShlShl sShrShr : Expr → Integer → Expr → Expr
sShlShl (Shift Shl x (Const _ k)) n next =
  if ltI (addI k n) (bitsI (widthOf x)) then Shift Shl x (count (addI k n)) else next
sShlShl _ _ next = next
sShrShr (Shift Shr x (Const _ k)) n next =
  if ltI (addI k n) (bitsI (widthOf x)) then Shift Shr x (count (addI k n)) else next
sShrShr _ _ next = next
{-# COMPILE AGDA2HS sShlShl #-}
{-# COMPILE AGDA2HS sShrShr #-}

mutual
  shift : Fuel → ShOp → Expr → Expr → Expr
  shift f o a c = sZero a c (sShl f o a c c)

  -- The rest, by the operator and the count (c twice: the second is
  -- matched).
  sShl : Fuel → ShOp → Expr → Expr → Expr → Expr
  sShl f Shl a c (Const _ n) = shlRules f a c n
  sShl f Shr a c (Const _ n) = shrRules f a c n
  sShl _ o   a c _           = Shift o a c

  shlRules shrRules : Fuel → Expr → Expr → Integer → Expr
  shlRules f a c n =
    sShlMul a n (sShlShr f a n (sShlAndShr f a c n (sShlOr f a c n (sShlShl a n (Shift Shl a c)))))
  shrRules f a c n =
    sShrShr a n (sShrShl f a n (Shift Shr a c))

  -- The high half changed and put back: (((x >> 16) & a) | b) << 16.
  sShlShr : Fuel → Expr → Integer → Expr → Expr
  sShlShr f (Shift Shr x (Const _ k)) n next =
    if eqI k n && ltI n 64 then bin f And x (kOf x (andI (ones x) (mulI (ones x) (pow2 n)))) else next
  sShlShr _ _ _ next = next

  sShlAndShr : Fuel → Expr → Expr → Integer → Expr → Expr
  sShlAndShr f (Bin And x (Const _ p)) c n next = sShlAndShrOf f x x p c n next
  sShlAndShr _ _ _ _ next = next

  -- (x twice: the second is matched.)
  sShlAndShrOf : Fuel → Expr → Expr → Integer → Expr → Integer → Expr → Expr
  sShlAndShrOf f x (Shift Shr _ (Const _ k)) p c n next =
    if eqI k n && ltI n 64 then bin f And (shift f Shl x c) (kOf x (andI (mulI p (pow2 n)) (ones x))) else next
  sShlAndShrOf _ _ _ _ _ _ next = next

  sShlOr : Fuel → Expr → Expr → Integer → Expr → Expr
  sShlOr f (Bin Or x (Const _ p)) c n next =
    if ltI n 64 then bin f Or (shift f Shl x c) (kOf x (andI (mulI p (pow2 n)) (ones x))) else next
  sShlOr _ _ _ _ next = next

  -- Up and down again: where no bit of x is lost at the top one shift, and
  -- where some are that shift and a mask.
  sShrShl : Fuel → Expr → Integer → Expr → Expr
  sShrShl f (Shift Shl x (Const _ k)) n next =
    if ltI k 64 && ltI n 64 && leI (addI (bitsBound x) k) (bitsI (widthOf x))
    then (if leI n k then shift f Shl x (count (subI k n)) else shift f Shr x (count (subI n k)))
    else sShrShlMask f x k n next
  sShrShl _ _ _ next = next

  sShrShlMask : Fuel → Expr → Integer → Integer → Expr → Expr
  sShrShlMask f x k n next =
    if ltI k (bitsI (widthOf x)) && ltI n (bitsI (widthOf x))
    then (if leI n k then bin f And (shift f Shl x (count (subI k n))) (lowBits x n)
                     else bin f And (shift f Shr x (count (subI n k))) (lowBits x n))
    else next

{-# COMPILE AGDA2HS shift #-}
{-# COMPILE AGDA2HS sShl #-}
{-# COMPILE AGDA2HS shlRules #-}
{-# COMPILE AGDA2HS shrRules #-}
{-# COMPILE AGDA2HS sShlShr #-}
{-# COMPILE AGDA2HS sShlAndShr #-}
{-# COMPILE AGDA2HS sShlAndShrOf #-}
{-# COMPILE AGDA2HS sShlOr #-}
{-# COMPILE AGDA2HS sShrShl #-}
{-# COMPILE AGDA2HS sShrShlMask #-}

rel : RelOp → Expr → Expr → Expr
rel Eq  a b = if eqE a b && stable a then cnst W1 1 else Rel Eq a b
rel Ne  a b = if eqE a b && stable a then cnst W1 0 else Rel Ne a b
rel UGe a b = if isK 0 b && stable a then cnst W1 1 else Rel UGe a b
rel ULt a b = if isK 0 b && stable a then cnst W1 0 else Rel ULt a b
rel o   a b = Rel o a b
{-# COMPILE AGDA2HS rel #-}

-- ---------------------------------------------------------------------------
-- Widths: the rules of ZExt, SExt, Trunc

mapE : (Expr → Expr) → Maybe Expr → Maybe Expr
mapE f (Just e) = Just (f e)
mapE _ Nothing  = Nothing
{-# COMPILE AGDA2HS mapE #-}

-- | The low part of a value changed with constants and widened back, said
-- as masks of the whole value: zext ((x16 & 0xfffe) | 2), where x16 is the
-- low half of x, is (x & 0xfffe) | 2.
unnarrowed : W → Expr → Maybe Expr
unnarrowed w (Trunc v x)             = if eqW w (widthOf x) then Just (bin deep And x (cnst w (onesW v))) else Nothing
unnarrowed w (Bin And a (Const _ k)) = mapE (λ a' → bin deep And a' (cnst w k)) (unnarrowed w a)
unnarrowed w (Bin Or a (Const _ k))  = mapE (λ a' → bin deep Or a' (cnst w k)) (unnarrowed w a)
unnarrowed _ _                       = Nothing
{-# COMPILE AGDA2HS unnarrowed #-}

-- (Each takes the simplified operand twice: the second is matched.)
zextOf : W → Expr → Expr → Expr
zextOf w a' (ZExt _ x)  = orElseM (zextTo w x) (ZExt w a')
zextOf w a' (Bin _ _ _) = orElseM (unnarrowed w a') (ZExt w a')
zextOf w a' _           = ZExt w a'
{-# COMPILE AGDA2HS zextOf #-}

sextOf : W → Expr → Expr → Expr
sextOf w a' (SExt _ x) = orElseM (sextTo w x) (SExt w a')
sextOf w a' (ZExt _ x) = orElseM (zextTo w x) (SExt w a')   -- its sign bit is 0
sextOf w a' _          = SExt w a'
{-# COMPILE AGDA2HS sextOf #-}

-- (Two expressions where they are the same: one of them.)
sameLow : Maybe Expr → Maybe Expr → Maybe Expr
sameLow (Just x) (Just y) = if eqE x y then Just x else Nothing
sameLow _        _        = Nothing
{-# COMPILE AGDA2HS sameLow #-}

-- | The low w bits of a value, where they are an expression of w bits as
-- it is: an extension of one, or a choice of two whose low w bits are the
-- same one (the C28x's shift of a word sign- or zero-extended by its mode,
-- of which only the word is kept: the mode does not matter).
truncLow : W → Expr → Maybe Expr
truncLow w (ZExt _ x)  = if eqW (widthOf x) w then Just x else Nothing
truncLow w (SExt _ x)  = if eqW (widthOf x) w then Just x else Nothing
truncLow w (Sel _ x y) = sameLow (truncLow w x) (truncLow w y)
truncLow _ _           = Nothing
{-# COMPILE AGDA2HS truncLow #-}

-- | The low w bits of x shifted left by k: x's low w bits shifted, where
-- they are an expression ('truncLow') and k is below w.
shlLow : W → Expr → W → Integer → Maybe Expr → Expr
shlLow w a' v k (Just y) = if leI 0 k && ltI k (bitsI w) then Shift Shl y (Const v k) else Trunc w a'
shlLow w a' _ _ Nothing  = Trunc w a'
{-# COMPILE AGDA2HS shlLow #-}

truncSelOf : MachineI → W → Expr → Expr → Maybe Expr → Maybe Expr → Expr
truncSelOf m _ _  c (Just x') (Just y') = sel deep c (fold m x') (fold m y')
truncSelOf _ w a' _ _         _         = Trunc w a'
{-# COMPILE AGDA2HS truncSelOf #-}

truncSel : MachineI → W → Expr → Expr → Expr → Expr → Bool → Expr
truncSel m w a' c x y True  = truncSelOf m w a' c (truncTo w x) (truncTo w y)
truncSel _ w a' _ _ _ False = orElseM (truncLow w a') (Trunc w a')
{-# COMPILE AGDA2HS truncSel #-}


-- (A choice of two constants: of their low bits; a Hexagon predicate,
-- 0xff or 0, read for its bit 0.)
truncOf : MachineI → W → Expr → Expr → Expr
truncOf _ w _  (ZExt _ x)  = resize w x
truncOf _ w _  (SExt _ x)  = sresize w x
truncOf _ w a' (Trunc _ x) = orElseM (truncTo w x) (Trunc w a')
truncOf m w a' (Sel c x y) = truncSel m w a' c x y (isConst x && isConst y)
truncOf _ w a' (Shift Shl x (Const v k)) = shlLow w a' v k (truncLow w x)
truncOf _ w a' _           = Trunc w a'
{-# COMPILE AGDA2HS truncOf #-}

-- | Inv of a choice of two constants: a choice of their complements.
unOf : UnOp → Expr → Expr
unOf Inv (Sel c (Const w p) (Const _ q)) = Sel c (cnst w (subI (negI 1) p)) (cnst w (subI (negI 1) q))
unOf o   a'                              = Un o a'
{-# COMPILE AGDA2HS unOf #-}

-- ---------------------------------------------------------------------------
-- The simplifier

-- | f a a, a computed once.
twice : (Expr → Expr → Expr) → Expr → Expr
twice f a = f a a
{-# COMPILE AGDA2HS twice #-}

mutual
  -- | Simplify bottom-up: children first, then the node.
  simplifyT : MachineI → Expr → Expr
  simplifyT m e = fold m (simplifyNode m e)

  simplifyNode : MachineI → Expr → Expr
  simplifyNode m (Bin o a b)   = bin deep o (simplifyT m a) (simplifyT m b)
  simplifyNode m (Shift o a c) = shift deep o (simplifyT m a) (simplifyT m c)
  simplifyNode m (Rel o a b)   = rel o (simplifyT m a) (simplifyT m b)
  simplifyNode m (Logic o a b) = logicE deep o (simplifyT m a) (simplifyT m b)
  simplifyNode m (Not a)       = notE deep (simplifyT m a)
  simplifyNode m (Un o a)      = unOf o (simplifyT m a)
  simplifyNode m (ZExt w a)    = twice (zextOf w) (simplifyT m a)
  simplifyNode m (SExt w a)    = twice (sextOf w) (simplifyT m a)
  simplifyNode m (Trunc w a)   = twice (truncOf m w) (simplifyT m a)
  simplifyNode m (Sel c a b)   = sel deep (simplifyT m c) (simplifyT m a) (simplifyT m b)
  simplifyNode m (MemE w a)    = MemE w (simplifyT m a)
  simplifyNode _ e             = e
{-# COMPILE AGDA2HS simplifyT #-}
{-# COMPILE AGDA2HS simplifyNode #-}
