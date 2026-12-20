-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs #-}
-- | Hexagon's floating point, in the IR's operators on bit patterns
-- ("Disasm.IR.Float": IEEE 754, rounding to nearest, a NaN no value).
-- What the hardware does that those operators do not have is built from
-- them, exactly, so that what is printed computes what the CPU does:
--
-- * the comparisons, minimum and maximum (IEEE 754-2019 minimumNumber and
--   maximumNumber: a NaN loses to a number, -0 is below +0);
-- * conversions to integers toward zero (@:chop@) saturate, and a NaN gives
--   all ones;
-- * a fused multiply-add of singles (@Rx += sfmpy(Rs,Rt)@), rounded once:
--   'fma32';
-- * a product of doubles, which the hardware makes in four steps
--   ('dfmpyfix', 'dfmpyll', 'dfmpylh', 'dfmpyhh'): see 'dfmpyhh'.
--
-- Checked against qemu-hexagon (test/CpuHexagon.hs).
module Disasm.ISA.Hexagon.Float
  ( isNaN'
  , fcmp
  , minNumber
  , maxNumber
  , fma32
  , double
  , fromInt
  , toInt
  , dfmpyfix
  , dfmpyll
  , dfmpylh
  , dfmpyhh
  , fmaScaled
  , fmaLib
  , recipa
  , invsqrta
  , fixupn
  , fixupd
  , fixupr
  ) where

import           Disasm.IR.Float
  ( FpFun(F32ToF64, F64SatS32, F64SatU32, F64Sqrt, F64ToF32, F64ToS64, S64ToF32, S64ToF64)
  , FpOp(FAdd, FDiv, FMul, FSub)
  , FpRel(FEq, FLe, FLt)
  )
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, Sub, Xor)
  , Expr(Logic, Not, Rel, Sel, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, FpIs, Lt, Ne, UGe)
  , ShOp(Sar, Shl, Shr)
  , UnOp(FpTo)
  , W(W1, W32, W64, W8)
  , cnst
  )
import qualified Disasm.IR.Typed as T

type F = Expr 'W32
type D = Expr 'W64
type B = Expr 'W1

fp :: FpOp -> Expr w -> Expr w -> Expr w
fp o = T.Bin (Fp o)

-- | Not a number: not equal to itself.
isNaN' :: Expr w -> B
isNaN' x = Not (Rel (FpIs FEq) x x)

orB, andB :: B -> B -> B
orB = Logic LOr
andB = Logic LAnd

-- | @sfcmp.eq@ and the others: false when one is a NaN, but for @uo@.
fcmp :: String -> Expr w -> Expr w -> Maybe B
fcmp o a b = case o of
  "eq" -> Just (Rel (FpIs FEq) a b)
  "gt" -> Just (Rel (FpIs FLt) b a)
  "ge" -> Just (Rel (FpIs FLe) b a)
  "uo" -> Just (orB (isNaN' a) (isNaN' b))
  _ -> Nothing

-- | @sfmin@, @dfmin@: the number if one is a NaN, of two zeros the
-- negative (two equal numbers have the same bits: their OR is either).
-- Two NaNs give a NaN (their sum: no value).
minNumber, maxNumber :: Expr w -> Expr w -> Expr w
minNumber = minMax (\a b -> Rel (FpIs FLt) a b) Or
maxNumber = minMax (\a b -> Rel (FpIs FLt) b a) And

minMax :: (Expr w -> Expr w -> B) -> BinOp -> Expr w -> Expr w -> Expr w
minMax first same a b =
  Sel (isNaN' a) (Sel (isNaN' b) (fp FAdd a b) b)
    (Sel (isNaN' b) a (Sel (first a b) a (Sel (first b a) b (T.Bin same a b))))

-- | A single as a double (exactly).
double :: F -> D
double x = Un (FpTo F32ToF64) (ZExt x)

-- | @Rx += sfmpy(Rs,Rt)@ (and @-=@, the product negated), rounded once.
-- The product of two singles is exact as a double; their sum with the
-- third is rounded to odd (rounded to nearest, then, if that was inexact
-- and the last bit is even, one step toward the exact sum, whose side
-- TwoSum gives), and then to a single. Rounding to odd with two bits more
-- than the result has, then to nearest, is rounding to nearest once
-- (Boldo and Melquiond).
fma32 :: Bool -> F -> F -> F -> F
fma32 negated a b c = Trunc (Un (FpTo F64ToF32) (fmaOdd negated a b c))

-- | @Rx += sfmpy(Rs,Rt,Pu):scale@: the sum times 2 to the power of Pu
-- (signed), rounded once (the sum rounded to odd is scaled exactly as a
-- double). A product that is zero leaves Rx as it was but scaled (and
-- the sign of a zero Rx kept, which the sum would not).
fmaScaled :: F -> F -> F -> Expr 'W8 -> F
fmaScaled a b c p =
  let k = Shift Sar (Shift Shl (ZExt p) (cnst 56 :: F)) (cnst 56 :: F) :: D   -- Pu sign-extended
      pow2 = Shift Shl (T.Bin Add k (cnst 1023)) (cnst 52 :: F)
      scaled x = Trunc (Un (FpTo F64ToF32) (fp FMul x pow2))
  in Sel (keeps a b c) (scaled (double c)) (scaled (fmaOdd False a b c))

-- | @Rx += sfmpy(Rs,Rt):lib@ (and @-=@), for the library's division and
-- square root: as 'fma32', but a product that is zero leaves Rx as it
-- was, a result too large for a single is the largest one (unless an
-- operand was infinite), and infinity minus infinity is 0.
fmaLib :: Bool -> F -> F -> F -> F
fmaLib negated a b c =
  let r1 = Sel (keeps a b c) c (fma32 negated a b c)
      infProd = orB (andB (isInf a) (isInf b)) (orB (andB (isInf a) (andB (finite b) (Not (isZero b))))
                                                     (andB (isInf b) (andB (finite a) (Not (isZero a)))))
      signOf x = Rel Ne (T.Bin And x (cnst 0x80000000)) (cnst 0)
      prodNeg = (if negated then Not else id) (Rel Ne (signOf a) (signOf b))
      isi = andB (isInf c) (andB infProd (Rel Ne prodNeg (signOf c)))
      infIn = orB (isInf a) (orB (isInf b) (isInf c))
      r2 = Sel (andB (isInf r1) (Not infIn)) (T.Bin Sub r1 (cnst 1)) r1
  in Sel isi (cnst 0) r2

isInf, isZero, finite :: F -> B
isInf x = Rel Eq (T.Bin And x (cnst 0x7FFFFFFF)) (cnst 0x7F800000)
isZero x = Rel Eq (T.Bin And x (cnst 0x7FFFFFFF)) (cnst 0)
finite x = Rel Ne (T.Bin And x (cnst 0x7F800000)) (cnst 0x7F800000)

-- | Where @:lib@ and @:scale@ leave Rx as it was: a product that is zero,
-- unless Rx is a NaN (the CPU's own NaN then, which has no value here: as
-- the sum gives).
keeps :: F -> F -> F -> B
keeps a b c = andB (zeroProduct a b) (Not (isNaN32 c))

-- | One factor zero and the other finite.
zeroProduct :: F -> F -> B
zeroProduct a b = orB (andB (isZero a) (finite b)) (andB (isZero b) (finite a))

-- | The exact @c + a * b@ (the product negated) rounded to odd, as a double.
fmaOdd :: Bool -> F -> F -> F -> D
fmaOdd negated a b c =
  let prod0 = fp FMul (double a) (double b)
      p = if negated then T.Bin Xor prod0 (cnst 0x8000000000000000) else prod0
      z = double c
      s = fp FAdd p z
      -- TwoSum: s + e is p + z exactly (for finite values)
      p' = fp FSub s z
      z' = fp FSub s p'
      e = fp FAdd (fp FSub p p') (fp FSub z z')
      inexact = orB (Rel (FpIs FLt) e zero) (Rel (FpIs FLt) zero e)
      even' = Rel Eq (T.Bin And s (cnst 1)) (cnst 0)
      -- toward e: a larger magnitude when e has the sign of s
      up = Rel Eq (Shift Shr (T.Bin Xor e s) (cnst 63 :: F)) (cnst 0)
      -- An infinite sum (an operand was infinite: two singles' product and
      -- a third single never overflow a double) is exact, and TwoSum's
      -- infinity minus infinity is a NaN, which has no value in the IR.
      finiteS = Rel Ne (T.Bin And s (cnst 0x7FF0000000000000)) (cnst 0x7FF0000000000000)
  in Sel (andB finiteS (andB inexact even')) (T.Bin Add s (Sel up (cnst 1) (cnst 0xFFFFFFFFFFFFFFFF))) s
  where zero = cnst 0 :: D

-- | An integer as a float: @convert_w2sf@ (signed, 32 bits), @uw2sf@,
-- @d2sf@ (64), @ud2sf@, and the same to doubles. An unsigned 64-bit number
-- with its top bit set is halved first, its lowest bit kept in the half
-- (so that it still rounds as the whole does), and doubled after.
fromInt :: Bool -> Bool -> D -> Either F D
fromInt toDouble unsigned x =
  let conv v = Un (FpTo (if toDouble then S64ToF64 else S64ToF32)) v :: D
      halved = T.Bin Or (Shift Shr x (cnst 1 :: F)) (T.Bin And x (cnst 1))
      big = Rel Lt x (cnst 0)
      d = if unsigned then Sel big (fp FAdd (conv halved) (conv halved)) (conv x) else conv x
      s = if unsigned then Sel big (fp FAdd (Trunc (conv halved)) (Trunc (conv halved))) (Trunc (conv x)) else Trunc (conv x)
  in if toDouble then Right d else Left s

-- | A double toward zero as an integer of 32 or 64 bits, signed or not
-- (@convert_df2w:chop@ ...; a single is first made a double, exactly):
-- beyond the range the nearest there is (a negative number gives 0
-- unsigned), a NaN all ones.
toInt :: Int -> Bool -> D -> D
toInt bits unsigned x =
  let ones = cnst 0xFFFFFFFFFFFFFFFF
      k v = cnst v :: D
      two63 = k 0x43E0000000000000
      two64 = k 0x43F0000000000000
      minus1 = k 0xBFF0000000000000
      lt a b = Rel (FpIs FLt) a b
      v = case (bits, unsigned) of
        (32, False) -> Un (FpTo F64SatS32) x
        (32, True) -> Un (FpTo F64SatU32) x
        (_, False) -> Sel (lt x two63) (Un (FpTo F64ToS64) x) (k 0x7FFFFFFFFFFFFFFF)
        _ -> Sel (lt minus1 x)
               (Sel (lt x two63) (Un (FpTo F64ToS64) x)
                  (Sel (lt x two64) (T.Bin Add (Un (FpTo F64ToS64) (fp FSub x two63)) (k 0x8000000000000000)) ones))
               (k 0)
  in Sel (isNaN' x) ones v

-- ---------------------------------------------------------------------------
-- The product of two doubles
--
-- The compiler multiplies doubles so (LLVM, V67 and later):
--
-- >  a' = dfmpyfix(a, b); b' = dfmpyfix(b, a)
-- >  acc = dfmpyll(a', b'); acc += dfmpylh(a', b'); acc += dfmpylh(b', a')
-- >  acc += dfmpyhh(a', b')        -- acc is now a * b
--
-- The first four are integer arithmetic on the significands, lifted as
-- they are. The last rounds the accumulated partial products together
-- with the high halves' product; what it gives for any accumulator is a
-- rounding of a 75-bit sum that the IR has no operator for. So it is
-- lifted as: if the accumulator holds the partial products of its two
-- operands, their product ('FMul'), else no value ('Unk'). Once the
-- passes have put the three instructions before it into its accumulator,
-- the test is of an expression against itself, and goes.

exponent' :: D -> D
exponent' x = T.Bin And (Shift Shr x (cnst 52 :: F)) (cnst 0x7FF)

isDenormal, isNormal, isZeroInfNaN :: D -> B
isDenormal x = andB (Rel Eq (exponent' x) (cnst 0)) (Rel Ne (T.Bin And x (cnst 0xFFFFFFFFFFFFF)) (cnst 0))
isNormal x = andB (Rel Ne (exponent' x) (cnst 0)) (Rel Ne (exponent' x) (cnst 0x7FF))
isZeroInfNaN x = orB (Rel Eq (T.Bin And x (cnst 0x7FFFFFFFFFFFFFFF)) (cnst 0)) (Rel Eq (exponent' x) (cnst 0x7FF))

-- | @dfmpyfix(a, b)@: a denormal times 2^52 when b is large, a times 2^-52
-- when b is denormal and a large; else a.
dfmpyfix :: D -> D -> D
dfmpyfix a b =
  let big x = andB (Rel UGe (exponent' x) (cnst 512)) (isNormal x)
  in Sel (andB (isDenormal a) (big b)) (fp FMul a (cnst 0x4330000000000000))
       (Sel (andB (isDenormal b) (big a)) (fp FMul a (cnst 0x3CB0000000000000)) a)

lo32, hi32 :: D -> D
lo32 x = T.Bin And x (cnst 0xFFFFFFFF)
hi32 x = Shift Shr x (cnst 32 :: F)

-- | @dfmpyll(a, b)@: the low words' product, its high word shifted left
-- once, bit 0 set when its low word is not 0 (sticky).
dfmpyll :: D -> D -> D
dfmpyll a b =
  let prod = T.Bin Mul (lo32 a) (lo32 b)
  in T.Bin Or (Shift Shl (Shift Shr prod (cnst 32 :: F)) (cnst 1 :: F))
              (ZExt (Rel Ne (lo32 prod) (cnst 0)))

-- | @dfmpylh(a, b)@, what @+=@ adds: a's low word times b's high
-- significand bits (with the implicit one), shifted left once.
dfmpylh :: D -> D -> D
dfmpylh a b = Shift Shl (T.Bin Mul (lo32 a) (T.Bin Or (T.Bin And (hi32 b) (cnst 0xFFFFF)) (cnst 0x100000))) (cnst 1 :: F)

-- | @acc += dfmpyhh(a, b)@: the product of a and b when acc holds their
-- partial products (in either order of the two @dfmpylh@), else no value.
-- The hardware's product: as IEEE's for zeros, infinities and NaNs; when
-- one is denormal, a zero (the signs' XOR: dfmpyfix makes that the
-- product, or the product is below the smallest denormal); else rounded
-- once.
dfmpyhh :: D -> D -> D -> D
dfmpyhh acc a b =
  let ll = dfmpyll a b
      expected = orB (Rel Eq acc (T.Bin Add (T.Bin Add ll (dfmpylh a b)) (dfmpylh b a)))
                     (Rel Eq acc (T.Bin Add (T.Bin Add ll (dfmpylh b a)) (dfmpylh a b)))
      special = orB (isZeroInfNaN a) (isZeroInfNaN b)
      zero = T.Bin And (T.Bin Xor a b) (cnst 0x8000000000000000)
      product = Sel special (fp FMul a b) (Sel (orB (isDenormal a) (isDenormal b)) zero (fp FMul a b))
  in Sel expected product (Unk "dfmpyhh: an accumulator not of its operands")

-- ---------------------------------------------------------------------------
-- The first approximations of division and square root
--
-- @Rd,Pe = sfrecipa(Rs,Rt)@ and @Rd,Pe = sfinvsqrta(Rs)@ give 1/Rt and
-- 1/sqrt(Rs) to 8 bits (and in Pe how the library is to scale), from a
-- table of 128 by the top bits of the significand. The tables are
-- computed here, as the hardware's are made (each checked against
-- qemu-hexagon by test/CpuHexagon.hs): of 1/x the mean over the interval's
-- ends, of 1/sqrt(x) the value at its middle, as the 8 bits after the
-- point of a number in [1, 2), rounded to nearest; the last of 1/x is 0.

-- | 1/x for x = 1.i (7 bits of i): 8 bits.
recipEntry :: D -> D
recipEntry i =
  let k v = cnst v :: D
      dbl n = Un (FpTo S64ToF64) n :: D
      -- 1/(1 + i/128) + 1/(1 + (i+1)/128) = 128/(128 + i) + 128/(129 + i)
      sumInv = fp FAdd (fp FDiv (k 0x4060000000000000) (dbl (T.Bin Add i (k 128))))
                       (fp FDiv (k 0x4060000000000000) (dbl (T.Bin Add i (k 129))))
      v = Un (FpTo F64ToS64) (fp FAdd (fp FMul sumInv (k 0x4070000000000000)) (k 0xC06FF00000000000))   -- 256 s - 255.5
  in Sel (Rel Eq i (k 127)) (k 0) v

-- | 1/sqrt(x) for the 7 bits: the exponent's lowest bit (odd: x in [2, 4))
-- and 6 of the significand; 8 bits.
invsqrtEntry :: D -> D
invsqrtEntry i =
  let k v = cnst v :: D
      j = T.Bin And i (k 63)
      upper = Rel Ne (T.Bin And i (k 64)) (k 0)
      -- the middle: 1 + (j + 1/2)/64 = (2j + 129)/128
      mid = fp FMul (Un (FpTo S64ToF64) (T.Bin Add (T.Bin Add j j) (k 129))) (k 0x3F80000000000000)
      two = k 0x4000000000000000
      f = Sel upper (fp FDiv two (Un (FpTo F64Sqrt) mid)) (Un (FpTo F64Sqrt) (fp FDiv two mid))
  in Un (FpTo F64ToS64) (fp FAdd (fp FMul f (k 0x4070000000000000)) (k 0xC06FF00000000000))

nan32 :: F
nan32 = cnst 0xFFFFFFFF

one32 :: F
one32 = cnst 0x3F800000

-- | The exponent as the hardware reads it: a denormal's is 1, a zero's -1.
expOf :: F -> F
expOf x = let raw = T.Bin And (Shift Shr x (cnst 23 :: F)) (cnst 0xFF)
          in Sel (Rel Eq raw (cnst 0)) (Sel (isZero x) (cnst 0xFFFFFFFF) (cnst 1)) raw

isNaN32 :: F -> B
isNaN32 x = Rel T.UGt (T.Bin And x (cnst 0x7FFFFFFF)) (cnst 0x7F800000)

-- | @Rd,Pe = sfrecipa(Rs,Rt)@.
recipa :: F -> F -> (F, Expr 'W8)
recipa s t =
  let (bad, special, _, t') = recipCase s t
      n = rawExp s
      d = rawExp t
      q = T.Bin Add (T.Bin Sub n d) (cnst 127)
      pe = Sel (Rel T.Le q (cnst 23)) (cnst 0x80) (Sel (Rel T.Gt q (cnst (254 - 24))) (cnst 0x40) (cnst 0)) :: Expr 'W8
      idx = T.Bin And (Shift Shr t' (cnst 16 :: F)) (cnst 0x7F)
      mant = T.Bin Or (Shift Shl (Trunc (recipEntry (ZExt idx))) (cnst 15 :: F)) (cnst 1)
      ex = T.Bin Sub (cnst 253) (expOf t')
      rd = T.Bin Or (T.Bin And t' (cnst 0x80000000))
             (T.Bin Or (Shift Shl (T.Bin And ex (cnst 0xFF)) (cnst 23 :: F)) (T.Bin And mant (cnst 0x7FFFFF)))
  in (Sel bad nan32 (Sel special one32 rd), Sel (orB bad special) (cnst 0) pe)

rawExp :: F -> F
rawExp x = T.Bin And (Shift Shr x (cnst 23 :: F)) (cnst 0xFF)

-- | @Rd = sffixupn(Rs,Rt)@ and @sffixupd@: the numerator and the
-- denominator the library divides after @sfrecipa(Rs,Rt)@, scaled as it
-- scales the denominator (the quotient underflowing: Rs by 2^64, Rt by
-- 2^-64, and Pe says -128; overflowing: Rs by 2^-32, Rt by 2^32, Pe 64;
-- else both alike); where the quotient is known (a zero, an infinity, a
-- NaN) the numerator is it and the denominator 1.
fixupn, fixupd :: F -> F -> F
fixupn s t =
  let sign = T.Bin And (T.Bin Xor s t) (cnst 0x80000000)
      inf = T.Bin Or sign (cnst 0x7F800000)
      (bad, _, scaledS, _) = recipCase s t
  in Sel bad nan32 (Sel (isZero t) inf (Sel (isInf t) sign (Sel (isZero s) sign (Sel (isInf s) inf scaledS))))
fixupd s t =
  let (bad, special, _, scaledT) = recipCase s t
  in Sel bad nan32 (Sel special one32 scaledT)

-- | What @sfrecipa@ and the fixups have in common: no quotient (a NaN in,
-- infinity by infinity, zero by zero), a quotient known without dividing,
-- and the two scaled.
recipCase :: F -> F -> (B, B, F, F)
recipCase s t =
  let n = rawExp s
      d = rawExp t
      q = T.Bin Add (T.Bin Sub n d) (cnst 127)
      under = Rel T.Le q (cnst 23)
      over = Rel T.Gt q (cnst (254 - 24))
      by x c = fp FMul x (cnst c)
      scaled x cu co = Sel under (by x cu) (Sel over (by x co)
                         (Sel (Rel T.Le n (cnst 25)) (by x 0x5F800000)                 -- 2^64
                           (Sel (Rel T.Le d (cnst 1)) (by x 0x4F800000)                -- 2^32
                             (Sel (Rel T.Gt d (cnst 252)) (by x 0x2F800000) x))))      -- 2^-32
      nanIn = orB (isNaN32 s) (isNaN32 t)
      bad = orB nanIn (orB (andB (isInf s) (isInf t)) (andB (isZero s) (isZero t)))
      special = orB (isZero t) (orB (isInf t) (orB (isZero s) (isInf s)))
  in (bad, special, scaled s 0x5F800000 0x2F800000, scaled t 0x1F800000 0x4F800000)

-- | @Rd = sffixupr(Rs)@: the radicand the library takes the square root
-- of after @sfinvsqrta(Rs)@, scaled as that scales it (a small one by
-- 2^64); a NaN or a negative number gives a NaN, +infinity gives
-- -infinity (so qemu-hexagon has it, as for @sfinvsqrta@), a zero itself.
fixupr :: F -> F
fixupr s =
  let small = Rel T.Le (expOf s) (cnst 24)
      negative = Rel (FpIs FLt) s (cnst 0)
  in Sel (isNaN32 s) nan32 (Sel negative nan32 (Sel (isInf s) (cnst 0xFF800000)
       (Sel (isZero s) s (Sel small (fp FMul s (cnst 0x5F800000)) s))))

-- | @Rd,Pe = sfinvsqrta(Rs)@.
invsqrta :: F -> (F, Expr 'W8)
invsqrta s =
  let small = Rel T.Le (expOf s) (cnst 24)
      s' = Sel small (fp FMul s (cnst 0x5F800000)) s              -- 2^64
      idx = T.Bin And (Shift Shr s' (cnst 17 :: F)) (cnst 0x7F)
      mant = Shift Shl (Trunc (invsqrtEntry (ZExt idx))) (cnst 15 :: F)
      -- 127 - ((e - 127) >> 1) - 1, the shift signed
      ex = T.Bin Sub (cnst 126) (Shift Sar (T.Bin Sub (expOf s') (cnst 127)) (cnst 1 :: F))
      rd = T.Bin Or (T.Bin And s' (cnst 0x80000000))
             (T.Bin Or (Shift Shl (T.Bin And ex (cnst 0xFF)) (cnst 23 :: F)) (T.Bin And mant (cnst 0x7FFFFF)))
      negative = Rel (FpIs FLt) s (cnst 0)
      special = orB (isNaN32 s) (orB negative (orB (isInf s) (isZero s)))
      r = Sel (isNaN32 s) nan32 (Sel negative nan32 (Sel (isInf s) (cnst 0xFF800000) (Sel (isZero s) one32 rd)))
  in (r, Sel special (cnst 0) (Sel small (cnst 0xE0) (cnst 0)))
