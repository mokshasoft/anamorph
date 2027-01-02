-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- | Lifting SSE and SSE2. An xmm register is two 64-bit halves of two
-- singles each ("Disasm.ISA.X86_64.Operands"), and an instruction is lifted
-- on the parts it works on: @addss@ changes one single, @addps@ four,
-- @movaps@ copies halves. What nobody reads is dropped later, so code that
-- uses one float of a register reads as code with one float.
module Disasm.ISA.X86_64.Sse
  ( liftSse
  ) where

import           Data.Bits ((.&.), shiftR)
import           Disasm.IR.Float
  ( FpFun(F32Sqrt, F32ToF64, F64Sqrt, F64ToF32, F64ToS32, F64ToS64, S64ToF32, S64ToF64)
  , FpRel(FEq, FLe, FLt)
  )
import qualified Disasm.IR.Float as Fp (FpOp(FAdd, FDiv, FMul, FSub))
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, Sub, Xor)
  , Expr(Bin, MemE, Not, RegE, Rel, Sel, SExt, Shift, Un, Unk, ZExt)
  , KnownW
  , Reg
  , RelOp(Eq, FpIs, Lt)
  , ShOp(Sar, Shl, Shr)
  , Stmt(Set, Store)
  , SW(SW32, SW64)
  , UnOp(FpTo, Inv)
  , W(W1, W32, W64)
  , withKnown
  )
import qualified Disasm.IR.Typed as IR (Expr(Logic), LogOp(LOr))
import           Disasm.ISA.X86_64.Decode
  ( Arith(FAdd, FDiv, FMax, FMin, FMul, FSqrt, FSub)
  , Cmp(CEq, CLe, CLt, CNeq, CNle, CNlt, COrd, CUnord)
  , Fmt(PD, PS, SD, SS)
  , Logic(LAnd, LAndn, LOr, LXor)
  , MemX
  , Op(I, M, V)
  , Sse
        ( Arith, Comis, Compare, Cvtdq2pd, Cvtdq2ps, Cvtpd2dq, Cvtpd2ps, Cvtps2dq, Cvtps2pd,
          Cvtsd2si, Cvtsd2ss, Cvtsi2sd, Cvtsi2ss, Cvtss2sd, Cvtss2si, Cvttpd2dq, Cvttps2dq,
          Cvttsd2si, Cvttss2si, Logic, Movapd, Movaps, Movd, Movdqa, Movdqu, MovF, Movhlps, Movhpd,
          Movhps, Movlhps, Movlpd, Movlps, Movmskpd, Movmskps, Movq, Movupd, Movups, Paddd, Paddq,
          Pcmpeqd, Pcmpgtd, Pmuludq, Pshufd, Pshufhw, Pshuflw, Pslld, Pslldq, Psllq, Psrad, Psrld,
          Psrldq, Psrlq, Psubd, Psubq, Punpckhbw, Punpckhdq, Punpckhqdq, Punpckhwd, Punpcklbw,
          Punpckldq, Punpcklqdq, Punpcklwd, Shufpd, Shufps, Ucomis, Unpckhpd, Unpckhps, Unpcklpd,
          Unpcklps )
  )
import           Disasm.ISA.X86_64.Mode (Arch(arW))
import           Disasm.ISA.X86_64.Operands
  ( addrOf
  , ccB
  , ccBE
  , ccE
  , ccL
  , ccLE
  , ccO
  , ccP
  , ccS
  , double
  , k_
  , lo
  , n8
  , rd
  , single
  , sizeOf
  , wr
  , xmmHigh
  , xmmLow
  , xmmSingles
  )

-- | Nothing: not lifted (the conversions that round as MXCSR says), or
-- operands the decoder never gives.
liftSse :: Arch n -> Sse -> [Op] -> Maybe [Stmt]
liftSse ar o ops = case (o, ops) of
  -- arithmetic ------------------------------------------------------------
  (Arith a f, [V x, b]) -> Just (arith ar a f x b)
  (Compare c f, [V x, b]) -> Just (perPart ar f x b (compared c) (compared c))
  (Comis f, [V x, b]) -> Just (flags ar f x b)
  (Ucomis f, [V x, b]) -> Just (flags ar f x b)
  (Logic l _, [V x, b]) -> Just (logic ar l x b)

  -- moves: a load into part of a register clears the rest -------------------
  (MovF SS, [V x, b@(M _)]) -> Just (Set (low x) (at32 ar b 0) : zero32 x)
  (MovF SS, [V x, b]) -> Just [Set (low x) (at32 ar b 0)]
  (MovF _, [V x, b@(M _)]) -> Just [Set (xmmLow x) (at64 ar b 0), Set (xmmHigh x) (k_ 0)]
  (MovF _, [V x, b]) -> Just [Set (xmmLow x) (at64 ar b 0)]
  (MovF SS, [a, V y]) -> Just (wr ar a (RegE (low y)))
  (MovF _, [a, V y]) -> Just (wr ar a (RegE (xmmLow y)))
  (Movaps, _) -> copied
  (Movapd, _) -> copied
  (Movups, _) -> copied
  (Movupd, _) -> copied
  (Movdqa, _) -> copied
  (Movdqu, _) -> copied
  (Movd, [V x, b]) -> Just (Set (low x) (rd ar SW32 b) : zero32 x)
  (Movd, [a, V y]) -> Just (wr ar a (RegE (low y)))
  (Movq, [V x, b]) -> Just [Set (xmmLow x) (scalar64 ar b), Set (xmmHigh x) (k_ 0)]
  (Movq, [a, V y]) -> Just (wr ar a (RegE (xmmLow y)))
  (Movlps, _) -> lowHalf
  (Movlpd, _) -> lowHalf
  (Movhps, _) -> highHalf
  (Movhpd, _) -> highHalf
  (Movhlps, [V x, V y]) -> Just [Set (xmmLow x) (RegE (xmmHigh y))]
  (Movlhps, [V x, V y]) -> Just [Set (xmmHigh x) (RegE (xmmLow y))]

  -- shuffles ----------------------------------------------------------------
  (Unpcklps, [a, o2]) -> reading o2 (\b -> shuffled32 [at32 ar a 0, at32 ar b 0, at32 ar a 1, at32 ar b 1])
  (Unpckhps, [a, o2]) -> reading o2 (\b -> shuffled32 [at32 ar a 2, at32 ar b 2, at32 ar a 3, at32 ar b 3])
  (Punpckldq, [a, o2]) -> reading o2 (\b -> shuffled32 [at32 ar a 0, at32 ar b 0, at32 ar a 1, at32 ar b 1])
  (Punpckhdq, [a, o2]) -> reading o2 (\b -> shuffled32 [at32 ar a 2, at32 ar b 2, at32 ar a 3, at32 ar b 3])
  (Punpcklbw, [a, o2]) -> reading o2 (\b -> shuffled64 (woven 8 (at64 ar a 0) (at64 ar b 0) 0) (woven 8 (at64 ar a 0) (at64 ar b 0) 4))
  (Punpckhbw, [a, o2]) -> reading o2 (\b -> shuffled64 (woven 8 (at64 ar a 1) (at64 ar b 1) 0) (woven 8 (at64 ar a 1) (at64 ar b 1) 4))
  (Punpcklwd, [a, o2]) -> reading o2 (\b -> shuffled64 (woven 16 (at64 ar a 0) (at64 ar b 0) 0) (woven 16 (at64 ar a 0) (at64 ar b 0) 2))
  (Punpckhwd, [a, o2]) -> reading o2 (\b -> shuffled64 (woven 16 (at64 ar a 1) (at64 ar b 1) 0) (woven 16 (at64 ar a 1) (at64 ar b 1) 2))
  (Pshuflw, [_, o2, I k _]) -> reading o2 (\b -> shuffled64 (beside 16 [ (at64 ar b 0, pick k i) | i <- [0 .. 3] ]) (at64 ar b 1))
  (Pshufhw, [_, o2, I k _]) -> reading o2 (\b -> shuffled64 (at64 ar b 0) (beside 16 [ (at64 ar b 1, pick k i) | i <- [0 .. 3] ]))
  (Unpcklpd, [a, o2]) -> reading o2 (\b -> shuffled64 (at64 ar a 0) (at64 ar b 0))
  (Unpckhpd, [a, o2]) -> reading o2 (\b -> shuffled64 (at64 ar a 1) (at64 ar b 1))
  (Punpcklqdq, [a, o2]) -> reading o2 (\b -> shuffled64 (at64 ar a 0) (at64 ar b 0))
  (Punpckhqdq, [a, o2]) -> reading o2 (\b -> shuffled64 (at64 ar a 1) (at64 ar b 1))
  (Shufps, [a, o2, I k _]) -> reading o2 (\b -> shuffled32 [at32 ar a (pick k 0), at32 ar a (pick k 1), at32 ar b (pick k 2), at32 ar b (pick k 3)])
  (Pshufd, [_, o2, I k _]) -> reading o2 (\b -> shuffled32 [ at32 ar b (pick k i) | i <- [0 .. 3] ])
  (Shufpd, [a, o2, I k _]) -> reading o2 (\b -> shuffled64 (at64 ar a (fromInteger k .&. 1)) (at64 ar b (fromInteger k `shiftR` 1 .&. 1)))

  -- conversions -------------------------------------------------------------
  (Cvtsi2ss, [V x, b]) -> Just [Set (low x) (fromInt (integer ar b))]
  (Cvtsi2sd, [V x, b]) -> Just [Set (xmmLow x) (Un (FpTo S64ToF64) (integer ar b))]
  (Cvttss2si, [a, b]) -> Just (wrInt ar a (toDouble (at32 ar b 0)))
  (Cvttsd2si, [a, b]) -> Just (wrInt ar a (at64 ar b 0))
  (Cvtss2sd, [V x, b]) -> Just [Set (xmmLow x) (toDouble (at32 ar b 0))]
  (Cvtsd2ss, [V x, b]) -> Just [Set (low x) (toSingle (at64 ar b 0))]
  (Cvtps2pd, [_, b]) -> shuffled64 (toDouble (at32 ar b 0)) (toDouble (at32 ar b 1))
  (Cvtdq2pd, [_, b]) -> shuffled64 (Un (FpTo S64ToF64) (SExt (at32 ar b 0))) (Un (FpTo S64ToF64) (SExt (at32 ar b 1)))
  (Cvtpd2ps, [_, b]) -> shuffled32 [toSingle (at64 ar b 0), toSingle (at64 ar b 1), k_ 0, k_ 0]
  (Cvttpd2dq, [_, b]) -> shuffled32 [toInt32 (at64 ar b 0), toInt32 (at64 ar b 1), k_ 0, k_ 0]
  (Cvtdq2ps, [_, b]) -> shuffled32 [ fromInt (SExt (at32 ar b i)) | i <- [0 .. 3] ]
  (Cvttps2dq, [_, b]) -> shuffled32 [ toInt32 (toDouble (at32 ar b i)) | i <- [0 .. 3] ]
  (Cvtss2si, _) -> Nothing
  (Cvtsd2si, _) -> Nothing
  (Cvtps2dq, _) -> Nothing
  (Cvtpd2dq, _) -> Nothing

  -- integers ----------------------------------------------------------------
  (Psrld, [V x, I k _]) -> Just [ Set r (Shift Shr (RegE r) (n8 k)) | r <- xmmSingles x ]
  (Psrad, [V x, I k _]) -> Just [ Set r (Shift Sar (RegE r) (n8 k)) | r <- xmmSingles x ]
  (Pslld, [V x, I k _]) -> Just [ Set r (Shift Shl (RegE r) (n8 k)) | r <- xmmSingles x ]
  (Psrlq, [V x, I k _]) -> Just [ Set r (Shift Shr (RegE r) (n8 k)) | r <- [xmmLow x, xmmHigh x] ]
  (Psllq, [V x, I k _]) -> Just [ Set r (Shift Shl (RegE r) (n8 k)) | r <- [xmmLow x, xmmHigh x] ]
  (Psrldq, [V x, I k _]) ->
    let (l, h) = across Shr Shl k (RegE (xmmLow x)) (RegE (xmmHigh x)) in Just [Set (xmmLow x) l, Set (xmmHigh x) h]
  (Pslldq, [V x, I k _]) ->
    let (h, l) = across Shl Shr k (RegE (xmmHigh x)) (RegE (xmmLow x)) in Just [Set (xmmHigh x) h, Set (xmmLow x) l]
  (Paddd, [V x, b]) -> Just (each32 ar x b (Bin Add))
  (Psubd, [V x, b]) -> Just (each32 ar x b (Bin Sub))
  (Paddq, [V x, b]) -> Just (each64 ar x b (Bin Add))
  (Psubq, [V x, b]) -> Just (each64 ar x b (Bin Sub))
  (Pcmpeqd, [V x, b]) -> Just (each32 ar x b (\u v -> mask (Rel Eq u v)))
  (Pcmpgtd, [V x, b]) -> Just (each32 ar x b (\u v -> mask (Rel Lt v u)))
  (Pmuludq, [a, b]) -> shuffled64 (Bin Mul (ZExt (at32 ar a 0)) (ZExt (at32 ar b 0))) (Bin Mul (ZExt (at32 ar a 2)) (ZExt (at32 ar b 2)))
  (Movmskps, [a, b]) -> Just (wr ar a (signs [ at32 ar b i | i <- [0 .. 3] ] 31))
  (Movmskpd, [a, b]) -> Just (wr ar a (signs [ lo SW32 (Shift Shr (at64 ar b i) (n8 32)) | i <- [0, 1] ] 31))
  (_, _) -> Nothing
  where
    copied = case ops of
      [V x, V y] -> Just [Set (xmmLow x) (RegE (xmmLow y)), Set (xmmHigh x) (RegE (xmmHigh y))]
      [V x, b] -> Just [Set (xmmLow x) (at64 ar b 0), Set (xmmHigh x) (at64 ar b 1)]
      [M m, V y] -> Just [Store (addrOf ar m) (RegE (xmmLow y)), Store (place ar m 8) (RegE (xmmHigh y))]
      _ -> Nothing
    lowHalf = case ops of
      [V x, b] -> Just [Set (xmmLow x) (at64 ar b 0)]
      [a, V y] -> Just (wr ar a (RegE (xmmLow y)))
      _ -> Nothing
    highHalf = case ops of
      [V x, b] -> Just [Set (xmmHigh x) (at64 ar b 0)]
      [a, V y] -> Just (wr ar a (RegE (xmmHigh y)))
      _ -> Nothing
    -- new values for the parts of the first operand, all read before any
    -- is written
    shuffled32 es = case ops of
      V x : _ -> Just ([ Set (single i) e | (i, e) <- zip [0 ..] es ]
                       ++ [ Set r (RegE (single i)) | (i, r) <- zip [0 ..] (xmmSingles x) ])
      _ -> Nothing
    shuffled64 l h = case ops of
      V x : _ -> Just [ Set (double 0) l, Set (double 1) h
                      , Set (xmmLow x) (RegE (double 0)), Set (xmmHigh x) (RegE (double 1)) ]
      _ -> Nothing
    -- the second operand of a shuffle, which may use a part of it twice: one
    -- in memory is read first
    reading b@(M _) k = ([Set (double 2) (at64 ar b 0), Set (double 3) (at64 ar b 1)] ++) <$> k loadedFirst
    reading b k = k b
    pick k i = fromInteger k `shiftR` (2 * i) .&. 3

-- ---------------------------------------------------------------------------
-- Operands

low :: Int -> Reg 'W32
low n = case xmmSingles n of { r : _ -> r; [] -> single 0 }

-- | All but the lowest single becomes 0.
zero32 :: Int -> [Stmt]
zero32 x = [ Set r (k_ 0) | r <- take 1 (drop 1 (xmmSingles x)) ] ++ [Set (xmmHigh x) (k_ 0)]

-- | Not a register of the CPU: where a memory operand is read to.
loadedFirst :: Op
loadedFirst = V (-1)

-- | The i-th single of an operand.
at32 :: Arch n -> Op -> Int -> Expr 'W32
at32 ar o i = case o of
  V (-1) -> RegE (single (4 + i))
  V n | r : _ <- drop i (xmmSingles n) -> RegE r
  M m -> MemE (place ar m (4 * toInteger i))
  _ -> Unk "operand?"

-- | Its i-th double.
at64 :: Arch n -> Op -> Int -> Expr 'W64
at64 ar o i = case o of
  V (-1) -> RegE (double (2 + i))
  V n -> RegE (if i == 0 then xmmLow n else xmmHigh n)
  M m -> MemE (place ar m (8 * toInteger i))
  _ -> Unk "operand?"

-- | The address of a part of a memory operand.
place :: Arch n -> MemX -> Integer -> Expr n
place ar m 0 = addrOf ar m
place ar m k = withKnown (arW ar) (Bin Add (addrOf ar m) (k_ k))

-- | 64 bits of a general or an xmm register, or of memory.
scalar64 :: Arch n -> Op -> Expr 'W64
scalar64 ar o = case o of
  V _ -> at64 ar o 0
  _   -> rd ar SW64 o

-- | A signed integer operand of 32 or 64 bits.
integer :: Arch n -> Op -> Expr 'W64
integer ar b | sizeOf b == 64 = rd ar SW64 b
          | otherwise      = SExt (rd ar SW32 b)

-- | Write a double, made an integer of the size written.
wrInt :: Arch n -> Op -> Expr 'W64 -> [Stmt]
wrInt ar a e | sizeOf a == 64 = wr ar a (Un (FpTo F64ToS64) e)
          | otherwise      = wr ar a (toInt32 e)

toInt32 :: Expr 'W64 -> Expr 'W32
toInt32 = lo SW32 . Un (FpTo F64ToS32)

toDouble :: Expr 'W32 -> Expr 'W64
toDouble = Un (FpTo F32ToF64) . ZExt

toSingle :: Expr 'W64 -> Expr 'W32
toSingle = lowest . Un (FpTo F64ToF32)

fromInt :: Expr 'W64 -> Expr 'W32
fromInt = lowest . Un (FpTo S64ToF32)

lowest :: Expr 'W64 -> Expr 'W32
lowest = lo SW32

-- ---------------------------------------------------------------------------
-- Operations on the parts

each32 :: Arch n -> Int -> Op -> (Expr 'W32 -> Expr 'W32 -> Expr 'W32) -> [Stmt]
each32 ar x b f = [ Set r (f (RegE r) (at32 ar b i)) | (i, r) <- zip [0 ..] (xmmSingles x) ]

each64 :: Arch n -> Int -> Op -> (Expr 'W64 -> Expr 'W64 -> Expr 'W64) -> [Stmt]
each64 ar x b f = [ Set r (f (RegE r) (at64 ar b i)) | (i, r) <- [(0, xmmLow x), (1, xmmHigh x)] ]

-- | An operation on the parts a format names. It may read its second
-- operand more than once, so one in memory is read first.
perPart :: Arch n -> Fmt -> Int -> Op -> (Expr 'W32 -> Expr 'W32 -> Expr 'W32) -> (Expr 'W64 -> Expr 'W64 -> Expr 'W64) -> [Stmt]
perPart ar f x b on32 on64 = case f of
  SS -> take (parts 1) (concat singles)
  PS -> concat singles
  SD -> take (parts 1) (concat doubles)
  PD -> concat doubles
  where
    inMemory = case b of { M _ -> True; _ -> False }
    parts n = if inMemory then 2 * n else n
    singles = [ if inMemory then [Set (single i) (at32 ar b i), Set r (on32 (RegE r) (RegE (single i)))]
                            else [Set r (on32 (RegE r) (at32 ar b i))]
              | (i, r) <- zip [0 ..] (xmmSingles x) ]
    doubles = [ if inMemory then [Set (double i) (at64 ar b i), Set r (on64 (RegE r) (RegE (double i)))]
                            else [Set r (on64 (RegE r) (at64 ar b i))]
              | (i, r) <- [(0, xmmLow x), (1, xmmHigh x)] ]

arith :: Arch n -> Arith -> Fmt -> Int -> Op -> [Stmt]
arith ar a f x b = case a of
  FAdd  -> both (Bin (Fp Fp.FAdd)) (Bin (Fp Fp.FAdd))
  FSub  -> both (Bin (Fp Fp.FSub)) (Bin (Fp Fp.FSub))
  FMul  -> both (Bin (Fp Fp.FMul)) (Bin (Fp Fp.FMul))
  FDiv  -> both (Bin (Fp Fp.FDiv)) (Bin (Fp Fp.FDiv))
  -- the second operand, unless the first is certainly smaller (larger)
  FMin  -> both (\u v -> Sel (less u v) u v) (\u v -> Sel (less u v) u v)
  FMax  -> both (\u v -> Sel (less v u) u v) (\u v -> Sel (less v u) u v)
  FSqrt -> both (\_ v -> lowest (Un (FpTo F32Sqrt) (ZExt v))) (\_ v -> Un (FpTo F64Sqrt) v)
  where both = perPart ar f x b

less :: Expr w -> Expr w -> Expr 'W1
less = Rel (FpIs FLt)

-- | One of them is a NaN.
unordered :: Expr w -> Expr w -> Expr 'W1
unordered u v = IR.Logic IR.LOr (Not (Rel (FpIs FEq) u u)) (Not (Rel (FpIs FEq) v v))

compared :: KnownW w => Cmp -> Expr w -> Expr w -> Expr w
compared c u v = mask $ case c of
  CEq    -> Rel (FpIs FEq) u v
  CLt    -> less u v
  CLe    -> Rel (FpIs FLe) u v
  CUnord -> unordered u v
  CNeq   -> Not (Rel (FpIs FEq) u v)
  CNlt   -> Not (less u v)
  CNle   -> Not (Rel (FpIs FLe) u v)
  COrd   -> Not (unordered u v)

mask :: KnownW w => Expr 'W1 -> Expr w
mask c = Sel c (k_ (-1)) (k_ 0)

-- | COMISS and its kind: CF is below, ZF equal, and all of CF, ZF and PF
-- are set if one is a NaN. The others are cleared.
flags :: Arch n -> Fmt -> Int -> Op -> [Stmt]
flags ar f x b = case f of
  SS -> first (single 0) (at32 ar b 0) (RegE (low x))
  _  -> first (double 0) (at64 ar b 0) (RegE (xmmLow x))
  where
    first :: Reg w -> Expr w -> Expr w -> [Stmt]
    first t v u = case b of
      M _ -> Set t v : set u (RegE t)
      _   -> set u v
    set :: Expr w -> Expr w -> [Stmt]
    set u v =
      let eq = IR.Logic IR.LOr (Rel (FpIs FEq) u v) (unordered u v) in
      [ Set ccE eq
      , Set ccB (Not (Rel (FpIs FLe) v u))
      , Set ccBE (Not (less v u))
      , Set ccP (unordered u v)
      , Set ccS (k_ 0), Set ccO (k_ 0), Set ccL (k_ 0), Set ccLE eq ]

-- | On the halves: which parts matter is known when it is known what the
-- registers hold ("Disasm.Decompile.Storage").
logic :: Arch n -> Logic -> Int -> Op -> [Stmt]
logic ar l x b = case b of
  V y | y == x, l `elem` [LXor, LAndn] -> [Set (xmmLow x) (k_ 0), Set (xmmHigh x) (k_ 0)]
  M _ -> [Set (double 0) (at64 ar b 0), Set (double 1) (at64 ar b 1)] ++ on (RegE (double 0)) (RegE (double 1))
  _   -> on (at64 ar b 0) (at64 ar b 1)
  where
    on v w = [Set (xmmLow x) (op (RegE (xmmLow x)) v), Set (xmmHigh x) (op (RegE (xmmHigh x)) w)]
    op u v = case l of
      LAnd  -> Bin And u v
      LAndn -> Bin And (Un Inv u) v
      LOr   -> Bin Or u v
      LXor  -> Bin Xor u v

-- | Two halves as one number, shifted by bytes: the half the bits move out
-- of at the end, and the one they come from.
across :: ShOp -> ShOp -> Integer -> Expr 'W64 -> Expr 'W64 -> (Expr 'W64, Expr 'W64)
across along back k end start
  | k == 0 = (end, start)
  | k < 8 = (Bin Or (Shift along end (n8 (8 * k))) (Shift back start (n8 (64 - 8 * k))), Shift along start (n8 (8 * k)))
  | k < 16 = (if k == 8 then start else Shift along start (n8 (8 * (k - 8))), k_ 0)
  | otherwise = (k_ 0, k_ 0)

-- | Bytes or words (of n bits), each by the value it is in and its place
-- there, side by side from the lowest.
beside :: Integer -> [(Expr 'W64, Int)] -> Expr 'W64
beside n es = foldr1 (Bin Or)
  [ Shift Shl (Bin And (Shift Shr e (n8 (n * toInteger k))) (k_ (2 ^ n - 1))) (n8 (n * i)) | (i, (e, k)) <- zip [0 ..] es ]

-- | Those of two values in turns, from the given place on.
woven :: Integer -> Expr 'W64 -> Expr 'W64 -> Int -> Expr 'W64
woven n a b from = beside n (take (64 `div` fromInteger n) [ (v, k) | k <- [from ..], v <- [a, b] ])

-- | The given bit of each, side by side.
signs :: [Expr 'W32] -> Integer -> Expr 'W32
signs es top = foldr1 (Bin Or) [ Shift Shl (Bin And (Shift Shr e (n8 top)) (k_ 1)) (n8 i) | (i, e) <- zip [0 ..] es ]
