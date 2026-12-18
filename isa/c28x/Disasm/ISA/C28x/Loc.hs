-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, KindSignatures #-}
-- | Decode the C28x 8-bit @loc16@/@loc32@ addressing-mode field into
-- typed IR references, per SPRU430F Table 5-1 (AMODE = 0, the mode the
-- C/C++ compiler uses). A location is either a register or a memory
-- address expression; auto-increment/decrement modes also yield pre/post
-- statements that modify the pointer register.
--
-- The width is in the type: 'decodeLoc16' gives a 16-bit location,
-- 'decodeLoc32' a 32-bit one. Addresses are 32 bits (the data space is
-- 22 bits wide).
module Disasm.ISA.C28x.Loc
  ( Loc(..)
  , LocDecode(..)
  , decodeLoc16
  , decodeLoc32
  , locRValue
  , locStore
  , currentXar
  , stepCurrent
  ) where

import           Data.Bits ((.&.), shiftR)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Or, Sub)
  , Expr(Bin, MemE, RegE, Rel, Sel, Shift, Trunc, Unk, ZExt)
  , KnownW
  , Reg(regW)
  , RelOp(Eq)
  , ShOp(Shl)
  , Stmt(Set, Store)
  , W(W1, W16, W32)
  , cnst
  , withKnown
  )
import           Disasm.ISA.C28x.Regs (ar, arp, dp, r16, r32, sp, xar)

data Loc (w :: W) where
  LReg :: !(Reg w) -> Loc w
  LMem :: !(Expr 'W32) -> Loc w
  -- | A 16-bit register named by a loc32 code (@regField@'s fallback):
  -- read zero-extended, written truncated.
  LNarrow :: !(Reg 'W16) -> Loc 'W32

data LocDecode w = LocDecode
  { locPre  :: ![Stmt]   -- ^ executed before the access (pre-dec)
  , locRef  :: !(Loc w)
  , locPost :: ![Stmt]   -- ^ executed after the access (post-inc/dec)
  }

-- | The auxiliary register ARP points to. Where ARP is known, as it is after
-- any access through a register, this is that register.
currentXar :: Expr 'W32
currentXar = foldr (\n other -> Sel (isCurrent n) (RegE (xar n)) other) (RegE (xar 7)) [0 .. 6]

-- | Change the register ARP points to. (XAR0 last: the steps may read AR0.)
stepCurrent :: (Expr 'W32 -> Expr 'W32) -> [Stmt]
stepCurrent f = [ Set (xar n) (Sel (isCurrent n) (f (RegE (xar n))) (RegE (xar n))) | n <- [7, 6 .. 0] ]

isCurrent :: Integer -> Expr 'W1
isCurrent n = Rel Eq (RegE arp) (cnst n)

decodeLoc16 :: Integer -> LocDecode 'W16
decodeLoc16 code = decodeLoc 1 code (LReg . r16 . regField 1) (LReg . ar)

decodeLoc32 :: Integer -> LocDecode 'W32
decodeLoc32 code = decodeLoc 2 code reg32 (LReg . xar)
  where
    reg32 n = case regField 2 n of
      name | name `elem` ["ACC", "P", "XT"] -> LReg (r32 name)
           | take 4 name == "reg?" -> LReg (r32 name)
           | otherwise -> LNarrow (r16 name)

-- | The shared decoder: size in words, the code, and how to name the
-- register of the @ACC/AL/...@ family and the @XARn/ARn@ register at
-- this width.
decodeLoc :: Int -> Integer -> (Integer -> Loc w) -> (Integer -> Loc w) -> LocDecode w
decodeLoc size code regRef arRef =
  let hi2  = code `shiftR` 6             -- bits [7:6]
      mid3 = (code `shiftR` 3) .&. 0x7   -- bits [5:3]
      aaa  = code .&. 0x7                -- bits [2:0]
      plain ref = LocDecode [] ref []
      step :: Reg v -> Integer -> [Stmt]
      step r d = [Set r (withKnown (regW r) (Bin Add (RegE r) (cnst d)))]
      k :: Integer -> Expr 'W32
      k = cnst
      z16 :: Reg 'W16 -> Expr 'W32
      z16 = ZExt . RegE
      sz = toInteger size
      -- an access through XARn makes it the current one
      point n = [Set arp (cnst n)]
      through d = d { locPre = point aaa ++ locPre d }
      current = LocDecode [] (LMem currentXar)
      plus e = stepCurrent (\x -> Bin Add x e)
      minus e = stepCurrent (\x -> Bin Sub x e)
      -- AR0 is added with the carries going down, for the order an FFT has
      -- its data in: the upper half stays, the lower is not modelled
      reversed = stepCurrent (\x -> Bin Or (Bin And x (k 0xFFFF0000)) (ZExt (Unk "reverse_carry_add" :: Expr 'W16)))
  in case hi2 of
       0 -> plain (LMem (Bin Or (Shift Shl (z16 dp) (k 6)) (k code)))           -- @6bit
       1 -> plain (LMem (Bin Sub (z16 sp) (k (code .&. 0x3F))))                 -- *-SP[6bit]
       3 -> through $ plain (LMem (Bin Add (RegE (xar aaa)) (k mid3)))                    -- *+XARn[3bit]
       2 -> case mid3 of
              0 -> through $ LocDecode [] (LMem (RegE (xar aaa))) (step (xar aaa) sz)      -- *XARn++
              1 -> through $ LocDecode (step (xar aaa) (negate sz)) (LMem (RegE (xar aaa))) [] -- *--XARn
              2 -> through $ plain (LMem (Bin Add (RegE (xar aaa)) (z16 (ar 0))))         -- *+XARn[AR0]
              3 -> through $ plain (LMem (Bin Add (RegE (xar aaa)) (z16 (ar 1))))         -- *+XARn[AR1]
              4 -> plain (arRef aaa)                                             -- @XARn (loc32) / @ARn (loc16)
              5 | code == 0xAE || code == 0xAF -> current reversed               -- *BR0++, *BR0--
                | otherwise    -> plain (regRef aaa)                             -- @ACC/@AL/... family
              6 -> current (point aaa)                                           -- *,ARPn
              7 | code == 0xB8 -> current []                                     -- *
                | code == 0xB9 -> current (plus (k sz))                          -- *++
                | code == 0xBA -> current (minus (k sz))                         -- *--
                | code == 0xBB -> current (plus (z16 (ar 0)))                    -- *0++
                | code == 0xBC -> current (minus (z16 (ar 0)))                   -- *0--
                | code == 0xBF -> LocDecode (point 6) (LMem (RegE (xar 6))) (circularStep sz) -- *AR6%++
                | code == 0xBD -> LocDecode [] (LMem (z16 sp)) (step sp sz)      -- *SP++
                | code == 0xBE -> LocDecode (step sp (negate sz)) (LMem (z16 sp)) [] -- *--SP
              _ -> unresolved code
       _ -> unresolved code

-- | The step of @*AR6%++@ goes round a buffer: at the end, which AR1 gives,
-- back to its start.
circularStep :: Integer -> [Stmt]
circularStep sz =
  [ Set (ar 6) (Sel (Rel Eq (Bin And six (cnst 0xFF)) (Bin And (RegE (ar 1)) (cnst 0xFF)))
                    (Bin And six (cnst 0xFF00)) (Bin Add six (cnst sz))) ]
  where six = RegE (ar 6)

regField :: Int -> Integer -> String
regField 2 1 = "ACC"
regField 2 3 = "P"
regField 2 4 = "XT"
regField _ 0 = "AH"
regField _ 1 = "AL"
regField _ 2 = "PH"
regField _ 3 = "PL"
regField _ 4 = "T"
regField _ 5 = "SP"
regField _ n = "reg?" ++ show n

unresolved :: Integer -> LocDecode w
unresolved code = LocDecode [] (LMem (Unk ("loc(0x" ++ showHexI code ++ ")"))) []

locRValue :: KnownW w => LocDecode w -> Expr w
locRValue d = case locRef d of
  LReg r -> RegE r
  LMem a -> MemE a
  LNarrow r -> ZExt (RegE r)

locStore :: LocDecode w -> Expr w -> Stmt
locStore d e = case locRef d of
  LReg r -> Set r e
  LMem a -> Store a e
  LNarrow r -> Set r (Trunc e)

showHexI :: Integer -> String
showHexI n
  | n < 16    = [d n]
  | otherwise = showHexI (n `div` 16) ++ [d (n `mod` 16)]
  where d k = "0123456789abcdef" !! fromIntegral k
