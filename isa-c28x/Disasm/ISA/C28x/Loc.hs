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
  ) where

import           Data.Bits ((.&.), shiftR)
import           Disasm.IR.Typed
  ( BinOp(Add, Or, Sub)
  , Expr(Bin, MemE, RegE, Shift, Trunc, Unk, ZExt)
  , KnownW
  , Reg(regW)
  , ShOp(Shl)
  , Stmt(Set, Store)
  , W(W16, W32)
  , cnst
  , withKnown
  )
import           Disasm.ISA.C28x.Regs (ar, dp, r16, r32, sp, xar)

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
  in case hi2 of
       0 -> plain (LMem (Bin Or (Shift Shl (z16 dp) (k 6)) (k code)))           -- @6bit
       1 -> plain (LMem (Bin Sub (z16 sp) (k (code .&. 0x3F))))                 -- *-SP[6bit]
       3 -> plain (LMem (Bin Add (RegE (xar aaa)) (k mid3)))                    -- *+XARn[3bit]
       2 -> case mid3 of
              0 -> LocDecode [] (LMem (RegE (xar aaa))) (step (xar aaa) sz)      -- *XARn++
              1 -> LocDecode (step (xar aaa) (negate sz)) (LMem (RegE (xar aaa))) [] -- *--XARn
              2 -> plain (LMem (Bin Add (RegE (xar aaa)) (z16 (ar 0))))         -- *+XARn[AR0]
              3 -> plain (LMem (Bin Add (RegE (xar aaa)) (z16 (ar 1))))         -- *+XARn[AR1]
              4 -> plain (arRef aaa)                                             -- @XARn (loc32) / @ARn (loc16)
              5 -> plain (regRef aaa)                                            -- @ACC/@AL/... family
              7 | code == 0xBD -> LocDecode [] (LMem (z16 sp)) (step sp sz)      -- *SP++
                | code == 0xBE -> LocDecode (step sp (negate sz)) (LMem (z16 sp)) [] -- *--SP
                | otherwise    -> unresolved code
              _ -> unresolved code
       _ -> unresolved code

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
