-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Decode the C28x 8-bit @loc16@/@loc32@ addressing-mode field into
-- abstract IR references, per SPRU430F Table 5-1 (AMODE = 0, the mode the
-- C/C++ compiler uses). A location is either a register or a memory
-- address expression; auto-increment/decrement modes also yield pre/post
-- statements that modify the pointer register.
module Disasm.ISA.C28x.Loc
  ( Loc(..)
  , LocDecode(..)
  , decodeLoc
  , locRValue
  , locStore
  ) where

import Data.Bits (shiftR, (.&.))

import Disasm.IR

-- | A resolved location: a named register, or memory at an address.
data Loc = LReg !String | LMem !Expr
  deriving (Eq, Show)

-- | A decoded location plus the pointer updates its mode implies.
data LocDecode = LocDecode
  { locPre  :: ![Stmt]   -- ^ executed before the access (pre-dec)
  , locRef  :: !Loc
  , locPost :: ![Stmt]   -- ^ executed after the access (post-inc/dec)
  , locSize :: !Int      -- ^ words touched (1 = loc16, 2 = loc32)
  }

-- | Decode an 8-bit loc field. @size@ is 1 for loc16, 2 for loc32 (it
-- selects register meaning for the overlapping @10 101 xxx@ codes and the
-- auto-step amount).
decodeLoc :: Int -> Integer -> LocDecode
decodeLoc size code =
  let hi2  = code `shiftR` 6             -- bits [7:6]
      mid3 = (code `shiftR` 3) .&. 0x7   -- bits [5:3]
      aaa  = code .&. 0x7                -- bits [2:0]
      xar n = "XAR" ++ show n
      plain ref = LocDecode [] ref [] size
      step r d = [Set r (Bin Add (RegE r) (Const d))]
  in case hi2 of
       0 -> plain (LMem (Bin Or (Bin Shl (RegE "DP") (Const 6)) (Const code)))  -- @6bit
       1 -> plain (LMem (Bin Sub (RegE "SP") (Const (code .&. 0x3F))))          -- *-SP[6bit]
       3 -> plain (LMem (Bin Add (RegE (xar aaa)) (Const mid3)))                -- *+XARn[3bit]
       2 -> case mid3 of
              0 -> LocDecode [] (LMem (RegE (xar aaa))) (step (xar aaa) (toInteger size)) size   -- *XARn++
              1 -> LocDecode (step (xar aaa) (negate (toInteger size))) (LMem (RegE (xar aaa))) [] size -- *--XARn
              2 -> plain (LMem (Bin Add (RegE (xar aaa)) (RegE "AR0")))         -- *+XARn[AR0]
              3 -> plain (LMem (Bin Add (RegE (xar aaa)) (RegE "AR1")))         -- *+XARn[AR1]
              4 -> plain (LReg (if size == 2 then xar aaa else "AR" ++ show aaa)) -- @XARn / @ARn
              5 -> plain (LReg (regField size aaa))                            -- @ACC/@AL/... family
              7 | code == 0xBD -> LocDecode [] (LMem (RegE "SP")) (step "SP" (toInteger size)) size -- *SP++
                | code == 0xBE -> LocDecode (step "SP" (negate (toInteger size))) (LMem (RegE "SP")) [] size -- *--SP
                | otherwise    -> unresolved code
              _ -> unresolved code
       _ -> unresolved code

-- | The @10 101 AAA@ register family. loc32 context exposes ACC/P/XT;
-- loc16 context exposes the 16-bit halves.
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

unresolved :: Integer -> LocDecode
unresolved code =
  LocDecode [] (LMem (Unk ("loc(0x" ++ showHexI code ++ ")"))) [] 1

-- | Value read through a location.
locRValue :: LocDecode -> Expr
locRValue d = case locRef d of
  LReg r -> RegE r
  LMem a -> MemE a (16 * locSize d)

-- | Statement that writes @e@ through a location.
locStore :: LocDecode -> Expr -> Stmt
locStore d e = case locRef d of
  LReg r -> Set r e
  LMem a -> Store a (16 * locSize d) e

showHexI :: Integer -> String
showHexI n
  | n < 16    = [d n]
  | otherwise = showHexI (n `div` 16) ++ [d (n `mod` 16)]
  where d k = "0123456789abcdef" !! fromIntegral k
