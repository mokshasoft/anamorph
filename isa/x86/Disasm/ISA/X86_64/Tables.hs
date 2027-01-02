-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What an x86 instruction means by where it is in the image: the cases of
-- a jump through a table, of 64-bit entries or 32-bit ones by the mode.
module Disasm.ISA.X86_64.Tables
  ( decodeAt
  , decoded
  , format
  ) where

import           Data.Bits ((.&.), shiftL)
import           Data.Maybe (listToMaybe)
import           Data.Word (Word64, Word8)
import           Disasm.Core
  ( DecodeError(DecodeError)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Operand(Field, Imm)
  , inImage
  )
import           Disasm.ISA.X86_64.Decode
  ( D(dLen, dMn, dOps)
  , MemX(MemX)
  , Mn(Jmp, Mov)
  , Op(M, R)
  , Seg(Flat)
  , decodeIn
  , formatD
  , mnText
  )
import           Disasm.ISA.X86_64.Mode (Mode(Long), native)
import           Numeric (showHex)

byteAt :: Image -> Word64 -> Int -> Maybe Word8
byteAt img a i = fromIntegral <$> imgRead img (a + fromIntegral i)

-- | One instruction, with what the image says of it: the cases of a jump
-- through a table.
decodeAt :: Mode -> Image -> Word64 -> Either DecodeError Instruction
decodeAt mode img a = case imgRead img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just b0 -> Right $ case decodeIn mode a (byteAt img a) of
    Nothing -> Instruction a 1 ".byte" [Imm (toInteger b0)] [b0] (Just "???")
    Just d  -> Instruction
      { insnAddr     = a
      , insnUnits    = dLen d
      , insnMnemonic = mnText (dMn d)
      , insnOps      = (case jumpTable mode img a d of
                          Just (ix, ts@(_ : _)) -> Field "index" (toInteger ix) : [ Field "case" (toInteger t) | t <- ts ]
                          _ -> [])
                         ++ [ Field "swidx" (toInteger ix) | Just ix <- [tableLoad mode img a d] ]
      , insnRaw      = [ w | i <- [0 .. dLen d - 1], Just w <- [imgRead img (a + fromIntegral i)] ]
      , insnComment  = Nothing
      }

decoded :: Mode -> Instruction -> Maybe D
decoded mode insn = decodeIn mode (insnAddr insn) (\i -> fromIntegral <$> listToMaybe (drop i (insnRaw insn)))

format :: Mode -> Instruction -> String
format mode insn = case decoded mode insn of
  Nothing -> ".byte 0x" ++ concatMap (\w -> showHex w "") (take 1 (insnRaw insn))
  Just d  -> formatD d ++ (let n = length [ () | Field "case" _ <- insnOps insn ] in
                           if n > 0 then " ; switch, " ++ show n ++ " cases" else "")

-- | @mov reg,QWORD PTR [idx*8+table]@ directly followed by @jmp reg@:
-- the index register, which the semantics save for the switch.
tableLoad :: Mode -> Image -> Word64 -> D -> Maybe Int
tableLoad mode img a d = case (dMn d, dOps d) of
  (Mov, [R r w, M m])
    | w == native mode, Just (ix, _) <- tableOf mode m
    , Just j <- decodeIn mode (a + fromIntegral (dLen d)) (byteAt img (a + fromIntegral (dLen d)))
    , dMn j == Jmp, [R r' _] <- dOps j, r' == r -> Just ix
  _ -> Nothing

-- | @[idx*8+table]@, or @*4@ in 32 bits: the index register and the
-- table's address.
tableOf :: Mode -> MemX -> Maybe (Int, Word64)
tableOf mode (MemX size Nothing (Just (ix, scale)) (Just t) Nothing (Flat _) wide)
  | size == native mode, wide == native mode, scale * 8 == size = Just (ix, fromInteger (t `mod` 2 ^ size))
tableOf _ _ = Nothing

-- | Targets of a jump table, for an indirect jump through one (written here
-- as in 64 bits):
--
--   * @jmp QWORD PTR [idx*8+table]@ (gcc/clang -O1 and up), or
--   * @mov reg,QWORD PTR [idx*8+table]@ directly followed by @jmp reg@
--     (-O0); found by trying the instruction lengths before the jmp.
--
-- Entries are read while they point into the image near the jump, and up
-- to where the code near it has another table; the decompiler trims the
-- list with the bounds check that guards the switch, if there is one (a
-- compiler leaves it out where it knows the index's range).
jumpTable :: Mode -> Image -> Word64 -> D -> Maybe (Int, [Word64])
jumpTable mode img a d = case (dMn d, dOps d) of
  (Jmp, [M m]) | Just (ix, t) <- tableOf mode m -> Just (ix, entries t)
  (Jmp, [R r w]) | w == native mode ->
    case [ it | k <- [3 .. 8], k <= fromIntegral a
              , Just p <- [decodeIn mode (a - fromIntegral k) (byteAt img (a - fromIntegral k))]
              , dLen p == k, dMn p == Mov, [R r' w', M m] <- [dOps p], r' == r, w' == w
              , Just it <- [tableOf mode m] ] of
      -- the index register may be the one just overwritten: the mov saved
      -- it (see 'tableLoad'); index -1 says "use that"
      ((_, t) : _) -> Just (-1, entries t)
      []           -> Nothing
  _ -> Nothing
  where
    size = fromIntegral (native mode `div` 8) :: Word64
    entries t = go 0
      where
        go :: Int -> [Word64]
        go i
          | i >= 512 || (i > 0 && (t + size * fromIntegral i) `elem` others) = []
          | otherwise = case le size (t + size * fromIntegral i) of
              Just e | inImage img e
                     , e + 0x10000 > a, e < a + 0x10000 -> e : go (i + 1)
              _ -> []
        -- the tables after this one that code near the jump reads: the
        -- address in @jmp [idx*8+table]@ and @mov reg,[idx*8+table]@
        others = [ u | p <- [a - min a 0x4000 .. a + 0x4000], Just op <- [imgRead img p], op .&. 0xFF `elem` [0xFF, 0x8B]
                     , Just rm <- [imgRead img (p + 1)], rm .&. 0xC7 == 4, op .&. 0xFF == 0x8B || rm .&. 0xFF == 0x24
                     , Just sib <- [imgRead img (p + 2)], sib .&. 0xC7 == (if mode == Long then 0xC5 else 0x85)
                     , Just u <- [le 4 (p + 3)], u > t, u < t + size * 512 ]
    -- a little-endian value of n bytes
    le :: Word64 -> Word64 -> Maybe Word64
    le n p = do
      bs <- mapM (\i -> imgRead img (p + i)) [0 .. n - 1]
      pure (foldr (\b acc -> (acc `shiftL` 8) + (fromIntegral b .&. 0xFF)) 0 bs)
