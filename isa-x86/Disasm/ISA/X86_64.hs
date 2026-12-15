-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | x86-64 plugin: the general-purpose integer subset compilers emit.
-- Exists mainly so the decompiler can be round-trip tested with the host
-- compilers (gcc, clang) and run natively; see roundtrip/.
--
-- Byte-addressed, little-endian, variable length (1-15 bytes). Decoding
-- is in "Disasm.ISA.X86_64.Decode"; this module adds what needs the image:
-- jump tables.
module Disasm.ISA.X86_64
  ( isa
  ) where

import           Data.Bits ((.&.), shiftL)
import           Data.Word (Word64, Word8)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgBase, imgRead, imgSize)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa(Isa, isaAlign, isaDecode, isaEndian, isaFormat, isaName, isaSem, isaUnit)
  , Operand(Field, Imm)
  )
import           Disasm.ISA.X86_64.Decode
  ( D(dLen, dMn, dOps)
  , MemX(mBase, mDisp, mIdx, mRip, mSize)
  , Mn(Jmp, Mov)
  , Op(M, R)
  , decode
  , formatD
  , mnText
  )
import qualified Disasm.ISA.X86_64.Sem as Sem
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "X86_64"
  , isaUnit   = ByteAddressed
  , isaEndian = LittleEndian
  , isaDecode = decodeAt
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  }

byteAt :: Image -> Word64 -> Int -> Maybe Word8
byteAt img a i = fromIntegral <$> imgRead img (a + fromIntegral i)

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case imgRead img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just b0 -> Right $ case decode a (byteAt img a) of
    Nothing -> Instruction a 1 ".byte" [Imm (toInteger b0)] [b0] (Just "???")
    Just d  -> Instruction
      { insnAddr     = a
      , insnUnits    = dLen d
      , insnMnemonic = mnText (dMn d)
      , insnOps      = (case jumpTable img a d of
                          Just (ix, ts@(_ : _)) -> Field "index" (toInteger ix) : [ Field "case" (toInteger t) | t <- ts ]
                          _ -> [])
                         ++ [ Field "swidx" (toInteger ix) | Just ix <- [tableLoad img a d] ]
      , insnRaw      = [ w | i <- [0 .. dLen d - 1], Just w <- [imgRead img (a + fromIntegral i)] ]
      , insnComment  = Nothing
      }

format :: Instruction -> String
format insn = case decode (insnAddr insn) (\i -> fromIntegral <$> nth i (insnRaw insn)) of
  Nothing -> ".byte 0x" ++ concatMap (\w -> showHex w "") (take 1 (insnRaw insn))
  Just d  -> formatD d ++ (let n = length [ () | Field "case" _ <- insnOps insn ] in
                           if n > 0 then " ; switch, " ++ show n ++ " cases" else "")
  where nth i xs = if i < length xs then Just (xs !! i) else Nothing

-- | @mov reg,QWORD PTR [idx*8+table]@ directly followed by @jmp reg@:
-- the index register, which the semantics save for the switch.
tableLoad :: Image -> Word64 -> D -> Maybe Int
tableLoad img a d = case (dMn d, dOps d) of
  (Mov, [R r 64, M m])
    | (Nothing, Just (ix, 8), Just _, Nothing) <- (mBase m, mIdx m, mDisp m, mRip m)
    , Just j <- decode (a + fromIntegral (dLen d)) (byteAt img (a + fromIntegral (dLen d)))
    , dMn j == Jmp, [R r' 64] <- dOps j, r' == r -> Just ix
  _ -> Nothing

-- | Targets of a jump table, for an indirect jump through one:
--
--   * @jmp QWORD PTR [idx*8+table]@ (gcc/clang -O1 and up), or
--   * @mov reg,QWORD PTR [idx*8+table]@ directly followed by @jmp reg@
--     (-O0); found by trying the instruction lengths before the jmp.
--
-- Entries are read while they point into the image near the jump; the
-- decompiler trims the list with the bounds check that guards the switch.
jumpTable :: Image -> Word64 -> D -> Maybe (Int, [Word64])
jumpTable img a d = case (dMn d, dOps d) of
  (Jmp, [M m]) | Just (ix, t) <- tableOf m -> Just (ix, entries t)
  (Jmp, [R r 64]) ->
    case [ it | k <- [3 .. 8], k <= fromIntegral a
              , Just p <- [decode (a - fromIntegral k) (byteAt img (a - fromIntegral k))]
              , dLen p == k, dMn p == Mov, [R r' 64, M m] <- [dOps p], r' == r
              , Just it <- [tableOf m] ] of
      -- the index register may be the one just overwritten: the mov saved
      -- it (see 'tableLoad'); index -1 says "use that"
      ((_, t) : _) -> Just (-1, entries t)
      []           -> Nothing
  _ -> Nothing
  where
    tableOf m = case (mBase m, mIdx m, mDisp m, mRip m) of
      (Nothing, Just (ix, 8), Just t, Nothing) | mSize m == 64 -> Just (ix, fromInteger t :: Word64)
      _ -> Nothing
    entries t = go 0
      where
        go :: Int -> [Word64]
        go i
          | i >= 512 = []
          | otherwise = case q (t + fromIntegral (8 * i)) of
              Just e | e >= imgBase img, e < imgBase img + imgSize img
                     , e + 0x10000 > a, e < a + 0x10000 -> e : go (i + 1)
              _ -> []
    -- little-endian 64-bit entry
    q p = do
      bs <- mapM (\i -> imgRead img (p + i)) [0 .. 7]
      pure (foldr (\b acc -> (acc `shiftL` 8) + (fromIntegral b .&. 0xFF)) 0 bs)
