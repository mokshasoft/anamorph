-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Qualcomm Hexagon (scalar core, V79 with audio and CABAC; no HVX): the
-- decoder only, so far (plans/0.10-arm-and-hexagon.md, section 3).
--
-- Byte-addressed, little-endian, every word 4 bytes. The unit of decoding
-- is the packet ("Disasm.ISA.Hexagon.Decode"), but the core decodes one
-- 'Instruction' per address. So 'isaDecode' at an address finds the packet
-- that holds it (by the parse bits of the words before it, as the Thumb-2
-- decoder finds its IT block), decodes all of it, and gives the word at
-- that address with what the packet says attached: as operands after its
-- own, @Field "packet"@ (the packet's address), @"slot"@ (the word's place
-- in it), @"last"@ (1 on its last word) and @"loop"@ (bit 0: it ends the
-- inner hardware loop, bit 1: the outer one). A duplex word is one
-- 'Instruction' with both halves, the high one first; each half starts with
-- @Field "insn"@ (its 'Op') and @Field "extended"@. 'slot' reads all of it
-- back.
--
-- A word of a packet that does not decode is a @.word@, and so is every
-- other word of that packet: nothing in it is known to run.
--
-- The text is LLVM's (llvm-objdump), packet braces included, so that a
-- listing can be compared with one (isa-hexagon/tools/hexagon_check.py).
module Disasm.ISA.Hexagon
  ( isa
  , Pos(..)
  , slot
  , fetch32
  ) where

import           Data.Bits ((.&.), (.|.), shiftL, shiftR)
import           Data.List (intercalate)
import           Data.Word (Word16, Word32, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaSem, isaUnit )
  , Operand(Addr, Field, Imm, Reg)
  )
import           Disasm.ISA.Hexagon.Decode
  ( Insn(Insn, iExtended, iOp, iVals)
  , Packet(pkAddr, pkLoop0, pkLoop1, pkWords)
  , Val(VImm, VReg, VTarget)
  , decodePacket
  , packetStart
  , render
  , slotInsns
  )
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName    = "Hexagon"
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = decodeAt
  , isaFormat  = format
  , isaSem     = Nothing
  , isaAlign   = 4
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }

-- | The little-endian word at an address.
fetch32 :: Image -> Word64 -> Maybe Word32
fetch32 img a = do
  bs <- mapM (imgRead img) [a, a + 1, a + 2, a + 3]
  pure (foldr (\b acc -> acc `shiftL` 8 .|. fromIntegral b) 0 bs)

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case fetch32 img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w -> Right $ case packetStart (fetch32 img) a >>= either (const Nothing) Just . decodePacket (fetch32 img) of
    Just p | Just (i, (_, s)) <- lookup a [ (pkAddr p + 4 * fromIntegral k, (k, x)) | (k, x) <- zip [0 :: Int ..] (pkWords p) ] ->
      let n = length (pkWords p)
          loop = (if pkLoop0 p then 1 else 0) + (if pkLoop1 p then 2 else 0)
          insns = slotInsns s
      in Instruction
           { insnAddr = a, insnUnits = 4
           , insnMnemonic = intercalate "; " [ show (iOp x) | x <- insns ]
           , insnOps = concatMap ops insns
                       ++ [ Field "packet" (toInteger (pkAddr p)), Field "slot" (toInteger i)
                          , Field "last" (if i == n - 1 then 1 else 0), Field "loop" loop ]
           , insnRaw = halves w, insnComment = Nothing }
    _ -> Instruction
           { insnAddr = a, insnUnits = 4, insnMnemonic = ".word", insnOps = [Imm (toInteger w)]
           , insnRaw = halves w, insnComment = Nothing }
  where
    ops x = Field "insn" (toInteger (fromEnum (iOp x))) : Field "extended" (if iExtended x then 1 else 0)
            : map operand (iVals x)
    operand (VReg r) = Reg r
    operand (VImm n) = Imm n
    operand (VTarget t) = Addr t
    halves w = [fromIntegral (w .&. 0xFFFF), fromIntegral (w `shiftR` 16)] :: [Word16]

-- | Where a word is in its packet.
data Pos = Pos
  { posPacket :: !Word64
  , posSlot   :: !Int
  , posLast   :: !Bool
  , posLoop0  :: !Bool
  , posLoop1  :: !Bool
  } deriving (Eq, Show)

-- | The instructions of a decoded word (two for a duplex, the high one
-- first), and where it is in its packet. 'Nothing' for a @.word@.
slot :: Instruction -> Maybe ([Insn], Pos)
slot i = go [] (insnOps i)
  where
    go acc (Field "insn" op : Field "extended" e : more) =
      let (vs, rest) = break isMark more
      in go (Insn (toEnum (fromInteger op)) (map val vs) (e == 1) : acc) rest
    go acc [Field "packet" p, Field "slot" k, Field "last" l, Field "loop" m]
      | not (null acc) = Just (reverse acc, Pos (fromInteger p) (fromInteger k) (l == 1) (odd m) (m >= 2))
    go _ _ = Nothing
    isMark (Field n _) = n `elem` ["insn", "packet"]
    isMark _ = False
    val (Reg r) = VReg r
    val (Addr t) = VTarget t
    val (Imm n) = VImm n
    val _ = VImm 0

-- | As llvm-objdump prints it: @{ @ before the first word of a packet,
-- @ }@ after the last, a duplex as @high; low@.
format :: Instruction -> String
format i = case slot i of
  Nothing -> ".word 0x" ++ concat [ pad (showHex (fromIntegral w :: Int) "") | w <- reverse (insnRaw i) ]
  Just (insns, pos) ->
    (if posSlot pos == 0 then "{ " else "  ")
      ++ intercalate "; " (map render insns)
      ++ (if posLast pos then " }" ++ loops pos else "")
  where
    pad s = replicate (4 - length s) '0' ++ s
    loops pos = case (posLoop0 pos, posLoop1 pos) of
      (True, True) -> "  :endloop01"
      (True, False) -> "  :endloop0"
      (False, True) -> "  :endloop1"
      _ -> ""
