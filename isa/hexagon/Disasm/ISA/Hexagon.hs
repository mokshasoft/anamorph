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
-- listing can be compared with one (isa/hexagon/tools/hexagon_check.py).
--
-- What the decompiler decodes and lifts is the whole packet ('isaPacket',
-- 'packetAt'): one 'Instruction' from its first word, all its words' operands
-- in order (each word's as 'isaDecode' gives them), and after them what the
-- core reads of a hardware loop: @Field "starts:lc0"@ (and @lc1@) with the
-- loop's start where the packet sets one up (@loop0@), @Field "ends:lc0"@
-- where it ends one ("Disasm.Decompile.CFG" then adds @Field "again:lc0"@
-- with the start). 'packetWords' reads the words back.
module Disasm.ISA.Hexagon
  ( isa
  , Pos(..)
  , slot
  , packetWords
  , packetAt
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
          isaPacket, isaSem, isaUnit )
  , Operand(Addr, Field, Imm, Reg)
  )
import           Disasm.ISA.Hexagon.Decode
  ( Insn(Insn, iExtended, iOp, iVals)
  , Packet(pkAddr, pkLoop0, pkLoop1, pkWords)
  , Slot
  , Val(VImm, VReg, VTarget)
  , decodePacket
  , packetStart
  , render
  , slotInsns
  )
import           Disasm.ISA.Hexagon.Op (Op(J2_loop0i, J2_loop0r, J2_loop1i, J2_loop1r))
import           Disasm.ISA.Hexagon.Sem (semantics)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName    = "Hexagon"
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = decodeAt
  , isaPacket  = Just packetAt
  , isaFormat  = format
  , isaSem     = Just semantics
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

-- | The word at an address, in the packet that holds it.
decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case fetch32 img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w -> Right $ case packetStart (fetch32 img) a >>= either (const Nothing) Just . decodePacket (fetch32 img) of
    Just p | Just (k, s) <- lookup a [ (pkAddr p + 4 * fromIntegral k, (k, x)) | (k, (_, x)) <- zip [0 :: Int ..] (pkWords p) ] ->
      Instruction
        { insnAddr = a, insnUnits = 4
        , insnMnemonic = intercalate "; " [ show (iOp x) | x <- slotInsns s ]
        , insnOps = wordOps p k s
        , insnRaw = halves w, insnComment = Nothing }
    _ -> dotWord a w

-- | The packet that starts at an address, as one instruction.
packetAt :: Image -> Word64 -> Either DecodeError Instruction
packetAt img a = case fetch32 img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w -> Right $ case decodePacket (fetch32 img) a of
    Right p ->
      let ws = pkWords p
          insns = [ x | (_, s) <- ws, x <- slotInsns s ]
      in Instruction
           { insnAddr = a, insnUnits = 4 * length ws
           , insnMnemonic = intercalate "; " (map (show . iOp) insns)
           , insnOps = concat [ wordOps p k s | (k, (_, s)) <- zip [0 ..] ws ]
                       ++ [ Field ("starts:" ++ lc) (toInteger t) | Insn op (VTarget t : _) _ <- insns, Just lc <- [loopOf op] ]
                       ++ [ Field "ends:lc0" 1 | pkLoop0 p ] ++ [ Field "ends:lc1" 1 | pkLoop1 p ]
           , insnRaw = concatMap (halves . fst) ws, insnComment = Nothing }
    Left _ -> dotWord a w
  where
    loopOf op | op `elem` [J2_loop0i, J2_loop0r] = Just "lc0"
              | op `elem` [J2_loop1i, J2_loop1r] = Just "lc1"
              | otherwise = Nothing

-- | A word's operands: its instructions', then where it is in its packet.
wordOps :: Packet -> Int -> Slot -> [Operand]
wordOps p k s =
  concatMap ops (slotInsns s)
    ++ [ Field "packet" (toInteger (pkAddr p)), Field "slot" (toInteger k)
       , Field "last" (if k == n - 1 then 1 else 0), Field "loop" loop ]
  where
    n = length (pkWords p)
    loop = (if pkLoop0 p then 1 else 0) + (if pkLoop1 p then 2 else 0)
    ops x = Field "insn" (toInteger (fromEnum (iOp x))) : Field "extended" (if iExtended x then 1 else 0)
            : map operand (iVals x)
    operand (VReg r) = Reg r
    operand (VImm v) = Imm v
    operand (VTarget t) = Addr t

dotWord :: Word64 -> Word32 -> Instruction
dotWord a w = Instruction
  { insnAddr = a, insnUnits = 4, insnMnemonic = ".word", insnOps = [Imm (toInteger w)]
  , insnRaw = halves w, insnComment = Nothing }

halves :: Word32 -> [Word16]
halves w = [fromIntegral (w .&. 0xFFFF), fromIntegral (w `shiftR` 16)]

-- | Where a word is in its packet.
data Pos = Pos
  { posPacket :: !Word64
  , posSlot   :: !Int
  , posLast   :: !Bool
  , posLoop0  :: !Bool
  , posLoop1  :: !Bool
  } deriving (Eq, Show)

-- | The instructions of a decoded word (two for a duplex, the high one
-- first), and where it is in its packet. 'Nothing' for a @.word@, and for a
-- packet of more than one word.
slot :: Instruction -> Maybe ([Insn], Pos)
slot i = case packetWords i of
  ([w], []) -> Just w
  _ -> Nothing

-- | The words of a packet ('packetAt') or the one word 'isaDecode' gives,
-- and the fields after them (the hardware loop's).
packetWords :: Instruction -> ([([Insn], Pos)], [Operand])
packetWords i = go [] [] (insnOps i)
  where
    go ws acc (Field "insn" op : Field "extended" e : more) =
      let (vs, rest) = break isMark more
      in go ws (Insn (toEnum (fromInteger op)) (map val vs) (e == 1) : acc) rest
    go ws acc (Field "packet" p : Field "slot" k : Field "last" l : Field "loop" m : rest)
      | not (null acc) = go ((reverse acc, Pos (fromInteger p) (fromInteger k) (l == 1) (odd m) (m >= 2)) : ws) [] rest
    go ws [] rest = (reverse ws, rest)
    go _ _ rest = ([], rest)
    isMark (Field n _) = n `elem` ["insn", "packet"]
    isMark _ = False
    val (Reg r) = VReg r
    val (Addr t) = VTarget t
    val (Imm n) = VImm n
    val _ = VImm 0

-- | As llvm-objdump prints it: @{ @ before the first word of a packet,
-- @ }@ after the last, a duplex as @high; low@. A whole packet on one line.
format :: Instruction -> String
format i = case packetWords i of
  ([], _) -> ".word 0x" ++ concat [ pad (showHex (fromIntegral w :: Int) "") | w <- reverse (insnRaw i) ]
  ([(insns, pos)], []) ->
    (if posSlot pos == 0 then "{ " else "  ")
      ++ intercalate "; " (map render insns)
      ++ (if posLast pos then " }" ++ loops pos else "")
  (ws@((_, pos) : _), _) -> "{ " ++ intercalate "; " (map render (concatMap fst ws)) ++ " }" ++ loops pos
  where
    pad s = replicate (4 - length s) '0' ++ s
    loops pos = case (posLoop0 pos, posLoop1 pos) of
      (True, True) -> "  :endloop01"
      (True, False) -> "  :endloop0"
      (False, True) -> "  :endloop1"
      _ -> ""
