-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-A plugin: the A32 (ARM) instruction set, for now without VFP and
-- Advanced SIMD. Its lifter is Thumb-2's ("Disasm.ISA.ARMv7A.Sem").
--
-- Byte-addressed, little-endian, every instruction one aligned word.
-- Decoding is in "Disasm.ISA.ARMv7A.Decode"; this module adds what needs
-- the image: the value a load from near the pc loads, the cases of a jump
-- table, and the vector table. A listing can be diffed against llvm-objdump
-- (isa/armv7a/tools/a32_check.py).
--
-- 'insnRaw' holds the word's two halves, the high one first, so that the
-- listing shows the word as the manual writes it.
module Disasm.ISA.ARMv7A
  ( isa
  , fetch
  ) where

import           Data.Bits ((.&.), (.|.), shiftL, shiftR)
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead, imgSpans)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaSem, isaUnit )
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Addr, Field, Imm, Mem, Raw, Reg, RegList, Shifted)
  , inImage
  )
import           Disasm.ISA.ARMv7A.Decode
  ( D(dMn, dOps)
  , Mode(Off, Post, Pre)
  , Op(ImmD, ImmH, List, MemI, MemR, R, RBang, ShImm, Target, Txt)
  , Shift(SLsl)
  , Why(NotYet, Undefined, Unpredictable)
  , decode
  , mnemonic
  , regName
  , render
  , renderOp
  , shiftName
  )
import qualified Disasm.ISA.ARMv7A.Mn as Mn
import qualified Disasm.ISA.ARMv7A.Sem as Sem
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName    = "ARMv7A"
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = decodeAt
  , isaFormat  = format
  , isaSem     = Just Sem.semantics
  , isaAlign   = 4
  , isaEntries = vectors
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }

-- | The little-endian word at a byte address.
fetch :: Image -> Word64 -> Maybe Word32
fetch img a = do
  bs <- mapM (\k -> imgRead img (a + k)) [0 .. 3]
  pure (foldr (\b acc -> acc `shiftL` 8 .|. fromIntegral b) 0 bs)

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case fetch img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w  -> Right $ case decode a w of
    Left why -> Instruction
      { insnAddr = a, insnUnits = 4, insnMnemonic = ".word"
      , insnOps = [Raw ("0x" ++ hex8 w)], insnRaw = halves w
      , insnComment = Just (case why of
          Undefined -> "undefined"
          Unpredictable -> "unpredictable"
          NotYet -> "not decoded yet") }
    Right d -> Instruction
      { insnAddr     = a
      , insnUnits    = 4
      , insnMnemonic = mnemonic d
      , insnOps      = map operand (dOps d) ++ literal img a d ++ switchTable img a d
      , insnRaw      = halves w
      , insnComment  = Nothing
      }
  where
    halves w = [fromIntegral (w `shiftR` 16), fromIntegral (w .&. 0xFFFF)]

hex8 :: Word32 -> String
hex8 w = let h = showHex w "" in replicate (8 - length h) '0' ++ h

-- | The core's view of an operand, where it has one; else its text.
operand :: Op -> Operand
operand o = case o of
  R n -> Reg (regName n)
  RBang n -> Reg (regName n ++ "!")
  ImmH n -> Imm n
  ImmD n -> Imm n
  Target t -> Addr t
  ShImm r k n -> Shifted (regName r) (shiftName k) (toInteger n)
  List rs False -> RegList (map regName rs)
  MemI b neg n m _ -> Mem (regName b) (if n == 0 && not neg then NoOff else ImmOff neg n) (mode m)
  MemR b False i SLsl n m -> Mem (regName b) (RegOff (regName i) (toInteger n)) (mode m)
  Txt s -> Raw s
  _ -> Raw (renderOp o)
  where
    mode m = case m of { Off -> Offset; Pre -> PreIndex; Post -> PostIndex }

-- | A load from near the pc: the value it loads, as @Field "literal" v@
-- (shown as a "; =0x..." comment). Code and its constants are read-only.
literal :: Image -> Word64 -> D -> [Operand]
literal img a d = case (dMn d, dOps d) of
  (mn, [_, MemI 15 neg k Off _]) | Just n <- lookup mn [(Mn.Ldr, 4), (Mn.Ldrh, 2), (Mn.Ldrb, 1)] ->
    let ea = ((if neg then subtract (fromInteger k) else (+ fromInteger k)) (a + 8)) .&. 0xFFFFFFFF
    in case mapM (\i -> imgRead img (ea + i)) [0 .. n - 1] of
         Just bs -> [Field "literal" (sum [ toInteger b * 256 ^ i | (i, b) <- zip [0 :: Int ..] bs ])]
         Nothing -> []
  _ -> []

-- | A jump through a table of whole addresses that follows it,
-- @ldr pc, [pc, rm, lsl #2]@ (GCC puts a compare of rm with the last case,
-- and a condition, before it, and a branch to the default case after it):
-- each case's target, as @Field "case" t@. The table has no length; it
-- ends where the earliest target begins (the code a compiler places right
-- after it), at a word that is no A32 address in the image, or at 1024
-- cases.
switchTable :: Image -> Word64 -> D -> [Operand]
switchTable img a d = case (dMn d, dOps d) of
  (Mn.Ldr, [R 15, MemR 15 False _ SLsl 2 Off]) -> go (a + 8) maxBound (1024 :: Int)
  _ -> []
  where
    go p end n
      | p >= end || n == 0 = []
      | Just v <- fetch img p, let t = fromIntegral v, v .&. 3 == 0, inImage img t, t > a =
          Field "case" (toInteger t) : go (p + 4) (min end t) (n - 1)
      | otherwise = []

-- | LLVM's text, re-decoded from the word, and the literal a load loads.
format :: Instruction -> String
format insn = case (insnRaw insn, insnMnemonic insn) of
  (_, ".word") -> unwords (".word" : [ s | Raw s <- insnOps insn ]) ++ maybe "" (" ; " ++) (insnComment insn)
  ([hi, lo], _) | Right d <- decode (insnAddr insn) (fromIntegral hi `shiftL` 16 .|. fromIntegral lo) ->
    render d ++ concat [ " ; =0x" ++ showHex v "" | Field "literal" v <- insnOps insn ]
  _ -> insnMnemonic insn

-- | The handlers of a vector table at the start of the image: eight words
-- of branches, or loads of the pc from near it.
vectors :: Image -> [Word64]
vectors img = case imgSpans img of
  (b, _) : _ | hs@(_ : _) <- [ h | k <- [0 .. 7], Just h <- [handler (b + 4 * k)] ], length hs >= 4 -> hs
  _ -> []
  where
    handler p = do
      w <- fetch img p
      d <- either (const Nothing) Just (decode p w)
      case (dMn d, dOps d) of
        (Mn.B, [Target t]) | inImage img t -> Just t
        (Mn.Ldr, [R 15, MemI 15 False k Off _]) -> do
          v <- fetch img (p + 8 + fromInteger k)
          let t = fromIntegral v .&. 0xFFFFFFFE
          if inImage img t then Just t else Nothing
        _ -> Nothing
