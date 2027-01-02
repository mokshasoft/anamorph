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

import           Data.Bits ((.&.), shiftL, shiftR)
import           Data.List (intercalate, isPrefixOf, partition)
import           Data.Maybe (isNothing, listToMaybe)
import           Data.Word (Word64, Word8)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , AsmStyle(OneStatement)
  , Assembler
        ( Assembler, asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle,
          asUnits )
  , Build(blAt, blEntry, blFlags, blSource, blSymbols)
  , Builder(Builder, bdByLink, bdHint, bdJump, bdKeeps, bdSteps)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , Operand(Field, Imm)
  , Passed(paName, paStack)
  , Piece(Name, Text)
  , Target(There)
  , inImage
  , inSlots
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
  , isaPacket = Nothing
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  , isaEntries = const []
  , isaAsm    = Just assembler
  , isaBuild  = Just builder
  }

-- | GNU's compiler, for code at addresses below 2 GB.
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      -- (.text at its address, not after it: placed by the location counter
      -- it would start where its constants' alignment allows, after the entry)
      ( [ ("at.ld", "SECTIONS { .text " ++ hex (blAt b) ++ " : { *(.text." ++ blEntry b ++ ") *(.text*) *(.rodata*) } .data : { *(.data*) *(.bss*) *(COMMON) }\n"
                    ++ "/DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) } }\n" ++ concat [ "PROVIDE(" ++ n ++ " = " ++ hex a ++ ");\n" | (n, a, _) <- blSymbols b ]) ]
      -- (the square roots are instructions; no other name is the compiler's:
      -- with -fbuiltin a function of the image that a person called abs or
      -- memcpy would be)
      , [ ["gcc", "-Os", "-std=gnu11", "-ffreestanding", "-fno-pie", "-ffunction-sections", "-fcf-protection=none", "-fno-stack-protector", "-fno-asynchronous-unwind-tables"
          , "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks", "-Dsqrt=__builtin_sqrt", "-Dsqrtf=__builtin_sqrtf", "-fno-math-errno"] ++ blFlags b ++ ["-c", blSource b, "-o", "new.o"]
        , ["ld", "-n", "-T", "at.ld", "-e", blEntry b, "new.o", "-o", "out"] ] )
    -- jmp rel32
  , bdJump = \from to ->
      let d = toInteger to - toInteger from - 5
      in if abs d >= 2 ^ (31 :: Int) then Nothing else Just (0xE9 : [ fromInteger (d `div` 256 ^ k `mod` 256) | k <- [0 .. 3 :: Int] ])
  , bdHint = const Nothing
  , bdByLink = False
  , bdKeeps = null
  }
  where hex n = "0x" ++ showHex n ""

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

-- | For GNU as. What an instruction has relative to itself that leads out
-- of the function is found in its bytes (the last four that hold the
-- distance: the decoder does not say where it was).
assembler :: Assembler
assembler = Assembler
  { asStyle = OneStatement
  , asPrologue = const [[Text ".pushsection .text,\"ax\""], [Text ".p2align 4"]]
  , asEntry = \f -> [[Text ".globl ", Name f], [Text ".type ", Name f, Text ", @function"], [Name f, Text ":"]]
  , asOutside = const []
  , asEnd = [[Text ".popsection"]]
  , asInsn = insn
  , asUnits = bytes
  , asConstants = const Nothing
  , asPassed = \ps -> let { (fs, is) = partition ("xmm" `isPrefixOf`) [ paName p | p <- ps, isNothing (paStack p) ]; ints = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] }
                       in is == take (length is) ints && (length is + length fs == length ps || length is == 6) && length fs <= 8
                          -- (above the return address)
                          && inSlots 8 8 ps
  }
  where
    bytes ws = ".byte " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
    insn goals dataName i
      | [] /= [ () | Field k _ <- insnOps i, k `elem` ["case", "swidx"] ] = Left "a jump table of whole addresses"
      | otherwise = case [ (t, Name n) | (t, There n) <- goals ] ++ [ (t, dataName t) | Just d <- [decoded i], M m <- dOps d, Just t <- [mRip m] ] of
          [] -> Right [Text (bytes raw)]
          (t, n) : _ -> case [ k | k <- [length raw - 4, length raw - 5 .. 1], take 4 (drop k raw) == distance t ] of
            k : _ -> Right ([ Text (bytes (take k raw) ++ "; .long "), n, Text (" - . - " ++ show (length raw - k)) ]
                            ++ [ Text ("; " ++ bytes (drop (k + 4) raw)) | length raw > k + 4 ])
            [] -> Left "a short jump out of the function"
      where
        raw = insnRaw i
        distance t = [ fromIntegral ((t - insnAddr i - fromIntegral (length raw)) `shiftR` s .&. 0xFF) | s <- [0, 8, 16, 24] ]

decoded :: Instruction -> Maybe D
decoded insn = decode (insnAddr insn) (\i -> fromIntegral <$> listToMaybe (drop i (insnRaw insn)))

format :: Instruction -> String
format insn = case decoded insn of
  Nothing -> ".byte 0x" ++ concatMap (\w -> showHex w "") (take 1 (insnRaw insn))
  Just d  -> formatD d ++ (let n = length [ () | Field "case" _ <- insnOps insn ] in
                           if n > 0 then " ; switch, " ++ show n ++ " cases" else "")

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
-- Entries are read while they point into the image near the jump, and up
-- to where the code near it has another table; the decompiler trims the
-- list with the bounds check that guards the switch, if there is one (a
-- compiler leaves it out where it knows the index's range).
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
          | i >= 512 || (i > 0 && (t + fromIntegral (8 * i)) `elem` others) = []
          | otherwise = case q (t + fromIntegral (8 * i)) of
              Just e | inImage img e
                     , e + 0x10000 > a, e < a + 0x10000 -> e : go (i + 1)
              _ -> []
        -- the tables after this one that code near the jump reads: the
        -- address in @jmp [idx*8+table]@ and @mov reg,[idx*8+table]@
        others = [ u | p <- [a - min a 0x4000 .. a + 0x4000], Just op <- [imgRead img p], op .&. 0xFF `elem` [0xFF, 0x8B]
                     , Just rm <- [imgRead img (p + 1)], rm .&. 0xC7 == 4, op .&. 0xFF == 0x8B || rm .&. 0xFF == 0x24
                     , Just sib <- [imgRead img (p + 2)], sib .&. 0xC7 == 0xC5
                     , Just u <- [le 4 (p + 3)], u > t, u < t + 8 * 512 ]
    -- little-endian 64-bit entry
    q = le 8
    le :: Word64 -> Word64 -> Maybe Word64
    le n p = do
      bs <- mapM (\i -> imgRead img (p + i)) [0 .. n - 1]
      pure (foldr (\b acc -> (acc `shiftL` 8) + (fromIntegral b .&. 0xFF)) 0 bs)
