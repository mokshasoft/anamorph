-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-A plugin: the A32 (ARM) instruction set, for now without VFP and
-- Advanced SIMD. Its lifter is Thumb-2's ("Disasm.ISA.ARMv7A.Sem").
--
-- Byte-addressed, little-endian, every instruction one aligned word.
-- Decoding is in "Disasm.ISA.ARMv7A.Decode"; this module adds what needs
-- the image: the value a load from near the pc loads, the cases of a jump
-- by a table, and the vector table. A listing can be diffed against llvm-objdump
-- (isa/armv7a/tools/a32_check.py).
--
-- 'insnRaw' holds the word's two halves, the high one first, so that the
-- listing shows the word as the manual writes it.
module Disasm.ISA.ARMv7A
  ( isa
  , fetch
  ) where

import           Data.Bits ((.&.), (.|.), rotateR, shiftL, shiftR, testBit)
import           Data.List (intercalate, isPrefixOf)
import           Data.Maybe (isNothing, listToMaybe)
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , AsmStyle(OneStatement)
  , Assembler
        ( Assembler, asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle,
          asUnits )
  , Build(blAt, blEntry, blFlags, blKeeps, blSource, blSymbols)
  , Builder(Builder, bdByLink, bdHint, bdJump, bdKeeps, bdSteps)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead, imgSpans)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Addr, Field, Imm, Mem, Raw, Reg, RegList, Shifted)
  , Piece(Name, Text)
  , Target(There)
  , inImage
  )
import           Disasm.ISA.ARMv7A.Decode
  ( D(dMn, dOps)
  , Mode(Off, Post, Pre)
  , Op(ImmD, ImmH, List, MemI, MemR, ModImm, R, RBang, ShImm, Target, Txt)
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
import           Disasm.ISA.Thumb2.Sem (keepable, keeping, passed)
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
  , isaAsm     = Just assembler
  , isaBuild   = Just builder
  , isaPacket  = Nothing
  }

-- | For GNU as. What an instruction reads from near itself moves with it;
-- one that takes the address of what is near it cannot be moved.
assembler :: Assembler
assembler = Assembler
  { asStyle = OneStatement
  , asPrologue = const (map ((: []) . Text) [".pushsection .text,\"ax\"", ".syntax unified", ".arm", ".p2align 2"])
  , asEntry = \f -> [[Text ".globl ", Name f], [Text ".type ", Name f, Text ", %function"], [Name f, Text ":"]]
  , asOutside = const []
  , asEnd = [[Text ".popsection"]]
  , asInsn = \goals _ i -> insn [ n | (_, There n) <- goals ] i (word i)
  , asUnits = \ws -> ".byte " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
  , asConstants = \i -> listToMaybe [ (at, at + 8) | Mem "pc" off _ <- insnOps i, Just at <- [near (insnAddr i) off] ]
  , asPassed = passed
  }
  where
    word i = foldl (\acc h -> acc * 65536 + fromIntegral h) 0 (insnRaw i) :: Word32
    near a off = case off of
      NoOff           -> Just (a + 8)
      ImmOff False k  -> Just (a + 8 + fromInteger k)
      ImmOff True k   -> Just (a + 8 - fromInteger k)
      RegOff _ _      -> Nothing
    insn outs i w
      -- (b and bl, with their condition; blx to Thumb code has none)
      | w .&. 0x0E000000 == 0x0A000000, n : _ <- outs =
          if w `shiftR` 28 == 15 then Left "a call of Thumb code"
          else Right [Text ((if testBit w 24 then "bl" else "b") ++ condition (w `shiftR` 28) ++ " "), Name n]
      | _ : _ <- outs = Left "a jump out of the function that is no b"
      -- (the cases of an add to the pc are among the code, and relative)
      | Reg "pc" : Reg "pc" : _ <- insnOps i, "add" `isPrefixOf` insnMnemonic i, cases = same
      | cases = Left "a jump table of whole addresses"
      | any ofPc (drop 1 (insnOps i)) = Left "it takes the address of what is near it"
      -- (not decoded: a load of a float from near the pc)
      | insnMnemonic i == ".word", w .&. 0x0E0F0000 == 0x0C0F0000 = Left "it reads what is near it, and is not decoded"
      | otherwise = same
      where
        cases = not (null [ () | Field "case" _ <- insnOps i ])
        same = Right [Text (".inst 0x" ++ hex8 w)]
    ofPc o = case o of
      Reg "pc"           -> True
      Shifted "pc" _ _   -> True
      Mem "pc" off _     -> isNothing (near 0 off)
      _                  -> False
    condition c = case drop (fromIntegral c) ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"] of
      n : _ -> n
      []    -> ""

-- | GNU C for the ARM instruction set, for any ARMv7-A (not all divide; the
-- flags given come after and may say more). What is in the image is named by
-- its address. It is linked with the libraries in ARM code, which are the
-- default's: those for ARMv7-A are Thumb.
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      ( [ ("there.s", unlines (".syntax unified" : ".arm" : concat [ [".weak " ++ n] ++ [ ".type " ++ n ++ ",%function" | function ] ++ [n ++ " = 0x" ++ showHex a ""]
                                                                  | (n, a, function) <- blSymbols b ] ++ fst (kept b)))
        , ("at.ld", "SECTIONS { .text 0x" ++ showHex (blAt b) "" ++ " : { *(.text." ++ snd (kept b) ++ ") *(.text*) *(.rodata*) } .data : { *(.data*) *(.bss*) *(COMMON) }\n"
                    ++ "/DISCARD/ : { *(.ARM*) *(.comment) *(.note*) } }\n") ]
      , [ cc ++ ["-Os", "-std=gnu11", "-ffreestanding", "-ffunction-sections", "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks"]
             ++ blFlags b ++ ["-c", blSource b, "-o", "new.o"]
        , cc ++ ["-c", "there.s", "-o", "there.o"]
        , ["arm-none-eabi-gcc", "-marm", "-nostdlib", "-Wl,-n", "-Wl,-T,at.ld", "-Wl,-e," ++ snd (kept b), "new.o", "there.o", "-lgcc", "-o", "out"] ] )
    -- b
  , bdJump = \from to ->
      let d = toInteger to - toInteger from - 8
          w = 0xEA000000 + d `div` 4 `mod` 0x1000000
      in if d < -0x2000000 || d >= 0x2000000 || d `mod` 4 /= 0 then Nothing
         else Just [ fromInteger (w `div` 256 ^ k `mod` 256) | k <- [0 .. 3 :: Int] ]
  , bdHint = const Nothing
  , bdByLink = False
  , bdKeeps = keepable
  }
  where
    cc = ["arm-none-eabi-gcc", "-march=armv7-a", "-marm", "-mfloat-abi=soft"]
    kept b = keeping (blKeeps b) (blEntry b)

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

-- | The jumps by a table that compilers make of a switch, each found by
-- looking back from the jump, as a sweep would see the code (nothing
-- between that writes the registers it reads, within 16 instructions):
--
-- * through a table of whole addresses: GCC's @ldr pc, [pc, ri, lsl #2]@,
--   clang's @add rb, pc, #k; ...; ldr pc, [rb, ri, lsl #2]@ and, at -O0,
--   @ldr rx, [rb, ri, lsl #2]; mov pc, rx@ (where the index is a field,
--   @Field "index" ri@, as the jump does not name it). The table has no
--   length: it ends where the earliest target after it begins (the code a
--   compiler places right after it), at a word that is no A32 address in
--   the image, or at 1024 cases. A case before the jump, as a switch in a
--   loop has for its @continue@, is one like the others: a table cut short
--   there would be a switch that silently lacks the cases after it.
-- * by a table of byte offsets (GCC): @cmp ri, #n; ...; ldr rb, =table;
--   ldrb rx, [rb, ri]; add pc, pc, rx, lsl #2@. The add jumps to the pc +
--   4 times the byte; its cases are by that byte: for each value from 0
--   to the largest in the table, where it goes, or (for one the table does
--   not have, which the jump never sees) where the first in the table goes.
--
-- Each case's target is a @Field "case" t@.
switchTable :: Image -> Word64 -> D -> [Operand]
switchTable img a d = case (dMn d, dOps d) of
  (Mn.Ldr, [R 15, MemR b False _ SLsl 2 Off]) | Just t <- base a b -> cases t
  (Mn.Mov, [R 15, R x])
    | Just (Mn.Ldr, [R x', MemR b False i SLsl 2 Off]) <- at (a - 4), x' == x, i /= x, Just t <- base (a - 4) b ->
        Field "index" (toInteger i) : cases t
  (Mn.Add, [R 15, R 15, ShImm x SLsl 2])
    | Just (Mn.Ldrb, [R x', MemR b False i SLsl 0 Off]) <- at (a - 4), x' == x, b /= i
    , Just t <- valueOf b (before (a - 4)), Just n <- bound i (before (a - 4))
    , Just bs@(b0 : _) <- mapM (\k -> imgRead img (fromInteger t + k)) [0 .. n]
    -> let vs = map toInteger bs
       in [ Field "case" (toInteger a + 8 + 4 * (if v `elem` vs then v else toInteger b0)) | v <- [0 .. maximum vs] ]
  _ -> []
  where
    cases t = go (fromInteger t) maxBound (1024 :: Int)
    go p end n
      | p >= end || n == 0 = []
      | Just v <- fetch img p, let t = fromIntegral v, v .&. 3 == 0, inImage img t =
          Field "case" (toInteger t) : go (p + 4) (if t > a then min end t else end) (n - 1)
      | otherwise = []
    -- the table's address in register b, at the instruction at p
    base p b = if b == 15 then Just (toInteger p + 8) else valueOf b (before p)
    decodeD p = fetch img p >>= either (const Nothing) Just . decode p
    at p = (\w -> (dMn w, dOps w)) <$> decodeD p
    before p = [ p - 4 * k | k <- [1 .. 16], p >= 4 * k ]
    writes r (mn, ops) = case ops of
      R r' : _ -> r' == r && mn `notElem` [Mn.Str, Mn.Strb, Mn.Strh, Mn.Strd, Mn.Cmp, Mn.Cmn, Mn.Tst, Mn.Teq]
      RBang r' : _ -> r' == r
      _ -> False
    -- the constant the nearest instruction among ps that writes r gives it:
    -- loaded from near the pc, the pc plus a constant, or by MOVW and MOVT
    valueOf r ps = case [ (p, e) | p <- ps, Just e <- [at p], writes r e ] of
      (p, (Mn.Ldr, [_, MemI 15 _ _ Off _])) : _ | Just w <- decodeD p -> case [ v | Field "literal" v <- literal img p w ] of
        [v] -> Just v
        _ -> Nothing
      (p, (Mn.Add, [_, R 15, ModImm _ k rot])) : _ -> Just (toInteger p + 8 + toInteger (rotated k rot))
      (p, (Mn.Sub, [_, R 15, ModImm _ k rot])) : _ -> Just (toInteger p + 8 - toInteger (rotated k rot))
      (p, (Mn.Movt, [_, ImmH hi])) : _ -> (\lo -> hi * 65536 + lo) <$> valueOf r (filter (< p) ps)
      (_, (Mn.Movw, [_, ImmH lo])) : _ -> Just lo
      _ -> Nothing
    rotated k rot = (fromIntegral k :: Word32) `rotateR` rot
    -- the largest index: the nearest compare of it with a constant, after
    -- the last write
    bound r ps = case [ e | p <- ps, Just e <- [at p], writes r e || isCmp r e ] of
      (Mn.Cmp, [_, ModImm _ v rot]) : _ | rot == 0, v < 256 -> Just (fromIntegral v)
      _ -> Nothing
    isCmp r (mn, ops) = mn == Mn.Cmp && take 1 ops == [R r]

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
