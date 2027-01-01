-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | ARMv7-M Thumb-2 plugin (Cortex-M3, e.g. the STM32F103 COM board).
--
-- Byte-addressed, little-endian, instructions are one or two halfwords.
-- Decoding is in "Disasm.ISA.Thumb2.Decode"; this module adds what needs
-- context: the IT block an instruction sits in.
--
-- IT state without a sweep: 'isaDecode' is called per address (the
-- decompiler follows control flow, it does not sweep), so the decoder
-- looks back itself. An instruction is inside an IT block when one of the
-- four halfword positions before it holds an IT instruction from which
-- whole instructions step exactly onto it within the block's length. The
-- nearest such IT wins. This reproduces what a linear sweep tracks.
--
-- Text follows LLVM/capstone unified syntax, so a listing can be diffed
-- against capstone (isa/thumb2/tools/arm_check.py).
module Disasm.ISA.Thumb2
  ( isa
  , itCondAt
  , fetch
  ) where

import           Data.Bits ((.&.), (.|.), complement, shiftL, testBit)
import           Data.List (intercalate, isPrefixOf)
import           Data.Maybe (isNothing, listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , AsmStyle(OneStatement)
  , Assembler
        ( Assembler, asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle,
          asUnits )
  , Build(blAt, blEntry, blFlags, blSource, blSymbols)
  , Builder(Builder, bdHint, bdJump, bdSteps)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead, imgSpans)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , MemMode(Offset, PostIndex, PreIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Addr, Field, Imm, Mem, Raw, Reg, RegList, Rel, Shifted)
  , Passed(paName, paStack)
  , Piece(Name, Text)
  , Target(There)
  , inImage
  , inSlots
  )
import qualified Disasm.IR.Typed as T
import           Disasm.ISA.Thumb2.Decode
  ( D(dCond, dFlags, dLen, dMn, dNote, dOps, dWide)
  , Flags(S, S16)
  , condName
  , decode
  , is32
  )
import qualified Disasm.ISA.Thumb2.Mn as Mn
import qualified Disasm.ISA.Thumb2.Sem as Sem
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "Thumb2"
  , isaUnit   = ByteAddressed
  , isaEndian = LittleEndian
  , isaDecode = decodeAt
  , isaPacket = Nothing
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 2
  , isaEntries = vectors
  , isaAsm    = Just assembler
  , isaBuild  = Just builder
  }

-- | GNU's compiler. The linker must know that an address is a Thumb
-- function's, or it calls it through ARM code: a file with such symbols.
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      ( [ ("there.s", unlines ([".syntax unified", ".thumb"] ++ concat [ known s | s <- blSymbols b ]))
        -- (.text at its address, not after it: placed by the location counter
        -- it would start where its constants' alignment allows, after the entry)
        , ("at.ld", "SECTIONS { .text " ++ hex (blAt b) ++ " : { *(.text." ++ blEntry b ++ ") *(.text*) *(.rodata*) } .data : { *(.data*) *(.bss*) *(COMMON) }\n"
                    ++ "/DISCARD/ : { *(.ARM*) *(.comment) *(.note*) } }\n") ]
      , [ gcc ++ ["-Os", "-std=gnu11", "-ffreestanding", "-ffunction-sections", "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks"]
              ++ blFlags b ++ ["-c", blSource b, "-o", "new.o"]
        , gcc ++ ["-c", "there.s", "-o", "there.o"]
        , gcc ++ ["-nostdlib", "-Wl,-n", "-Wl,-T,at.ld", "-Wl,-e," ++ blEntry b, "new.o", "there.o", "-lgcc", "-o", "out"] ] )
    -- b.w
  , bdJump = \from to ->
      let d = toInteger to - toInteger from - 4
          bit n = d `div` (2 ^ (n :: Int)) `mod` 2
          s = if d < 0 then 1 else 0
          j n = 1 - (bit n + s) `mod` 2
      in if abs d >= 2 ^ (24 :: Int) - 4 || odd d then Nothing
         else Just (concatMap (\h -> [fromInteger (h `mod` 256), fromInteger (h `div` 256)])
                [ 0xF000 + s * 0x400 + d `div` 0x1000 `mod` 0x400, 0x9000 + j 23 * 0x2000 + j 22 * 0x800 + d `div` 2 `mod` 0x800 ])
  , bdHint = const Nothing
  }
  where
    gcc = ["arm-none-eabi-gcc", "-mcpu=cortex-m3", "-mthumb"]
    hex n = "0x" ++ showHex n ""
    known (n, a, function) = [".weak " ++ n] ++ (if function then [".type " ++ n ++ ",%function", ".thumb_set " ++ n ++ ", " ++ hex (a + 1)] else [n ++ " = " ++ hex a])

-- | For GNU as. A branch within the function keeps its bits.
assembler :: Assembler
assembler = Assembler
  { asStyle = OneStatement
  , asPrologue = \start -> map (: []) $ map Text
      [".pushsection .text,\"ax\"", ".syntax unified", ".thumb", ".p2align 2"] ++ [ Text ".inst.n 0xbf00" | odd (start `div` 2) ]
  , asEntry = \f -> [[Text ".thumb_func"], [Text ".globl ", Name f], [Text ".type ", Name f, Text ", %function"], [Name f, Text ":"]]
  , asOutside = const []
  , asEnd = [[Text ".popsection"]]
  , asInsn = insn
  , asUnits = \ws -> ".byte " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
  , asConstants = \i -> listToMaybe [ (fromInteger at, fromInteger at + 8) | Field "near" at <- insnOps i ]
  , asPassed = \ps -> let rs = [ paName p | p <- ps, isNothing (paStack p) ] in rs == take (length rs) ["r0", "r1", "r2", "r3"] && (length rs == length ps || length rs == 4)
                                                                         && inSlots 0 4 ps
  }
  where
    insn goals _ i
      | is "adr" || Reg "pc" `elem` drop 1 (insnOps i) = Left "it takes the address of what is near it"
      -- (the table of a TBB is among the code, and relative)
      | is "tb" = same
      | [] /= [ () | Field "case" _ <- insnOps i ] = Left "a jump table of whole addresses"
      | otherwise = case ([ n | (_, There n) <- goals ], insnRaw i) of
          ([], _) -> same
          (n : _, [h1, h2])
            | is "bl" -> Right [Text "bl ", Name n]
            -- (the condition is in the instruction, or an IT's)
            | is "b" -> Right [Text ((if testBit h2 12 then "b" else "b" ++ condName (fromIntegral ((h1 `div` 64) .&. 0xF))) ++ ".w "), Name n]
          _ -> Left "a short jump out of the function"
      where
        is m = m `isPrefixOf` insnMnemonic i
        same = Right [Text (bits (insnRaw i))]
    bits ws = case ws of
      [a, b] -> ".inst.w 0x" ++ hex4 a ++ hex4 b
      _      -> ".inst.n 0x" ++ concatMap hex4 (take 1 ws)
    hex4 w = let h = showHex w "" in replicate (4 - length h) '0' ++ h

-- | The address of a PC-relative access.
fromPc :: MemOff -> Word64 -> Word64
fromPc off a = case off of
  ImmOff True k -> base - fromIntegral k
  ImmOff _ k    -> base + fromIntegral k
  _             -> base
  where base = (a + 4) .&. complement 3

-- | Little-endian halfword at a byte address.
fetch :: Image -> Word64 -> Maybe Word16
fetch img a = do
  lo <- imgRead img a
  hi <- imgRead img (a + 1)
  pure (lo .|. (hi `shiftL` 8))

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = (\i -> i { insnOps = insnOps i ++ runOf img a }) <$> decodeOne img a

-- | Where an instruction of an IT block is one of a run with one condition
-- that writes the stack pointer: @itt cc; addcc sp, #4; popcc {.., pc}@,
-- a return on one path. Guarded one by one, the stack pointer would be two
-- offsets after the first (the frame needs one on every path), and the
-- second's guard, never taken after the first ran, a path with it. So one
-- branch on the condition goes past the run (@Field "run"@, where it ends,
-- on the first), and the others are not guarded (@Field "inrun"@). Only
-- the last in a run may change the flags: the condition is read once.
runOf :: Image -> Word64 -> [Operand]
runOf img a = case itCondAt img a of
  Just (_, p) | Just hw <- fetch img p ->
    case [ r | r <- runs (inBlock (p + 2) (len hw)), a `elem` map insnAddr r ] of
      r@(f : _ : _) : _ | any (writes isSp) r ->
        if insnAddr f == a then [Field "run" (toInteger (insnAddr (last r) + fromIntegral (insnUnits (last r))))] else [Field "inrun" 0]
      _ -> []
  _ -> []
  where
    len hw = 4 - length (takeWhile (not . testBit (hw .&. 0xF)) [0 .. 3 :: Int])
    inBlock q n
      | n <= (0 :: Int) = []
      | Right i <- decodeOne img q = i : inBlock (q + fromIntegral (insnUnits i)) (n - 1)
      | otherwise = []
    runs [] = []
    runs (i : more) = let r = i : grow i more in r : runs (drop (length r - 1) more)
    grow prev (j : more)
      | condOf j == condOf prev, not (writes isFlag prev) = j : grow j more
    grow _ _ = []
    condOf i = fst <$> itCondAt img (insnAddr i)
    writes what i = not (null [ () | T.Set r _ <- Sem.liftT i, what (T.regName r) ])
    isSp n = n == "sp"
    isFlag n = "cc." `isPrefixOf` n

decodeOne :: Image -> Word64 -> Either DecodeError Instruction
decodeOne img a = case fetch img a of
  Nothing  -> Left (DecodeError a "fetch past end of image")
  Just hw1 ->
    let mhw2 = if is32 hw1 then fetch img (a + 2) else Nothing
    in Right $ case decode a hw1 mhw2 of
         Nothing -> placeholder a hw1
         Just d  ->
           let cond = case dCond d of
                        Just c  -> Just c
                        Nothing | isIt d    -> Nothing
                                | otherwise -> fst <$> itCondAt img a
               inIt = itCondAt img a /= Nothing
           in Instruction
                { insnAddr     = a
                , insnUnits    = dLen d
                , insnMnemonic = mnemonic d inIt cond
                , insnOps      = dOps d ++ [ Field "near" (toInteger (fromPc off a)) | not (isTable d), Mem "pc" off _ <- dOps d ]
                                 ++ literal img a d ++ switchTable img a d
                                 ++ [ Field "after" (toInteger p) | not (isIt d), Just (_, p) <- [itCondAt img a] ]
                , insnRaw      = hw1 : [w | Just w <- [mhw2], dLen d == 4]
                , insnComment  = dNote d
                }
  where isIt d = case dMn d of { Mn.It _ -> True; _ -> False }
        isTable d = dMn d `elem` [Mn.Tbb, Mn.Tbh]

-- | A PC-relative load from flash: attach the value it loads, as
-- @Field "literal" v@ (shown as a "; =0x..." comment, used by the
-- semantics). Flash is read-only at run time, so the value is exact.
literal :: Image -> Word64 -> D -> [Operand]
literal img a d = case (dMn d, dOps d) of
  (mn, [_, Mem "pc" off Offset]) | Just n <- size mn ->
    let ea = fromPc off a
        rd k = fromIntegral <$> imgRead img (ea + k) :: Maybe Integer
    in case mapM rd [0 .. n - 1] of
         Just bs -> [Field "literal" (sum [b * 256 ^ i | (i, b) <- zip [0 :: Int ..] bs])]
         Nothing -> []
  _ -> []
  where size mn = lookup mn [(Mn.Ldr, 4), (Mn.Ldrh, 2), (Mn.Ldrb, 1)]

-- | TBB/TBH [pc, rm]: read the jump table that follows the instruction
-- and attach each case's target as @Field "case" t@. The table has no
-- length field; it ends where the earliest case target begins (the code
-- a compiler places right after it), capped at 256 entries.
--
-- When the bounds check right before it is the usual @cmp rm, #n@ followed
-- by @bhs@/@bhi@ to the default, that gives the exact length instead. The
-- check can also end in a jump to the table (@cmp; bhs default; b table@).
--
-- @LDR pc, [rb, rm, lsl #2]@ is a jump through a table of whole addresses,
-- when an ADR shortly before says where that is; it ends in the same way.
switchTable :: Image -> Word64 -> D -> [Operand]
switchTable img a d = case (dMn d, dOps d) of
  (Mn.Tbb, [Mem "pc" (RegOff rm _) _]) -> go 1 0 maxBound (cap rm) []
  (Mn.Tbh, [Mem "pc" (RegOff rm _) _]) -> go 2 0 maxBound (cap rm) []
  (Mn.Ldr, [Reg "pc", Mem rb (RegOff rm 2) Offset]) | (p, t) : _ <- adr rb ->
    [ Field "case" (toInteger c) | c <- addresses (t + 4 * maybe 256 id (check rm p)) t maxBound ]
  _ -> []
  where
    tbl = a + 4
    adr rb = [ (p, ((p + 4) .&. complement 3) + fromInteger n)
             | k <- [1 .. 12], let p = a - 2 * k, p < a, Just d' <- [at p], Just (r, n) <- [pcPlus d'], r == rb ]
    pcPlus d' = case (dMn d', dOps d') of
      (Mn.Adr, [Reg r, Imm n])             -> Just (r, n)
      (Mn.Addw, [Reg r, Reg "pc", Imm n])  -> Just (r, n)
      (Mn.Subw, [Reg r, Reg "pc", Imm n])  -> Just (r, negate n)
      _                                    -> Nothing
    addresses end p lim
      | p >= end || p >= lim = []
      | otherwise = case word p of
          Just w | odd w, t <- w - 1, inImage img t, t + 0x10000 > a, t < a + 0x10000 ->
            t : addresses end (p + 4) (if t > p then min lim t else lim)
          _ -> []
    word p = do { lo <- fetch img p; hi <- fetch img (p + 2); pure (fromIntegral lo + 0x10000 * fromIntegral hi) }
    cap rm = case (check rm a, [ check rm s | s <- jumpsHere ]) of
      (Just n, _)                                 -> n
      (_, ns@(_ : _)) | Just ks <- sequence ns -> maximum ks
      _                                           -> 256
    -- unconditional jumps to the table's instruction, from shortly before it
    jumpsHere = [ s | k <- [1 .. 128], let s = a - 2 * k, s < a, Just b <- [at s]
                    , dMn b == Mn.B, dLen b == 2, dCond b == Nothing, dOps b == [Addr a] ]
    -- the bounds check that ends right before an address
    check rm s = case [ if c == 8 then n + 1 else n
                  | p <- [s - 2, s - 4], Just b <- [at p], dMn b == Mn.B, fromIntegral (dLen b) == s - p
                  , Just c <- [dCond b], c `elem` [2, 8]
                      , q <- [p - 2, p - 4], Just k <- [at q], dMn k == Mn.Cmp, fromIntegral (dLen k) == p - q
                      , [Reg r, Imm n] <- [dOps k], r == rm ] of
               (n : _) | n > 0 -> Just (fromInteger n)
               _ -> Nothing
    at p = do { h1 <- fetch img p; decode p h1 (fetch img (p + 2)) }
    go :: Word64 -> Word64 -> Word64 -> Word64 -> [Word64] -> [Operand]
    go sz i lim lenLim acc
      | i >= lenLim || (lenLim == 256 && tbl + i * sz >= lim) = [Field "case" (toInteger t) | t <- reverse acc]
      | otherwise = case entry sz (tbl + i * sz) of
          Nothing -> [Field "case" (toInteger t) | t <- reverse acc]
          Just e  -> let t = tbl + 2 * e in go sz (i + 1) (min lim t) lenLim (t : acc)
    entry 1 p = fromIntegral <$> imgRead img p
    entry _ p = do { lo <- imgRead img p; hi <- imgRead img (p + 1); pure (fromIntegral lo + 256 * fromIntegral hi) }

-- | The handlers in the vector table an image starts with: the initial
-- stack pointer, then addresses of code, or 0.
vectors :: Image -> [Word64]
vectors img = case imgSpans img of
  (b, _) : _ | Just sp <- word b, sp >= 0x20000000, sp < 0x20100000, sp .&. 3 == 0 ->
    S.toList (S.fromList [ v - 1 | Just v <- takeWhile (maybe False table) [ word (b + 4 * i) | i <- [1 .. 255] ], v /= 0 ])
  _ -> []
  where
    table v = v == 0 || odd v && inImage img (v - 1)
    word p = do { lo <- fetch img p; hi <- fetch img (p + 2); pure (fromIntegral lo + 0x10000 * fromIntegral hi :: Word64) }

-- | Unknown or UNDEFINED encodings: one halfword, as capstone's skipdata.
placeholder :: Word64 -> Word16 -> Instruction
placeholder a hw = Instruction
  { insnAddr = a, insnUnits = 2, insnMnemonic = ".byte"
  , insnOps = [Raw (hexB (hw .&. 0xFF) ++ ", " ++ hexB (hw `div` 256))]
  , insnRaw = [hw], insnComment = Nothing }
  where hexB b = "0x" ++ (if b < 16 then "0" else "") ++ showHex b ""

-- | Condition imposed by an enclosing IT block, if any, and the address of
-- the IT. That there is one is a guess, as data or the second half of an
-- instruction can look like it: who follows the code from a function's
-- entry knows (@Field "after"@, 'Disasm.Decompile.CFG.liftInsns').
-- The IT is up to 14 bytes back: itself, and three 4-byte instructions.
itCondAt :: Image -> Word64 -> Maybe (Int, Word64)
itCondAt img a = firstJust [ fromIt p | k <- [1 .. 7 :: Int], let p = a - fromIntegral (2 * k)
                                       , p < a, inImage img p ]
  where
    fromIt p = do
      hw <- fetch img p
      let fc = fromIntegral ((hw `div` 16) .&. 0xF) :: Int
          mask = fromIntegral (hw .&. 0xF) :: Int
      if hw .&. 0xFF00 /= 0xBF00 || mask == 0 then Nothing else do
        let len = 4 - length (takeWhile (not . testBit mask) [0 .. 3])
        idx <- walk (p + 2) 0
        if idx >= len then Nothing else
          let b = if idx == 0 then testBit fc 0 else testBit mask (4 - idx)
          in Just ((fc .&. 0xE) .|. (if b then 1 else 0), p)
    -- count whole instructions from q until a; must land exactly on a
    walk q n
      | q == a    = Just n
      | q > a     = Nothing
      | otherwise = do
          hw <- fetch img q
          walk (q + (if is32 hw then 4 else 2)) (n + 1 :: Int)
    firstJust xs = case [x | Just x <- xs] of { (x:_) -> Just x; [] -> Nothing }

mnemonic :: D -> Bool -> Maybe Int -> String
mnemonic d inIt cond =
  Mn.mnText (dMn d)
  ++ (case dFlags d of { S -> "s"; S16 | not inIt -> "s"; _ -> "" })
  ++ maybe "" condName cond
  ++ (if dWide d then ".w" else "")

-- | capstone's operand text.
format :: Instruction -> String
format insn = insnMnemonic insn ++ " " ++ intercalate ", " (map (fmtOp dual) ops) ++ lit
  where
    ops = [o | o <- insnOps insn, not (isLit o)]
    lit = concat [" ; =0x" ++ showHex v "" | Field "literal" v <- insnOps insn]
          ++ (case [() | Field "case" _ <- insnOps insn] of { [] -> ""; cs -> " ; switch, " ++ show (length cs) ++ " cases" })
    isLit (Field "literal" _) = True
    isLit (Field "case" _)    = True
    isLit (Field "after" _)   = True
    isLit (Field "near" _)    = True
    isLit (Field "run" _)     = True
    isLit (Field "inrun" _)   = True
    isLit _                   = False
    dual = take 3 (insnMnemonic insn) `elem` ["ldr", "str"] && take 1 (drop 3 (insnMnemonic insn)) == "d"

-- | @dual@: LDRD/STRD print a negative offset in hex even below 10.
fmtOp :: Bool -> Operand -> String
fmtOp dual o = case o of
  Reg x           -> x
  Imm n           -> immS n
  Addr t          -> "#0x" ++ showHex t ""
  Rel n           -> immS n
  Field n v       -> n ++ "=" ++ show v
  Shifted x "rrx" _ -> x ++ ", rrx"
  Shifted x k n   -> x ++ ", " ++ k ++ " #" ++ show n
  RegList rs      -> "{" ++ intercalate ", " rs ++ "}"
  Mem b off mode  -> case mode of
    Offset    -> "[" ++ b ++ offS off ++ "]"
    PreIndex  -> "[" ++ b ++ offS off ++ "]!"
    PostIndex -> "[" ++ b ++ "]" ++ offS off
  Raw s           -> s
  where
    offS NoOff          = ""
    offS (ImmOff True n) | dual = ", #-0x" ++ showHex n ""
    offS (ImmOff neg n) = ", " ++ (if neg then "#-" ++ drop 1 (immS n) else immS n)
    offS (RegOff x 0)   = ", " ++ x
    offS (RegOff x k)   = ", " ++ x ++ ", lsl #" ++ show k

-- | capstone prints immediates above 9 in hex.
immS :: Integer -> String
immS n
  | n < 0     = "#-" ++ drop 1 (immS (negate n))
  | n > 9     = "#0x" ++ showHex n ""
  | otherwise = '#' : show n
