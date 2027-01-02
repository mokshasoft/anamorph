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
import           Data.Char (isAlpha, isAlphaNum)
import           Data.List (intercalate, isInfixOf, nub)
import           Data.Maybe (isNothing)
import           Data.Word (Word16, Word32, Word64)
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
  , Operand(Addr, Field, Imm, Reg)
  , Passed(paName, paStack)
  , Piece(Name, Text)
  , Target(There)
  , inSlots
  )
import           Disasm.ISA.Hexagon.Decode
  ( Insn(Insn, iExtended, iOp, iVals)
  , Packet(pkAddr, pkLoop0, pkLoop1, pkWords)
  , Row(rAsm, rSpecs)
  , Slot
  , Spec(spName)
  , Val(VImm, VReg, VTarget)
  , decodePacket
  , packetStart
  , render
  , rowOf
  , slotInsns
  )
import           Disasm.ISA.Hexagon.Op
  ( Op
        ( A2_add, C4_addipc, J2_call, J2_jump, J2_jumpr, J2_loop0i, J2_loop0r, J2_loop1i,
          J2_loop1r, L4_loadri_rr, S2_allocframe, S6_allocframe_to_raw, SA1_addrx, SS2_allocframe )
  )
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
  , isaAsm     = Just assembler
  , isaBuild   = Just builder
  }

-- | For LLVM's assembler, a packet a line. It has no way to say "these
-- bits, and here the distance to that name", so of what leads out of the
-- function only a call or a jump alone in its packet can move.
assembler :: Assembler
assembler = Assembler
  { asStyle = OneStatement
  , asPrologue = const (map ((: []) . Text) [".pushsection .text,\"ax\",@progbits", ".p2align 4"])
  , asEntry = \f -> [[Text ".globl ", Name f], [Text ".type ", Name f, Text ", @function"], [Name f, Text ":"]]
  , asOutside = const []
  , asEnd = [[Text ".popsection"]]
  , asInsn = \goals _ i -> insn [ n | (_, There n) <- goals ] i (fst (packetWords i))
  , asUnits = \ws -> ".byte " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
  , asConstants = const Nothing
  , asPassed = passed
  }
  where
    insn outs i ws = case (outs, [ x | (xs, _) <- ws, x <- xs ]) of
      (_, [])                                          -> Left "it is not decoded"
      (n : _, [Insn J2_call _ _])                      -> Right [Text "{ call ", Name n, Text " }"]
      (n : _, [Insn J2_jump _ _])                      -> Right [Text "{ jump ", Name n, Text " }"]
      (_ : _, _)                                       -> Left "a call or a jump out of the function, in a packet with more"
      (_, xs) | not (null [ () | Field "case" _ <- insnOps i ]) -> Left "a jump table"
              | any (reads' "pc") xs                   -> Left "it takes the address of what is near it"
              | any (reads' "gp") xs                   -> Left "it reads by gp, which each program sets for itself"
              | otherwise                              -> Right [Text (".word " ++ intercalate ", " (wordsOf (insnRaw i)))]
    reads' r x = r `elem` identifiers (rAsm (rowOf (iOp x))) || or [ r == v || (r, v) `elem` [("pc", "c9:8"), ("gp", "c11:10")] | VReg v <- iVals x ]
    identifiers t = case dropWhile (not . isAlpha) t of
      [] -> []
      u  -> let (w, more) = span isAlphaNum u in w : identifiers more
    wordsOf hs = case hs of
      lo : hi : more -> ("0x" ++ showHex (fromIntegral hi * 65536 + fromIntegral lo :: Word32) "") : wordsOf more
      _              -> []

-- | Whether the C compiler passes these where their names say: the first
-- six words in r0 to r5, the rest on the stack.
passed :: [Passed] -> Bool
passed ps = rs == take (length rs) [ 'r' : show n | n <- [0 .. 5 :: Int] ] && (length rs == length ps || length rs == 6) && inSlots 0 4 ps
  where rs = [ paName p | p <- ps, isNothing (paStack p) ]

-- | Clang for Hexagon, by the name Qualcomm's SDK and the dev shell give
-- it. No variable goes where gp points (there is none of its own), and no
-- hardware loop is made: clang 21 counts one with several exits wrong
-- (roundtrip/run.py, @cflags_dec@).
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      ( [ ("at.ld", "SECTIONS { .text 0x" ++ showHex (blAt b) "" ++ " : { *(.text." ++ blEntry b ++ ") *(.text*) *(.rodata*) } .data : { *(.data*) *(.sdata*) *(.bss*) *(.sbss*) *(COMMON) }\n"
                    ++ "/DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) } }\n" ++ concat [ "PROVIDE(" ++ n ++ " = 0x" ++ showHex a "" ++ ");\n" | (n, a, _) <- blSymbols b ]) ]
      , [ ["hexagon-clang", "-Os", "-std=gnu11", "-ffreestanding", "-ffunction-sections", "-fno-pic", "-G0", "-fno-asynchronous-unwind-tables", "-fwrapv", "-fno-strict-aliasing"
          , "-fno-delete-null-pointer-checks", "-mllvm", "-disable-hexagon-hwloops"] ++ blFlags b ++ ["-c", blSource b, "-o", "new.o"]
        , ["hexagon-clang", "-nostartfiles", "-static", "-Wl,-n", "-Wl,-T,at.ld", "-Wl,-e," ++ blEntry b, "new.o", "-o", "out"] ] )
    -- jump, alone in its packet
  , bdJump = \from to ->
      let d = toInteger to - toInteger from
          k = d `div` 4
          w = 0x5800C000 + k `div` 0x2000 `mod` 0x200 * 0x10000 + k `mod` 0x2000 * 2
      in if d < -0x800000 || d >= 0x800000 || d `mod` 4 /= 0 then Nothing
         else Just [ fromInteger (w `div` 256 ^ n `mod` 256) | n <- [0 .. 3 :: Int] ]
  , bdHint = const Nothing
  , bdByLink = False
  , bdKeeps = null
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

-- | The packet that starts at an address, as one instruction. An address
-- inside another packet (the words before it make one that holds it) is a
-- @.word@: what its word would say from there is not what runs (a @call@
-- after its extender, read without it, goes elsewhere), and a sweep for
-- calls ("Disasm.Decompile.Program") reads every word so.
packetAt :: Image -> Word64 -> Either DecodeError Instruction
packetAt img a = case fetch32 img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w | Just s <- packetStart (fetch32 img) a, s /= a
         , Right p <- decodePacket (fetch32 img) s, a < pkAddr p + 4 * fromIntegral (length (pkWords p)) -> Right (dotWord a w)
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
                       ++ jumpTable img p
           , insnRaw = concatMap (halves . fst) ws, insnComment = Nothing }
    Left _ -> dotWord a w
  where
    loopOf op | op `elem` [J2_loop0i, J2_loop0r] = Just "lc0"
              | op `elem` [J2_loop1i, J2_loop1r] = Just "lc1"
              | otherwise = Nothing

-- | A jump by a table, as LLVM makes one of a switch:
--
-- > { rb = add(pc,##table) }
-- > { rx = memw(rb+ri<<#2) }        -- an offset from the table
-- > { rt = add(rb,rx) }
-- > { jumpr rt }
--
-- (other instructions beside them in their packets; nothing between them
-- that writes the registers they pass on). The packet of the @jumpr@ gets
-- each case's target, @Field "case" t@, from the table. How many: what the
-- bounds check before the load lets through (@cmp.gtu(ri,#n)@ on the index,
-- not written between: n + 1). Without one, its entries for as long as each
-- gives the start of a packet in the image, outside the table, and no entry
-- leads to where it has come (up to 1024; what the check never
-- lets through, "Disasm.Decompile.Tables" drops); a table longer than its
-- cases reads the words after it, and a target in the middle of a packet
-- would split the function's real packets. The packet of the load gets
-- @Field "index" 1@: the lifter keeps the index there
-- ("Disasm.ISA.Hexagon.Sem"), which the jump no longer has. Both are found
-- from the jump, looking back over eight packets; the table's address may
-- be from further back ('baseReach': set up once, before a loop).
jumpTable :: Image -> Packet -> [Operand]
jumpTable img p =
  [ Field "case" (toInteger t) | Just (_, base, bound) <- [tableOf img p], t <- entries base bound ]
    ++ [ Field "index" 1 | or [ True | Insn L4_loadri_rr _ _ <- insnsOf p ]
                           , any (\q -> fmap (\(a, _, _) -> a) (tableOf img q) == Just (pkAddr p)) (following tableReach p) ]
  where
    entries base bound = go base (maybe 1024 id bound) maxBound
      where
        -- (up to the nearest code after the table that an entry leads to)
        go e n code
          | n == 0 || (bound == Nothing && e >= code) = []
          | Just w <- fetch32 img e
          , let t = (base + fromIntegral w) .&. 0xFFFFFFFF
          , t .&. 3 == 0, Just _ <- fetch32 img t
          , bound /= Nothing || isCode e t = t : go (e + 4) (n - 1) (if t > e then min code t else code)
          | otherwise = []
        -- the start of a packet, and not in the table
        isCode e t = (t < base || t > e) && packetStart (fetch32 img) t == Just t
                     && either (const False) (const True) (decodePacket (fetch32 img) t)
    following k q
      | k == 0 = []
      | otherwise = case decodePacket (fetch32 img) (pkAddr q + 4 * fromIntegral (length (pkWords q))) of
          Right q' -> q' : following (k - 1) q'
          Left _ -> []

-- | How many packets before its jump a table's load may be. The jump looks
-- back so far for the load, and the load as far ahead for the jump: if it
-- did not find it, the jump would read the index of a switch before.
tableReach :: Int
tableReach = 8

-- | How many packets before the load the table's address may be made. So
-- far back, the nearest write of the register need not be the one that
-- reaches the load: the address counts if the function puts no other one
-- in that register.
baseReach :: Int
baseReach = 1024

-- | The load of a jump by a table ('jumpTable'), from the packet of its
-- @jumpr@: the load's packet, the table's address, and how many entries the
-- bounds check before lets through, if one is found.
tableOf :: Image -> Packet -> Maybe (Word64, Word64, Maybe Int)
tableOf img p = do
  t <- case [ r | Insn J2_jumpr [VReg r] _ <- insnsOf p, r /= "r31" ] of { [r] -> Just r; _ -> Nothing }
  (_, addI, rest1) <- nearest [t] (before tableReach (pkAddr p))
  srcs <- case addI of
    Insn A2_add [VReg _, VReg s1, VReg s2] _ -> Just [s1, s2]
    Insn SA1_addrx vs _ -> Just [ v | VReg v <- vs ]
    _ -> Nothing
  (loadA, loadI, rest2) <- nearest srcs rest1
  (b, i) <- case loadI of
    Insn L4_loadri_rr [VReg d, VReg rb, VReg ri, VImm 2] _ | d `elem` srcs, rb `elem` srcs, d /= rb -> Just (rb, ri)
    _ -> Nothing
  base <- case nearest [b] rest2 of
    Just (pcA, pcI, _) -> pcOf b (pcA, pcI)
    Nothing -> case nub [ x | q <- functionAt loadA, y <- insnsOf q, Just x <- [pcOf b (pkAddr q, y)] ] of
      [x] | Just (pcA, pcI, _) <- nearest [b] (before baseReach loadA), pcOf b (pcA, pcI) == Just x -> Just x
      _ -> Nothing
  Just (loadA, base, guard i rest2)
  where
    -- rb = add(pc,##k)
    pcOf b (a, x) = case x of
      Insn C4_addipc [VReg d, VImm k] _ | d == b -> Just ((a + fromInteger k) .&. 0xFFFFFFFF)
      _ -> Nothing
    -- the packets around an address, as far as where a frame is made
    functionAt a = upTo (before baseReach a) ++ takeWhile (not . makesFrame) (after baseReach a)
    upTo qs = case break makesFrame qs of { (xs, x : _) -> xs ++ [x]; (xs, []) -> xs }
    makesFrame q = or [ iOp x `elem` [S2_allocframe, SS2_allocframe, S6_allocframe_to_raw] | x <- insnsOf q ]
    after k a
      | k == 0 = []
      | otherwise = case decodePacket (fetch32 img) a of
          Right q -> q : after (k - 1 :: Int) (a + 4 * fromIntegral (length (pkWords q)))
          Left _ -> []
    -- the nearest compare of the index, unsigned, with a constant, before
    -- anything writes it (a compare in the load's packet reads it as before)
    guard i ps = case [ n | q <- takeWhile (not . any ((i `elem`) . writes) . insnsOf) ps, Just n <- map (gtu i) (insnsOf q) ] of
      n : _ | n >= 0, n < 4096 -> Just (fromInteger n + 1)
      _ -> Nothing
    gtu i x
      | "cmp.gtu(" `isInfixOf` rAsm (rowOf (iOp x)) = case dropWhile (/= VReg i) (iVals x) of
          VReg _ : VImm n : _ -> Just n
          _ -> Nothing
      | otherwise = Nothing
    before k a
      | k == 0 || a < 4 = []
      | otherwise = case packetStart (fetch32 img) (a - 4) >>= either (const Nothing) Just . decodePacket (fetch32 img) of
          Just q | pkAddr q < a -> q : before (k - 1) (pkAddr q)
          _ -> []
    -- the nearest packet back that writes one of the registers, the one
    -- instruction there that does, and the packets before it
    nearest rs ps = case break (any (any (`elem` rs) . writes) . insnsOf) ps of
      (_, q : more) -> case [ x | x <- insnsOf q, any (`elem` rs) (writes x) ] of
        [x] -> Just (pkAddr q, x, more)
        _ -> Nothing
      _ -> Nothing

insnsOf :: Packet -> [Insn]
insnsOf p = [ x | (_, s) <- pkWords p, x <- slotInsns s ]

-- | The registers an instruction writes (a pair: it and both halves).
writes :: Insn -> [String]
writes x = concat [ halvesOf r | (sp, VReg r) <- zip (rSpecs (rowOf (iOp x))) (iVals x), take 1 (drop 1 (spName sp)) `elem` ["d", "x", "e", "y"] ]
  where
    halvesOf r = case break (== ':') r of
      ('r' : hi, ':' : lo) -> [r, 'r' : hi, 'r' : lo]
      _ -> [r]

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
