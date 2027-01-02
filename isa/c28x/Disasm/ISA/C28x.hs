-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | TI TMS320C28x (C2000 DSP) instruction set plugin.
--
-- The C28x is word-addressed: one address = one 16-bit word, and
-- instructions are 1 or 2 words long. Decoding is table-driven
-- ("Disasm.ISA.C28x.Tables", generated from TI SPRU430F): the first
-- entry whose fixed bits match the fetched words wins. Its length comes
-- from how many words the manual draws, so a 2-word instruction fetches
-- its second word too. Operand field bits are pulled out generically by
-- "Disasm.ISA.C28x.Pattern". RPT and the instruction it repeats are one
-- instruction here, @RPT || x@: what x does depends on it.
--
-- Anything not in the table decodes to a one-word @.word@ placeholder so
-- the sweep resynchronises on the next word rather than guessing.
module Disasm.ISA.C28x
  ( isa
  ) where

import           Data.Bits ((.&.), shiftL, shiftR)
import           Data.List (find, intercalate, isInfixOf, mapAccumL)
import qualified Data.Map.Lazy as M
import           Data.Maybe (listToMaybe, maybeToList)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(WordAddressed)
  , AsmStyle(PerLine)
  , Assembler
        ( Assembler, asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle,
          asUnits )
  , Build(blAt, blByLink, blEntry, blFlags, blKeeps, blSource, blSymbols)
  , Builder(Builder, bdByLink, bdHint, bdJump, bdKeeps, bdSteps)
  , DecodeError
  , Endian(BigEndian)
  , Image(imgSpans)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , Operand(Addr, Field, Imm, Raw, Reg, Rel)
  , Passed(paBits, paFloat, paName, paPointer, paStack)
  , Piece(Name, Text)
  , Target(Here, There)
  , imgUnit
  , imgUnitsFrom
  , inImage
  )
import qualified Disasm.ISA.C28x.Op as Op
import           Disasm.ISA.C28x.Pattern
  ( Pattern(patFixed, patLen, patMnem, patOp, patRepeat, patSyntax)
  , Repeat(Repeats)
  , extractOperands
  )
import qualified Disasm.ISA.C28x.Sem as Sem
import           Disasm.ISA.C28x.Tables (patterns)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "C28x"
  , isaUnit   = WordAddressed 16
  , isaEndian = BigEndian
    -- This image stores each 16-bit word MSB-first. Evidence: restricting
    -- to opcode patterns with >=12 fixed bits (rarely matched by chance),
    -- BE matches 21% of non-blank words vs 1.4% for LE — a 15x gap. Also
    -- the first words are bytes 00 7E 3A 57 = the 0x007E3A57 header read
    -- big-endian. (Still to confirm structurally via branch self-consistency.)
  , isaDecode = decode
  , isaPacket = Nothing
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  , isaEntries = start
  , isaAsm    = Just assembler
  , isaBuild  = Just builder
  }

-- | TI's compiler (cl2000 and lnk2000 on the PATH, C2000_C_DIR its include
-- and lib).
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      ( [ ("at.cmd", concat [ n ++ " = " ++ hex a ++ ";\n" | (n, a, _) <- blSymbols b ]
                     ++ "MEMORY { PAGE 0: ALL : origin = " ++ hex (blAt b) ++ ", length = " ++ hex (min 0x10000 (0x3fffff - blAt b)) ++ " }\n"
                     ++ "SECTIONS { GROUP : { .text:" ++ first b ++ " {} .text {} .const {} .switch {} .data {} .bss {} } > ALL PAGE 0 }\n") ]
        ++ [ ("bylink.asm", unlines (concatMap byLink (blByLink b) ++ keeping b)) | beside b ]
      , [ ["cl2000", "-v28", "-ml", "-mt", "--abi=eabi", "-O2", "--opt_for_space=3", "--c11", "--gen_func_subsections=on"] ++ blFlags b ++ ["-c", blSource b, "--output_file=new.obj"] ]
        ++ [ ["cl2000", "-v28", "-ml", "-mt", "--abi=eabi", "-c", "bylink.asm", "--output_file=bylink.obj"] | beside b ]
        ++ [ ["lnk2000", "--abi=eabi", "--entry_point=" ++ first b, "new.obj"] ++ [ "bylink.obj" | beside b ] ++ ["at.cmd", "-l", "libc.a", "-o", "out"] ] )
    -- LB
  , bdJump = \_ to -> if to > 0x3fffff then Nothing else Just [fromIntegral (0x0040 + to `div` 0x10000), fromIntegral (to `mod` 0x10000)]
    -- (a function that only calls another with what it was given: cl2000
    -- calls it that one's other name too, and lnk2000 drops its code)
  , bdHint = \e -> if "no input section is linked in" `isInfixOf` e
      then Just "the compiler made it another name of the function it calls, without code of its own: -- --opt_level=off keeps it"
      else Nothing
  , bdByLink = True
  , bdKeeps = all (`elem` map fst saves)
  }
  where
    hex n = "0x" ++ showHex n ""
    beside b = not (null (blByLink b) && null (blKeeps b))
    first b = (if null (blKeeps b) then "" else "kept_") ++ blEntry b
    -- Called by LCR, calls by FFC, which pushes no return address: what it
    -- reads on the stack is copied to where it looks for it (XAR6 passes
    -- nothing where C puts arguments). The registers stay as they are, but
    -- XAR7, which C takes to be lost at a call.
    byLink (n, a, units) =
      let k = (units + 1) `div` 2 * 2
      in ["\t.sect \".text\"", "\t.global " ++ n, n ++ ":\t.asmfunc"]
         ++ concat (replicate (k `div` 2) ["\tMOVL\tXAR6,*-SP[" ++ show (k + 2) ++ "]", "\tMOVL\t*SP++,XAR6"])
         ++ ["\tFFC\tXAR7,#" ++ hex a] ++ [ "\tSUBB\tSP,#" ++ show k | k > 0 ] ++ ["\tLRETR", "\t.endasmfunc"]
    -- What comes first if callers keep registers that a call may change: two
    -- words on the stack for each. ST0 (the overflow counter) comes back
    -- last, as the others' loads set flags.
    keeping b
      | null (blKeeps b) = []
      | otherwise =
          let f = blEntry b
              k = first b
              rs = [ s | (r, s) <- saves, r `elem` blKeeps b ]
              n = 2 * length rs
          in ["\t.sect \".text:" ++ k ++ "\"", "\t.global " ++ k ++ ", " ++ f, k ++ ":\t.asmfunc"]
             ++ concatMap fst rs ++ ["\tLCR\t#" ++ f]
             ++ concat [ snd s (n - 2 * i) | (i, s) <- zip [0 ..] rs ]
             ++ ["\tSUBB\tSP,#" ++ show n, "\tLRETR", "\t.endasmfunc"]
    saves = [ half "AL" "ACC" 0, half "AH" "ACC" 1, half "PL" "P" 0, half "PH" "P" 1 ]
            ++ [ (r, (["\tMOVL\t*SP++," ++ x], \at -> ["\tMOVL\t" ++ x ++ ",*-SP[" ++ show at ++ "]"]))
               | (r, x) <- [("ACC", "ACC"), ("P", "P"), ("XT", "XT")]
                           ++ concat [ [("XAR" ++ show i, "XAR" ++ show i), ("AR" ++ show i, "XAR" ++ show i)] | i <- [0, 4, 5, 6, 7 :: Int] ] ]
            -- (the last one pushed, so that it is on top)
            ++ [ ("cmp.ovc", (["\tPUSH\tST0", "\tADDB\tSP,#1"], const ["\tSUBB\tSP,#1", "\tPOP\tST0", "\tADDB\tSP,#2"])) ]
    half r x i = (r, (["\tMOVL\t*SP++," ++ x], \at -> ["\tMOV\t" ++ r ++ ",*-SP[" ++ show (at - i :: Int) ++ "]"]))

-- | An image starts with a jump (LB) to its first function: the boot ROM
-- does not know where that is.
start :: Image -> [Word64]
start img = [ t | (b, _) <- take 1 (imgSpans img), Right [w, low] <- [imgUnitsFrom img b 2], w .&. 0xFFC0 == 0x0040
                , let t = fromIntegral (w .&. 0x3F) * 0x10000 + fromIntegral low, inImage img t ]

-- | For TI's assembler. Long jumps and calls have whole addresses, so they
-- go by name also within the function; the others are relative.
assembler :: Assembler
assembler = Assembler
  { asStyle = PerLine
  , asPrologue = const [[Text "\t.sect \".text\""]]
  , asEntry = \f -> [[Text "\t.global ", Name f], [Name f, Text ":"]]
  , asOutside = \f -> [[Text "\t.global ", Name f]]
  , asEnd = []
  , asInsn = insn
  , asUnits = wordsOf
  , asConstants = const Nothing
    -- (as TI's compiler, EABI, does it: those of 32 and 64 bits, pointers and
    -- floats first, in order; then those of 16 in what is left of AL, AH, AR4,
    -- AR5; the others on the stack in order, each below the one before, those
    -- of 32 and 64 bits at an even address. Seen from what it compiles: there
    -- is no word of it in SPRU514.)
  , asPassed = passed
  }
  where
    passed ps = and (zipWith (\p w -> maybe (Left (paName p) == w) (\at -> Right at == w) (paStack p)) ps (placed ps))
    -- where each parameter is passed: a register or a place on the stack
    placed ps = snd (mapAccumL onStack (-3) (foldl second (foldl first [] ps) (zip [0 :: Int ..] ps)))
      where
        first acc p = acc ++ [(wide p (regs acc), p)]
        wide p taken
          | paPointer p = free ["XAR4", "XAR5"] taken
          | paFloat p = free ["R0H", "R1H", "R2H", "R3H"] taken
          | paBits p == 32 = free ["ACC"] taken
          | paBits p == 16 = Nothing
          | otherwise = Just Nothing
        second acc (i, p) = case acc !! i of
          (Nothing, _) | paBits p == 16, not (paPointer p || paFloat p) ->
            take i acc ++ [(free [ r | r <- ["AL", "AH", "AR4", "AR5"], all (`notElem` covering r) (regs acc) ] [], p)] ++ drop (i + 1) acc
          _ -> acc
        free rs taken = Just (listToMaybe [ r | r <- rs, r `notElem` taken ])
        regs acc = concatMap (maybe [] maybeToList . fst) acc
        covering r = r : [ "X" ++ r | take 2 r == "AR" ] ++ [ "ACC" | r `elem` ["AL", "AH"] ]
        onStack at (w, p) = case w of
          Just (Just r) -> (at, Left r)
          _ -> let n = (paBits p + 15) `div` 16
                   s = if n == 1 then at else ((at - toInteger n + 1) `div` 2) * 2
               in (s - 1, Right s)
    wordsOf ws = "\t.word " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
    insn goals _ i
      | [] /= [ () | Field "case" _ <- insnOps i ] = Left "a jump table of whole addresses"
      | [w, _] <- insnRaw i, (_, t) : _ <- goals, Just mn <- long w = Right [Text ("\t" ++ mn), name t]
      | (_, There _) : _ <- goals = Left "a short jump out of the function"
      | otherwise = Right [Text (wordsOf (insnRaw i))]
    name t = case t of { Here n -> Text n; There n -> Name n }
    long w = lookup (w .&. 0xFFC0) [(0x00C0, "FFC XAR7,#"), (0x0040, "LB #"), (0x0080, "LC #"), (0x7640, "LCR #")]

decode :: Image -> Word64 -> Either DecodeError Instruction
decode img addr = do
  w0 <- imgUnit img addr
  case find (matchesAt addr w0) (candidates w0) of
    Nothing  -> pure (placeholder addr w0)
    Just pat -> do
      raws <- imgUnitsFrom img addr (patLen pat)
      let insn = Instruction
            { insnAddr     = addr
            , insnUnits    = patLen pat
            , insnMnemonic = patMnem pat
            , insnOps      = extractOperands pat raws ++ jumpTable img addr w0
                             ++ [ Field "until" (toInteger (addr + 2) + toInteger (w0 .&. 0x7F)) | patMnem pat == "RPTB" ]
            , insnRaw      = raws
            , insnComment  = Just (patSyntax pat)
            }
      pure $ if patOp pat `elem` [Op.RPT_K8bit, Op.RPT_loc16] then maybe insn (Sem.repeated insn) (repeats (addr + fromIntegral (patLen pat))) else insn
  where
    -- the instruction at an address, if RPT repeats it
    repeats a = do
      w <- either (const Nothing) Just (imgUnit img a)
      pat <- find (matchesAt a w) (candidates w)
      if patRepeat pat == Repeats then either (const Nothing) Just (decode img a) else Nothing
    matchesAt a w0 p = and (zipWith fits (Just w0 : map (later a) [1 ..]) (patFixed p))
    later a i = either (const Nothing) Just (imgUnit img (a + i))
    fits w (mask, match) = mask == 0 || fmap (.&. mask) w == Just match

-- | The patterns whose first word can have this word's high byte, in the
-- table's order.
candidates :: Word16 -> [Pattern]
candidates w = M.findWithDefault [] (w `shiftR` 8) byHighByte

byHighByte :: M.Map Word16 [Pattern]
byHighByte = M.fromList [ (h, filter (fits (h `shiftL` 8)) patterns) | h <- [0 .. 255] ]
  where fits w p = and [ w .&. mask .&. 0xFF00 == match .&. 0xFF00 | (mask, match) <- take 1 (patFixed p) ]

-- | The jump table of a dense switch, as TI's compiler writes it:
--
-- > CMPB AL,#last; SB default,HI
-- > MOVL XAR7,#table; MOVL ACC,XAR7; (add twice the index); MOVL XAR7,ACC
-- > MOVL XAR7,*+XAR7[0]; LB *XAR7
--
-- or with the index added to XAR7 itself (@MOVL XAR7,#table@; ...;
-- @ADDL XAR7,ACC@), and for an index of 32 bits the comparison
--
-- > MOVB ACC,#last; CMPL ACC,XARn; SB default,LO
--
-- The comparison goes on into that code, or (among other comparisons, in a
-- switch that is only dense in part) jumps to it on the opposite condition.
-- Between it and its branch there may be moves that leave the flags alone
-- (@MOVZ AR6,AL@: the index, kept).
--
-- The load gets the table's address (@table@), from which the semantics
-- have the index whatever way it was added; the jump gets the targets
-- (@case@). Without the comparison nothing says how long the table is, and
-- the jump stays one through a pointer.
jumpTable :: Image -> Word64 -> Word16 -> [Operand]
jumpTable img addr w0 = case w0 of
  0xC5C7 | at (addr + 1) == Just 0x7620 -> [ Field "table" (toInteger tbl) | Just (tbl, _) <- [table addr] ]
  0x7620 | at (addr - 1) == Just 0xC5C7 -> [ Field "case" (toInteger c) | Just (_, cs) <- [table (addr - 1)], c <- cs ]
  _ -> []
  where
    at a = either (const Nothing) Just (imgUnit img a)
    before a n = [ (a', w) | k <- [1 .. n], k <= a, let a' = a - k, Just w <- [at a'] ]
    table load = listToMaybe
      [ (tbl, cs) | let viaAcc = at (load - 1) == Just 0x1EA7          -- MOVL XAR7,ACC
                        added = at (load - 2) == Just 0x5601 && at (load - 1) == Just 0x00A7   -- ADDL XAR7,ACC
                  , viaAcc || added
                  , (a, hi) : _ <- [[ x | x@(_, w) <- before load 14, w .&. 0xFFC0 == 0x76C0 ]]
                  , added || 0x06A7 `elem` map snd (before load (load - a))     -- MOVL ACC,XAR7
                  , Just lo <- [at (a + 1)]
                  , let tbl = fromIntegral (hi .&. 0x3F) * 0x10000 + fromIntegral lo
                  , cmp : _ <- [[ w | (g, w) <- before a 10, compared g w (\c _ -> c) ] ++ jumpsTo a]
                  , Just cs <- [mapM (entry tbl) [0 .. fromIntegral (cmp .&. 0xFF)]] ]
    -- the comparisons with the last case that jump to the code before a
    jumpsTo a = [ w | d <- [0 .. 10], d <= a, (g, w) <- before (a + 300) 600
                    , compared g w (\c t -> not c && t == a - d) ]
    -- is this one, with a branch after it? (what is asked of the branch:
    -- is it taken past the last case, or up to it; and to where)
    compared g w ok
      | w .&. 0xFE00 == 0x5200 = branch (moves (g + 1)) 6 ok           -- CMPB AX,#last; HI
      | w .&. 0xFF00 == 0x0200 = fmap (.&. 0xFFF8) (at (g + 1)) == Just 0x0FA0 && branch (moves (g + 2)) 8 ok   -- LO
      | otherwise              = False
    -- past MOVZ ARn,loc16 (which sets no flag)
    moves a = case at a of
      Just w | w .&. 0xF800 == 0x5800 && w .&. 0x0700 <= 0x0500 || w .&. 0xF700 == 0x8000 -> moves (a + 1)
      _ -> a
    branch b past ok = case at b of
      Just w | w .&. 0xF000 == 0x6000 -> cond ((w `shiftR` 8) .&. 15) (b + fromIntegral (s8 (w .&. 0xFF)))   -- SB
             | w .&. 0xFFF0 == 0xFFE0, Just off <- at (b + 1) -> cond (w .&. 15) (b + fromIntegral (s16 off))   -- B
      _ -> False
      where cond c t | c == past      = ok True t
                     | c == 15 - past = ok False t
                     | otherwise      = False
    entry tbl i = do
      lo <- at (tbl + 2 * i)
      hi <- at (tbl + 2 * i + 1)
      let target = fromIntegral hi * 0x10000 + fromIntegral lo
      target <$ at target

-- | One-word unknown: rendered as data, flagged so it stands out.
placeholder :: Word64 -> Word16 -> Instruction
placeholder addr w0 = Instruction
  { insnAddr     = addr
  , insnUnits    = 1
  , insnMnemonic = ".word"
  , insnOps      = [Imm (fromIntegral w0)]
  , insnRaw      = [w0]
  , insnComment  = Just "???"
  }

format :: Instruction -> String
format insn =
  let cases = length [ () | Field "case" _ <- insnOps insn ]
      ops = case [ o | o <- insnOps insn, not (ofTable o) ] of
              [] -> ""
              os -> " " ++ commaSep (map fmtOp os)
      tgt = maybe "" ("  -> " ++) (branchTarget insn)
      cmt = maybe "" (" ; " ++) (insnComment insn)
      sw  = if cases > 0 then " ; switch, " ++ show cases ++ " cases" else ""
  in insnMnemonic insn ++ ops ++ tgt ++ cmt ++ sw
  where
    ofTable o = case o of { Field n _ -> n `elem` ["case", "table", "until", "again"]; _ -> False }

-- | Resolve a PC-relative branch target to an absolute word address.
-- Verified against this image: every 16-bit @B@ target computed as
-- @addr + signed(offset)@ lands on an instruction boundary (602/602).
-- 16-bit-offset branches carry the offset in word2; short branches carry
-- a signed 8-bit offset in the low byte of word1.
branchTarget :: Instruction -> Maybe String
branchTarget insn
  | mnem `elem` wide16, [_, off] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s16 off)))
  | mnem `elem` short8, [w0] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s8 (w0 .&. 0xFF))))
  | otherwise = Nothing
  where
    mnem   = insnMnemonic insn
    wide16 = ["B", "BF", "BANZ"]
    short8 = ["SB", "SBF"]
    hexAddr a = "0x" ++ showHex a ""

s16 :: Word16 -> Int
s16 x = if x >= 0x8000 then fromIntegral x - 0x10000 else fromIntegral x

s8 :: Word16 -> Int
s8 x = if x >= 0x80 then fromIntegral x - 0x100 else fromIntegral x

fmtOp :: Operand -> String
fmtOp (Reg r)     = r
fmtOp (Imm i)     = "#0x" ++ showHex i ""
fmtOp (Addr a)    = "0x" ++ showHex a ""
fmtOp (Rel d)     = (if d < 0 then "-" else "+") ++ show (abs d)
fmtOp (Field n v) = n ++ "=0x" ++ showHex v ""
fmtOp (Raw s)     = s
fmtOp o           = show o      -- ARM-style operands; the C28x decoder never makes them

commaSep :: [String] -> String
commaSep []     = ""
commaSep [x]    = x
commaSep (x:xs) = x ++ ", " ++ commaSep xs
