-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P4 for RISC-V: the lifter of RV32 and RV64 against qemu's CPU.
--
-- One instruction at a time (and calls of two), run under qemu-riscv32 or
-- qemu-riscv64 (isa/riscv/test/oracle_riscv.c) and through the lifted IR from
-- the same registers and memory. All 31 registers, the data area and where
-- the instruction leads to must agree. The lifter is taken only as the 'Isa'
-- value gives it ('isaDecode', 'isaSem'), and the cases are made from the
-- manual's tables (isa/riscv/test/encodings.txt), not from the decoder's:
--
--  * every register number in every slot of every instruction, and the same
--    register in two and in all (a base that is also loaded or stored);
--  * every pair of values at the edges (0, the least number, -1, counts at
--    and above the width) for every instruction of two registers, and with
--    the immediates at theirs;
--  * all 16-bit words: one the CPU refuses must not be lifted;
--  * random fields and values.
--
-- What the base instructions, multiplication and the compressed ones do must
-- be lifted, each of them compared, and nearly every case: a batch in which
-- too little was compared fails ('enough'). Atomics and control registers
-- (fcsr, the one a program may write) may be a 'Todo', which is counted.
-- What a program cannot run (ecall, ebreak, mret, ...) must only be known, and
-- not lifted to nothing. Floats are not covered.
--
-- Before any of it, the oracle on instructions whose result the manual says
-- ('known'), and the comparison on lifted code with planted errors. These
-- need no lifter.
--
-- Needs riscv32-gcc, riscv64-gcc and their qemu, which `nix develop` has.
-- Without them nothing is run, and the name says so; the same for an 'Isa'
-- that has no lifter.
{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ScopedTypeVariables, TypeApplications #-}
module CpuRiscv
  ( cpuRiscvTests
  ) where

import           Cpu (hexBytes)
import           Data.Bits ((.&.), complement, shiftL, shiftR, testBit)
import           Data.List (intercalate, isPrefixOf, nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing, mapMaybe)
import           Data.Word (Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Isa(isaFormat, isaName, isaSem)
  , Semantics(semLift, semRegs)
  , insnUnits
  , isUnknown
  , unitAt
  )
import           Disasm.IR (RegModel(rmRegs))
import           Disasm.IR.Eval (St(stMem, stRegs), initSt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Sub)
  , Expr(Bin, Const, MemE, RegE, Rel)
  , KnownW
  , Reads(ReadsAny)
  , Reg(regName)
  , RelOp(Eq, Ne)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , W(W32, W64, W8)
  , bitsW
  , cnst
  , reg
  , someBits
  , std
  , widthOf
  )
import           Disasm.IR.Typed.Eval (evalT)
import           Disasm.ISA.RiscV (rv32, rv64)
import           Numeric (readHex, showHex)
import           System.Directory (findExecutable, getTemporaryDirectory, removeFile)
import           System.Exit (ExitCode(ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process (callProcess, readProcessWithExitCode)
import           Test.Tasty (TestTree, adjustOption, testGroup, withResource)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , conjoin
  , counterexample
  , elements
  , forAllShow
  , frequency
  , generate
  , ioProperty
  , label
  , once
  , testProperty
  , vectorOf
  )

cpuRiscvTests :: IO TestTree
cpuRiscvTests = do
  rows <- readRows
  testGroup "RISC-V" <$> mapM (one rows) [Cpu 32 rv32 0x90000000 0xa0000000, Cpu 64 rv64 0x240000000 0x380000000]
  where
    one rows cpu = do
      let w = show (cXlen cpu)
          name = "RV" ++ w ++ " lifter"
      tools <- mapM findExecutable ["riscv" ++ w ++ "-gcc", "qemu-riscv" ++ w]
      pure $ if any isNothing tools
        then testProperty (name ++ ": NOT RUN (no riscv" ++ w ++ "-gcc or qemu-riscv" ++ w ++ " on PATH)") (once True)
        else withResource (buildOracle w) removeFile (testGroup name . tests name rows cpu)

tests :: String -> [Row] -> Cpu -> IO FilePath -> [TestTree]
tests name rows0 cpu getExe =
  [ testProperty (name ++ ": the oracle does what the manual says") (once (propKnown cpu rows getExe))
  , testProperty (name ++ ": the comparison sees planted errors") (once (propPlanted cpu rows getExe))
  ] ++ case isaSem (cIsa cpu) of
    Nothing ->
      [ testProperty (name ++ ": the cases run (there is no lifter to compare with)") $ once $ ioProperty $ do
          exe <- getExe
          conjoin <$> sequence [ propRan cpu exe what =<< generate g | (what, _, g) <- sweeps ]
      , testProperty (name ++ ": NOT RUN (" ++ isaName (cIsa cpu) ++ " has no lifter yet)") (once True) ]
    Just sem ->
      let lifter = liftWith cpu sem in
      [ testProperty (name ++ ": the registers have their names and width") (once (none (badRegs cpu (M.map someBits (rmRegs (semRegs sem))))))
      , testProperty (name ++ ": what a program cannot run is known") (once (none (badPrivileged cpu rows lifter))) ] ++
      [ testProperty (name ++ ": " ++ what) $ once $ ioProperty $ do
          exe <- getExe
          generate g >>= propSame cpu exe lifter names
      | (what, names, g) <- sweeps ] ++
      [ adjustOption (\(QuickCheckTests n) -> QuickCheckTests (max 10 (min 300 (n `div` 10)))) $
          testProperty (name ++ " matches the CPU") $ forAllShow (vectorOf 300 (elements run32 >>= randomCase cpu)) (const "a batch of 300") $ \cs ->
            ioProperty (getExe >>= \exe -> propSame cpu exe lifter [] cs) ]
  where
    rows = [ r | r <- rows0, cXlen cpu `elem` rWidths r ]
    runs = filter isRun rows
    run32 = [ r | r <- runs, rSize r == 32 ]
    sweeps =
      [ ("every register in every slot", run32, concat <$> mapM (registerCases cpu) run32)
      , ("values at the edges", [ r | r <- run32, isJust (operands r) ], concat <$> mapM (edgeCases cpu) run32)
      , ("all 16-bit words", [ r | r <- runs, rSize r == 16 ], concat <$> mapM (halfCase cpu rows) [0 .. 0xffff])
      , ("calls and jumps of two instructions", [], farCases cpu rows) ]

buildOracle :: String -> IO FilePath
buildOracle w = do
  tmp <- getTemporaryDirectory
  (exe, h) <- openTempFile tmp ("riscv" ++ w ++ "-oracle")
  hClose h
  callProcess ("riscv" ++ w ++ "-gcc")
    ["-O2", "-fno-stack-protector", "-Wl,--no-relax-gp", "-o", exe, "isa/riscv/test/oracle_riscv.c"]
  pure exe

-- | One of the two widths: the 'Isa' under test, and where its oracle has
-- the data area and the code.
data Cpu = Cpu
  { cXlen :: Int
  , cIsa  :: Isa
  , cData :: Integer
  , cCode :: Integer
  }

dataLen :: Integer
dataLen = 8192

-- | A number as a register holds it.
wrapTo :: Cpu -> Integer -> Integer
wrapTo cpu v = v `mod` 2 ^ cXlen cpu

-- | x1 to x31, by their names in the calling convention.
regNames :: [String]
regNames = ["ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1"] ++ [ 'a' : show i | i <- [0 .. 7 :: Int] ]
           ++ [ 's' : show i | i <- [2 .. 11 :: Int] ] ++ [ 't' : show i | i <- [3 .. 6 :: Int] ]

-- ---------------------------------------------------------------------------
-- The encodings

data Row = Row
  { rName   :: String
  , rWidths :: [Int]
  , rExt    :: String
  , rSize   :: Int
  , rBits   :: [Bit]               -- ^ from the lowest
  , rConds  :: [String]
  }

-- | A fixed bit, or one of a field and which.
data Bit = Fixed Bool | Free String Int

readRows :: IO [Row]
readRows = mapMaybe parse . lines <$> readFile "isa/riscv/test/encodings.txt"
  where
    parse l = case words l of
      name : widths : ext : more | take 1 name /= "#" ->
        let (parts, conds) = break (== ";") more
            bits = reverse (concatMap part parts)
        in Just (Row name (map read (splitOn ',' widths)) ext (length bits) bits (drop 1 conds))
      _ -> Nothing
    part p
      | (f, '[' : runs) <- break (== '[') p =
          [ Free f b | r <- splitOn '|' (takeWhile (/= ']') runs)
                     , let (hi, lo) = break (== ':') r; h = read hi; l = if null lo then h else read (drop 1 lo), b <- [h, h - 1 .. l] ]
      | all (`elem` "01") p = [ Fixed (c == '1') | c <- p ]
      | otherwise = [ Free p b | b <- if last p == '\'' then [2, 1, 0] else [4, 3 .. 0] ]

splitOn :: Char -> String -> [String]
splitOn ch s = case break (== ch) s of
  (a, []) -> [a]
  (a, _ : more) -> a : splitOn ch more

-- | The word of a row, from its fields.
encode :: Row -> (String -> Integer) -> Integer
encode r val = sum [ 2 ^ i | (i, b) <- zip [0 :: Int ..] (rBits r), on b ]
  where on b = case b of { Fixed v -> v; Free f k -> testBit (val f) k }

fieldOf :: Row -> Integer -> String -> Integer
fieldOf r w f = sum [ 2 ^ k | (i, Free g k) <- zip [0 ..] (rBits r), g == f, testBit w i ]

fieldsOf :: Row -> [String]
fieldsOf r = nub [ f | Free f _ <- rBits r ]

matches :: Row -> Integer -> Bool
matches r w = and [ testBit w i == v | (i, Fixed v) <- zip [0 ..] (rBits r) ] && all holds (rConds r)
  where holds c = case break (== '!') c of
          (f, '!' : '=' : v) -> fieldOf r w f /= read v
          _ -> True

-- | The register a field of a row names, if it has the field.
regIn :: Row -> Integer -> String -> Maybe Int
regIn r w f
  | (f ++ "'") `elem` fieldsOf r = Just (8 + fromInteger (fieldOf r w (f ++ "'")))
  | f `elem` fieldsOf r = Just (fromInteger (fieldOf r w f))
  | f == "base" && "sp" `elem` rConds r = Just 2
  | otherwise = Nothing

-- | The offset of a 32-bit load, store or jalr. (Those of the compressed ones
-- are small: the data area has room for them.)
offsetOf :: Row -> Integer -> Integer
offsetOf r w
  | rSize r == 32, "imm" `elem` fieldsOf r = let v = fieldOf r w "imm" in if v >= 2048 then v - 4096 else v
  | otherwise = 0

-- | Run on the CPU: all but what leaves to the system, and floats.
isRun :: Row -> Bool
isRun r = rExt r `notElem` ["F", "Priv"] && rName r `notElem` ["ecall", "ebreak", "c.ebreak"]

-- | A lifter that leaves it a 'Todo' is not done.
isMust :: Row -> Bool
isMust r = rExt r `elem` ["I", "M", "C"]

-- ---------------------------------------------------------------------------
-- Cases

data Case = Case
  { cRow   :: Maybe Row              -- ^ what the manual says it is
  , cWords :: [(Int, Integer)]       -- ^ bits and word
  , cRegs  :: [Integer]              -- ^ x1 to x31
  , cFcsr  :: Integer
  , cSeed  :: Integer                -- ^ of the data area, below 64
  }

describe :: Cpu -> Case -> String
describe cpu c = hexBytes' c ++ "  (" ++ maybe "undefined" rName (cRow c) ++ "; decoded: " ++ intercalate "; " (texts (cCode cpu)) ++ ")"
  ++ "\n  from " ++ unwords [ r ++ "=" ++ hex v | (r, v) <- zip regNames (cRegs c) ] ++ " fcsr=" ++ hex (cFcsr c) ++ " seed " ++ show (cSeed c)
  where
    texts a | a >= cCode cpu + lengthOf c = []
            | otherwise = case unitAt (cIsa cpu) (imageOf cpu c) (fromInteger a) of
                Right i -> isaFormat (cIsa cpu) i : texts (a + toInteger (insnUnits i))
                Left e -> [show e]

hex :: Integer -> String
hex v = showHex v ""

hexBytes' :: Case -> String
hexBytes' = hexBytes . map fromInteger . codeBytes

codeBytes :: Case -> [Integer]
codeBytes c = concat [ [ (w `shiftR` (8 * i)) .&. 0xff | i <- [0 .. n `div` 8 - 1] ] | (n, w) <- cWords c ]

lengthOf :: Case -> Integer
lengthOf = toInteger . sum . map ((`div` 8) . fst) . cWords

-- | The words where the oracle runs them, and the c.ebreak after them.
imageOf :: Cpu -> Case -> Image
imageOf cpu c = Image
  { imgSpans = [(at, toEnum (M.size bytes))]
  , imgRead = \a -> fromInteger <$> M.lookup a bytes }
  where
    at = fromInteger (cCode cpu) :: Word64
    bytes = M.fromList (zip [at ..] (codeBytes c ++ concat (replicate 8 [0x02, 0x90])))

specials :: Cpu -> [Integer]
specials cpu = nub (map (wrapTo cpu)
  ([0, 1, 2, -1, -2, 7, 31, 32, 33, 0x7fffffff, 0x80000000, 0x80000001]
   ++ [ v | cXlen cpu == 64, v <- [0xffffffff, 63, 64, 65, 2 ^ (63 :: Int), 2 ^ (63 :: Int) - 1, -(2 ^ (31 :: Int)), 0xdeadbeef00000005] ]))

genReg :: Cpu -> Gen Integer
genReg cpu = frequency
  [ (3, elements (specials cpu))
  , (1, choose (0, 70))
  , (1, wrapTo cpu . negate <$> choose (1, 300))
  , (3, choose (0, 2 ^ cXlen cpu - 1))
  , (1, choose (0, 2 ^ (32 :: Int) - 1)) ]

-- | Fields for a row: these, the others random. No jump to itself, nor into
-- its own middle, where the CPU would go on with half of it.
genWord :: Row -> [(String, Integer)] -> Gen Integer
genWord r fixed = do
  vals <- mapM one (fieldsOf r)
  let w = encode r (\f -> fromMaybe 0 (lookup f vals))
  if matches r w && not (jumps && fieldOf r w "imm" .&. complement 3 == 0) then pure w else genWord r fixed
  where
    jumps = rName r `elem` ["jal", "c.j", "c.jal", "c.beqz", "c.bnez"] || isBranch r
    one f = (,) f <$> case lookup f fixed of
      Just v -> pure v
      -- (fcsr)
      Nothing | f == "csr" -> pure 3
              | f == "imm" || f == "shamt" -> frequency [(3, choose (0, 2 ^ (32 :: Int) - 1)), (1, elements [0, 1, 2 ^ (32 :: Int) - 1, 2 ^ (11 :: Int), 2 ^ (11 :: Int) - 1, 2 ^ (31 :: Int)])]
              | otherwise -> choose (0, 31)

isBranch :: Row -> Bool
isBranch r = rName r `elem` ["beq", "bne", "blt", "bge", "bltu", "bgeu"]

-- | A state for a word of a row: these registers, the others random; the
-- base of an access in the middle of the data area, a jump's near the code.
genState :: Cpu -> Maybe Row -> Integer -> Int -> [(Int, Integer)] -> Gen Case
genState cpu row w size given = do
  rs <- vectorOf 31 (genReg cpu)
  fcsr <- choose (0, 0xff)
  seed <- frequency [(1, choose (0, 3)), (3, choose (4, 63))]
  place <- (* 16) <$> choose (-64, 64)
  askew <- frequency [(8, pure 0), (1, choose (1, 15))]
  near <- frequency [(6, (* 2) <$> choose (2, 2047)), (2, (* 2) <$> choose (-300000, -1)), (1, (\k -> 2 * k + 1) <$> choose (2, 2000))]
  mask <- choose (0, 0xff)
  let reg' f = row >>= \r -> regIn r w f
      off = maybe 0 (`offsetOf` w) row
      ext = maybe "" rExt row
      aimed = [ (b, cData cpu + 4096 + place + (if ext == "A" then 0 else askew) - off) | Just b <- [reg' "base"] ]
              ++ [ (t, cCode cpu + near - off) | Just t <- [reg' "to"] ]
              -- (fcsr has 8 bits; what is written to the others is not said)
              ++ [ (s, mask) | ext == "Zicsr", Just s <- [reg' "rs1"] ]
  pure (Case row [(size, w)] (foldl (\acc (n, v) -> [ if i == n then wrapTo cpu v else x | (i, x) <- zip [1 ..] acc ]) rs (given ++ aimed)) fcsr seed)

caseOf :: Cpu -> Row -> [(String, Integer)] -> [(String, Integer)] -> Gen Case
caseOf cpu r fields values = do
  w <- genWord r fields
  genState cpu (Just r) w (rSize r) [ (n, v) | (f, v) <- values, Just n <- [regIn r w f] ]

randomCase :: Cpu -> Row -> Gen Case
randomCase cpu r = do
  same <- choose (0, 31)
  which <- frequency [(3, pure []), (1, pure (slots r)), (1, pure (take 2 (slots r))), (1, pure (take 1 (slots r) ++ drop 2 (slots r)))]
  caseOf cpu r [ (f, same) | f <- which ] []

slots :: Row -> [String]
slots r = [ f | f <- ["rd", "rs1", "base", "to", "rs2"], f `elem` fieldsOf r ]

-- | Each slot with each register; two slots, and all, with the same.
registerCases :: Cpu -> Row -> Gen [Case]
registerCases cpu r = sequence $
  [ caseOf cpu r [(f, n)] [] | f <- slots r, n <- [0 .. 31] ] ++
  [ caseOf cpu r [ (f, n) | f <- fs ] [] | fs <- groups, n <- [0, 1, 2, 3, 4, 5, 8, 10, 17, 31] ] ++
  (if null (slots r) then replicate 30 (caseOf cpu r [] []) else [])
  where groups = case slots r of
          [a, b, c] -> [[a, b], [a, c], [b, c], [a, b, c]]
          [a, b] -> [[a, b]]
          _ -> []

-- | The fields with values that count: two registers, one and a constant, or
-- a register alone.
operands :: Row -> Maybe [String]
operands r
  | "base" `elem` fs = if rExt r == "A" && "rs2" `elem` fs then Just ["rs2"] else Nothing
  | rExt r == "Zicsr" || rExt r == "Priv" = Nothing
  | "rs1" `elem` fs && "rs2" `elem` fs = Just ["rs1", "rs2"]
  | "rs1" `elem` fs && "imm" `elem` fs = Just ["rs1", "imm"]
  | "rs1" `elem` fs && "shamt" `elem` fs = Just ["rs1", "shamt"]
  | otherwise = Nothing
  where fs = fieldsOf r

edgeCases :: Cpu -> Row -> Gen [Case]
edgeCases cpu r = case operands r of
  Just ["rs1", "rs2"] -> sequence [ caseOf cpu r regs [("rs1", a), ("rs2", b)] | a <- vals, b <- vals ]
  Just ["rs1", f] -> sequence [ caseOf cpu r ((f, k) : regs) [("rs1", a)] | a <- vals, k <- if f == "imm" then imms else shamts ]
  -- (a memory of each pattern, and random)
  Just fs -> sequence [ (\c -> c { cSeed = s }) <$> caseOf cpu r (("base", 14) : regs) [ (f, b) | f <- fs ] | s <- [0, 1, 2, 3, 47], b <- vals ]
  Nothing -> pure []
  where
    vals = specials cpu
    regs = [("rs1", 11), ("rs2", 12), ("rd", 10)]
    imms = [0, 1, 2, 31, 32, 2047, 2048, 2049, 4094, 4095]
    shamts = [0, 1, 7, 8, 15, 16, 30, 31] ++ [ k | cXlen cpu == 64, k <- [32, 33, 48, 62, 63] ]

-- | A 16-bit word, if it is one and may be run.
halfCase :: Cpu -> [Row] -> Integer -> Gen [Case]
halfCase cpu rows w
  | w .&. 3 == 3 || maybe False (not . isRun) row || itself = pure []
  | otherwise = (: []) <$> genState cpu row w 16 []
  where
    row = rowOf rows 16 w
    itself = case row of
      Just r -> rName r `elem` ["c.j", "c.jal", "c.beqz", "c.bnez"] && fieldOf r w "imm" == 0
      Nothing -> False

rowOf :: [Row] -> Int -> Integer -> Maybe Row
rowOf rows size w = case [ r | r <- rows, rSize r == size, matches r w ] of
  r : _ -> Just r
  [] -> Nothing

-- | auipc and jalr: a call (ra) or a jump (x0), to both sides of 2 KB, where
-- the upper part is one more.
farCases :: Cpu -> [Row] -> Gen [Case]
farCases cpu rows = sequence
  [ do lo <- frequency [(1, elements [0, 2, 2046, 2048, 2050, 4094]), (2, (* 2) <$> choose (0, 2047))]
       hi <- choose (1, 200)
       back <- elements [id, \k -> 2 ^ (20 :: Int) - k]
       c <- genState cpu Nothing 0 32 []
       pure c { cRow = row "jalr", cWords = [(32, encodeWith "auipc" [("rd", at), ("imm", back hi `shiftL` 12)]), (32, encodeWith "jalr" [("rd", link), ("to", at), ("imm", lo)])] }
  | (link, at) <- [(1, 1), (1, 5), (1, 6), (0, 6), (0, 5), (0, 7), (0, 30)], _ <- [1 .. 30 :: Int] ]
  where
    row n = case [ r | r <- rows, rName r == n ] of { r : _ -> Just r; [] -> Nothing }
    encodeWith n fs = maybe 0 (\r -> encode r (\f -> fromMaybe 0 (lookup f fs))) (row n)

-- ---------------------------------------------------------------------------
-- Running

-- | What the CPU did.
data Did = Did
  { dHow  :: String
  , dPc   :: Integer
  , dFcsr :: Integer
  , dRegs :: [Integer]              -- ^ x1 to x31, after
  , dMem  :: M.Map Integer Integer  -- ^ the bytes that changed
  } deriving Eq

-- | Each case on the CPU, in order; what has no answer says why.
runCpu :: Cpu -> FilePath -> [Case] -> IO [Either String Did]
runCpu cpu exe = fmap concat . mapM batch . chunks
  where
    chunks cs = case splitAt 2000 cs of { ([], _) -> []; (a, more) -> a : chunks more }
    w = show (cXlen cpu)
    model = "rv" ++ w ++ "i,m=true,a=true,f=true,d=true,c=true,zicsr=true,zifencei=true"
    batch cs = do
      (code, out, err) <- readProcessWithExitCode ("qemu-riscv" ++ w) ["-cpu", model, exe] (unlines (map line cs))
      let ended = Left (if code == ExitSuccess then "no answer" else "no answer (" ++ show code ++ ", here or before: " ++ take 200 err ++ ")")
          dids = take (length cs) (zipWith answer cs (lines out) ++ repeat ended)
      length [ () | Right d <- dids, dPc d >= 0 ] `seq` pure dids
    line c = unwords (hexBytes' c : map hex (cRegs c ++ [cFcsr c, cSeed c]))
    answer c l = case words l of
      [how, pc, fcsr, rs, ms] ->
        let changed = M.fromList (pairs rs)
        in Right (Did how (hexI pc) (hexI fcsr) [ M.findWithDefault v n changed | (n, v) <- zip [1 :: Integer ..] (cRegs c) ] (M.fromList (pairs ms)))
      _ -> Left ("the oracle said: " ++ take 200 l)
    pairs s = [ (hexI a, hexI (drop 1 b)) | s /= "-", p <- splitOn ',' s, let (a, b) = break (== '=') p ]
    hexI s = case readHex s of { [(v, "")] -> v; _ -> -1 }

-- | The data area's bytes (as the oracle's fill).
fill :: Integer -> Integer -> Integer
fill seed i = case seed of
  0 -> 0
  1 -> 0xff
  2 -> if i .&. 3 == 3 then 0x80 else 0
  3 -> if i .&. 7 == 7 then 0x7f else 0xff
  _ -> (((i * 2654435761 + seed * 40503) `mod` 2 ^ (32 :: Int)) `shiftR` 11) .&. 0xff

-- ---------------------------------------------------------------------------
-- Comparing

-- | The case's instructions lifted: where each is, its length and its
-- statements. Or what was not decoded.
type Lifter = Case -> Either String [(Integer, Integer, [Stmt])]

liftWith :: Cpu -> Semantics -> Lifter
liftWith cpu sem c = go (cCode cpu)
  where
    img = imageOf cpu c
    go a | a >= cCode cpu + lengthOf c = Right []
         | otherwise = case unitAt (cIsa cpu) img (fromInteger a) of
             Left e -> Left (show e)
             Right i | isUnknown i -> Left "not decoded"
                     | otherwise -> let n = toInteger (insnUnits i) in ((a, n, semLift sem i) :) <$> go (a + n)

data Verdict
  = Same
  | Differ String
  | Open String        -- ^ not lifted, and it may be
  | Skip String        -- ^ nothing to compare

-- | Where the lifted code leads.
data Exit
  = Fall                            -- ^ to what is after it
  | To Integer
  | CallTo Integer Integer          -- ^ and comes back to the second
  | TailTo Integer
  | Return

judge :: Cpu -> Lifter -> Case -> Either String Did -> Verdict
judge cpu lifter c did = case did of
  Left why -> Differ why
  Right d
    | dHow d == "ILL" -> case lifter c of
        Left _ -> Same
        Right ls | isTodo ls -> Open "known, and refused by this CPU"
                 | otherwise -> Differ ("the CPU refuses it; lifted: " ++ show [ ss | (_, _, ss) <- ls ])
    | maybe False ((== "F") . rExt) (cRow c) -> Open "floats"
    | otherwise -> case lifter c of
        Left why -> Differ why
        Right ls
          | isTodo ls -> if maybe True isMust (cRow c) then Differ ("not lifted: " ++ show [ ss | (_, _, ss) <- ls ]) else Open "not lifted"
          | dHow d == "FAULT" -> Skip "a fault"
          | dHow d /= "AT" -> Differ ("the CPU: " ++ dHow d)
          | otherwise -> either Differ (compareWith d ls) (execute ls)
  where
    isTodo ls = not (null [ () | (_, _, ss) <- ls, Todo _ _ <- ss ])
    regs0 = M.fromList (zip regNames (cRegs c) ++ [("fcsr", cFcsr c), ("fflags", cFcsr c .&. 31), ("frm", cFcsr c `shiftR` 5)])
    inData a = a >= cData cpu && a < cData cpu + dataLen
    byte0 a = if inData a then fill (cSeed c) (a - cData cpu) else 0xba
    -- (a name that is no register of the CPU has a value that is seen)
    st0 = initSt (\r -> M.findWithDefault 0xbadbadbadbadbad r regs0) byte0

    compareWith d ls (st, at, exit) =
      let got r = M.findWithDefault (M.findWithDefault 0 r regs0) r (stRegs st)
          after = maximum [ a + n | (a, n, _) <- ls, a <= at ]
          cpuRa = take 1 (dRegs d)
          leads = case exit of
            Fall -> after
            To a -> a
            CallTo a _ -> a
            TailTo a -> a
            Return -> got "ra" .&. complement 1
          exitDiff = [ "leads to: cpu " ++ hex (dPc d) ++ ", ir " ++ hex leads | dPc d /= leads, not oddCall ]
          -- (C has no call of an odd address, and the CPU clears the bit: a
          -- lifter may leave it)
          oddCall = case exit of
            CallTo a _ -> odd a && dPc d == a - 1
            TailTo a -> odd a && dPc d == a - 1
            _ -> False
          -- a call writes the link register, which the IR does not say
          (links, compared) = case exit of
            CallTo _ back -> ([ "a call, and ra is " ++ hex v ++ ", not " ++ hex back | v <- cpuRa, v /= back ], drop 1)
            _ -> ([], id)
          regDiffs = [ r ++ ": cpu " ++ hex v ++ ", ir " ++ hex (got r) | (r, v) <- compared (zip regNames (dRegs d)), got r /= v ]
          csrDiff = [ "fcsr: cpu " ++ hex (dFcsr d) ++ ", ir " ++ hex (got "fcsr") | got "fcsr" /= dFcsr d ]
          byteCpu a = M.findWithDefault (byte0 a) (a - cData cpu) (dMem d)
          byteIR a = M.findWithDefault (byte0 a) a (stMem st)
          places = nub (M.keys (stMem st) ++ map (+ cData cpu) (M.keys (dMem d)))
          memDiffs = [ "byte at " ++ hex a ++ ": cpu " ++ hex (byteCpu a) ++ ", ir " ++ hex (byteIR a) | a <- places, byteCpu a /= byteIR a ]
          -- a call of two instructions is found only where it is one constant
          far = [ "the target of a call of two instructions is no constant"
                | length ls == 2, (_, _, ss) <- drop 1 ls, Call t _ _ _ <- ss, not (isConst t) ]
          diffs = exitDiff ++ links ++ regDiffs ++ csrDiff ++ take 4 memDiffs ++ far
      in if not (null diffs) then Differ (intercalate "; " diffs ++ "\n  ir: " ++ show [ ss | (_, _, ss) <- ls ])
         else if oddCall then Skip "a call of an odd address" else Same
    isConst e = case e of { Const _ -> True; _ -> False }

    -- | The state after, the last instruction run, and where it leads.
    execute ls = go (16 :: Int) st0 (take 1 ls)
      where
        go _ _ [] = Left "nothing lifted"
        go fuel st ((a, n, ss) : _) = do
          (st', exit) <- statements (a + n) st [ s | s <- ss, not (isComment s) ]
          let next = case exit of { Fall -> Just (a + n); To t -> Just t; _ -> Nothing }
          case [ l | l@(b, _, _) <- ls, Just b == next ] of
            more@(_ : _) | fuel > 0 -> go (fuel - 1) st' more
            _ -> Right (st', a, exit)
    isComment s = case s of { Comment _ -> True; _ -> False }

    statements :: Integer -> St -> [Stmt] -> Either String (St, Exit)
    statements _ st [] = Right (st, Fall)
    statements back st (s : more) = case s of
      Set r e -> do
        v <- value st e
        statements back st { stRegs = M.insert (regName r) v (stRegs st) } more
      Store a e -> do
        at <- value st a
        v <- value st e
        let n = max 1 (bitsW (widthOf e) `div` 8)
        statements back st { stMem = foldl (\m i -> M.insert (wrapTo cpu (at + toInteger i)) ((v `shiftR` (8 * i)) .&. 0xff) m) (stMem st) [0 .. n - 1] } more
      IfGoto e t -> value st e >>= \v -> if v /= 0 then Right (st, To (toInteger t)) else statements back st more
      Goto t -> Right (st, To (toInteger t))
      Ret -> Right (st, Return)
      Call e _ _ _ -> value st e >>= \t -> case more of
        [] -> Right (st, CallTo t back)
        [Ret] -> Right (st, TailTo t)
        _ -> Left "statements after a call"
      Switch _ _ -> Left "a jump table"
      Intrinsic _ -> statements back st more
      Comment _ -> statements back st more
      Todo t _ -> Left ("not lifted: " ++ t)

    value :: St -> Expr w -> Either String Integer
    value st e = maybe (Left ("no value: " ++ show e)) Right (evalT st e)

-- | What makes a batch no test: too few of the cases that must be compared
-- were (at least nine of ten), or one of these rows nowhere.
enough :: [Row] -> [(Case, Verdict)] -> [String]
enough names vs =
  [ "only " ++ show same ++ " of " ++ show (length must) ++ " cases were compared" | 10 * same < 9 * length must || null must ] ++
  [ "never compared: " ++ unwords never | not (null never) ]
  where
    must = [ v | (c, v) <- vs, maybe True isMust (cRow c), not (isOdd v) ]
    same = length [ () | Same <- must ]
    isOdd v = case v of { Skip w -> "a call of an odd" `isPrefixOf` w; _ -> False }
    seen = M.fromList [ (rName r, ()) | (Case { cRow = Just r }, Same) <- vs ]
    never = [ rName r | r <- names, isMust r, M.notMember (rName r) seen ]

counts :: [(Case, Verdict)] -> String
counts vs = intercalate ", " [ show n ++ " " ++ k | (k, n) <- M.toList (M.fromListWith (+) [ (kind v, 1 :: Int) | (_, v) <- vs ]) ]
  where kind v = case v of { Same -> "compared"; Differ _ -> "DIFFER"; Open w -> "open (" ++ w ++ ")"; Skip w -> "skipped (" ++ w ++ ")" }

-- | The cases through the CPU and the lifter. One that differs is run once
-- more: a batch of a busy machine may have ended early.
propSame :: Cpu -> FilePath -> Lifter -> [Row] -> [Case] -> IO Property
propSame cpu exe lifter names cs = do
  vs <- zipWith (\c d -> (c, judge cpu lifter c d)) cs <$> runCpu cpu exe cs
  let bad = [ c | (c, Differ _) <- vs ]
  again <- zipWith (\c d -> (c, judge cpu lifter c d)) (take 200 bad) <$> runCpu cpu exe (take 200 bad)
  let still = [ (c, why) | (c, Differ why) <- again ]
      kinds = M.toList (M.fromListWith (+) [ (maybe "undefined" rName (cRow c), 1 :: Int) | c <- bad ])
      lacks = if null still then enough names vs else []
  pure $ label (counts vs) $ counterexample
    (counts vs ++ concatMap ("\n" ++) lacks
     ++ (if null still then "" else "\ndiffer: " ++ unwords [ k ++ ":" ++ show n | (k, n) <- kinds ])
     ++ concat [ "\n" ++ describe cpu c ++ "\n  " ++ why | (c, why) <- firsts still ]) (null still && null lacks)
  where
    -- (one of each instruction)
    firsts still = take 8 (M.elems (M.fromListWith (\_ a -> a) [ (fmap rName (cRow c), (c, why)) | (c, why) <- still ]))

-- | Without a lifter: the cases are good ones. The CPU runs nearly each, and
-- refuses a 16-bit word if and only if the manual has none there.
propRan :: Cpu -> FilePath -> String -> [Case] -> IO Property
propRan cpu exe what cs = do
  ds <- zip cs <$> runCpu cpu exe cs
  let n = length [ () | (_, Right d) <- ds, dHow d == "AT" ]
      must = [ d | (c, d) <- ds, isJust (cRow c) ]
      wrong = [ describe cpu c ++ "\n  " ++ either id dHow d | (c, d) <- ds
              , either (const True) (\x -> (dHow x == "ILL") /= isNothing (cRow c) || dHow x == "LOOP") d ]
      ran = M.fromListWith (+) [ (maybe "" rName (cRow c), 1 :: Int) | (c, Right d) <- ds, dHow d == "AT" ]
      never = [ k | k <- nub [ rName r | (Case { cRow = Just r }, _) <- ds ], M.notMember k ran ]
  pure $ counterexample (what ++ ": " ++ show n ++ " of " ++ show (length must) ++ " ran; never: " ++ unwords never ++ concatMap ("\n" ++) (take 5 wrong))
       $ property (null wrong && null never && 10 * n >= 9 * length must)

-- | The register model has the 31 registers by their names, at the CPU's
-- width: those it has not.
badRegs :: Cpu -> M.Map String Int -> [String]
badRegs cpu file = [ r | r <- regNames, M.lookup r file /= Just (cXlen cpu) ]

-- | ecall, ebreak, mret and the like: decoded, and lifted to something. Those
-- that are not.
badPrivileged :: Cpu -> [Row] -> Lifter -> [String]
badPrivileged cpu rows lifter =
  [ describe cpu c | r <- rows, not (isRun r), rExt r /= "F"
  , let c = Case (Just r) [(rSize r, encode r (const 0))] (replicate 31 0) 0 0
  , either (const True) (\ls -> null [ () | (_, _, _ : _) <- ls ]) (lifter c) ]

none :: [String] -> Property
none bad = counterexample (unlines bad) (null bad)

-- ---------------------------------------------------------------------------
-- What the manual says

-- | An instruction, the registers before, and all that is another after:
-- registers, where it leads (Nothing: to the next), bytes.
data Known = Known
  { kName   :: String
  , kWords  :: [(Int, Integer)]
  , kBefore :: [(Int, Integer)]
  , kSeed   :: Integer
  , kAfter  :: [(Int, Integer)]
  , kTo     :: Maybe Integer
  , kBytes  :: [(Integer, Integer)]
  , kFcsr   :: (Integer, Integer)
  , kHow    :: String
  }

knownCase :: Cpu -> [Row] -> Known -> Case
knownCase cpu rows k = Case row (kWords k) [ maybe (0x1000 + n) (wrapTo cpu) (lookup (fromInteger n) (kBefore k)) | n <- [1 .. 31] ] (fst (kFcsr k)) (kSeed k)
  where row = case kWords k of { (n, w) : _ -> rowOf rows n w; [] -> Nothing }

propKnown :: Cpu -> [Row] -> IO FilePath -> Property
propKnown cpu rows getExe = ioProperty $ do
  exe <- getExe
  let cases = map (knownCase cpu rows) ks
  dids <- runCpu cpu exe cases
  pure $ label (show (length ks) ++ " instructions") $ conjoin $ property (length ks > 60) :
    [ counterexample (kName k ++ "\n" ++ describe cpu c ++ "\n  cpu:    " ++ either id said did ++ "\n  manual: " ++ said want) (either (const False) (== want) did)
    | (k, c, did) <- zip3 ks cases dids
    , let want = Did (kHow k) (fromMaybe (cCode cpu + lengthOf c) (kTo k)) (snd (kFcsr k))
                     [ maybe v (wrapTo cpu) (lookup n (kAfter k)) | (n, v) <- zip [1 ..] (cRegs c) ] (M.fromList (kBytes k)) ]
  where
    ks = knowns cpu rows
    said d = dHow d ++ " " ++ hex (dPc d) ++ " " ++ unwords [ r ++ "=" ++ hex v | (r, v) <- zip regNames (dRegs d) ] ++ " fcsr=" ++ hex (dFcsr d) ++ " " ++ show (M.toList (dMem d))

-- | A word of the table by name and fields.
word :: [Row] -> String -> [(String, Integer)] -> (Int, Integer)
word rows name fs = case [ r | r <- rows, rName r == name ] of
  r : _ -> (rSize r, encode r (\f -> fromMaybe 0 (lookup f fs)))
  [] -> error ("no row " ++ name)

knowns :: Cpu -> [Row] -> [Known]
knowns cpu rows =
  [ rrr "the sum wraps" "add" top 1 least, rrr "0 - 1" "sub" 0 1 (-1)
  , rrr "a count above the width is its low bits" "sll" 1 (w + 1) 2, rrr "a count of the width is 0" "srl" (-1) w (-1)
  , rrr "a negative count" "sll" 1 (-1) least
  , rrr "the sign comes in" "sra" least (w - 1) (-1), rrr "0 comes in" "srl" least (w - 1) 1
  , rrr "-1 < 0, signed" "slt" (-1) 0 1, rrr "-1 < 0, unsigned" "sltu" (-1) 0 0, rrr "least < greatest" "slt" least top 1
  , rrr "xor" "xor" 0xff 0x0f 0xf0, rrr "or" "or" 0xf0 0x0f 0xff, rrr "and" "and" 0x3c 0x0f 0x0c
  , rrr "a product's low half" "mul" (-1) (-1) 1, rrr "-1 * -1, signed" "mulh" (-1) (-1) 0
  , rrr "-1 * -1, unsigned" "mulhu" (-1) (-1) (-2), rrr "-1 * -1, the second unsigned" "mulhsu" (-1) (-1) (-1)
  , rrr "1 * -1, the second unsigned" "mulhsu" 1 (-1) 0
  , rrr "a quotient goes to 0" "div" (-7) 2 (-3), rrr "a remainder has the dividend's sign" "rem" (-7) 2 (-1), rrr "the same, 7 % -2" "rem" 7 (-2) 1
  , rrr "x / 0" "div" 7 0 (-1), rrr "x / 0, unsigned" "divu" 7 0 (-1), rrr "x % 0" "rem" (-7) 0 (-7), rrr "x % 0, unsigned" "remu" 7 0 7
  , rrr "least / -1" "div" least (-1) least, rrr "least % -1" "rem" least (-1) 0, rrr "least / -1, unsigned" "divu" least (-1) 0
  , rrr "least % -1, unsigned" "remu" least (-1) least
  , rri "a constant is signed" "addi" 1 4095 0, rri "5 < -1, unsigned" "sltiu" 5 4095 1, rri "5 < -1" "slti" 5 4095 0
  , rri "xori with -1" "xori" 0 4095 (-1), rri "ori" "ori" 1 2048 (-2047), rri "andi" "andi" (-1) 2047 2047
  , k "srai" [i "srai" [("rd", 10), ("rs1", 11), ("shamt", w - 1)]] [(11, least)] [(10, -1)]
  , k "srli" [i "srli" [("rd", 10), ("rs1", 11), ("shamt", w - 1)]] [(11, least)] [(10, 1)]
  , k "slli" [i "slli" [("rd", 10), ("rs1", 11), ("shamt", w - 1)]] [(11, 3)] [(10, least)]
  , k "lui is a signed 32-bit number" [i "lui" [("rd", 10), ("imm", 0x80000000)]] [] [(10, -0x80000000)]
  , k "auipc" [i "auipc" [("rd", 10), ("imm", 0x1000)]] [] [(10, code + 0x1000)]
  , k "x0 is not written" [i "add" [("rd", 0), ("rs1", 11), ("rs2", 12)]] [] []
  , k "x0 reads 0" [i "add" [("rd", 31), ("rs1", 0), ("rs2", 30)]] [(30, 9)] [(31, 9)]
  , k "one register throughout" [i "sub" [("rd", 2), ("rs1", 2), ("rs2", 2)]] [(2, 77)] [(2, 0)]
  , k "gp and tp are registers" [i "add" [("rd", 3), ("rs1", 4), ("rs2", 3)]] [(3, 1), (4, 2)] [(3, 3)]
  -- (the bytes of seed 1 are ff; of seed 2, each fourth is 80)
  , load "lb" 1 (-1), load "lbu" 1 0xff, load "lh" 1 (-1), load "lhu" 1 0xffff, load "lw" 2 (-0x80000000)
  , (k "the base is loaded" [i "lw" [("rd", 11), ("base", 11), ("imm", 4092)]] [(11, mid)] [(11, -0x80000000)]) { kSeed = 2 }
  , store "sb" [(0, 0x88)], store "sh" [(0, 0x88), (1, 0x77)], store "sw" (take 4 bytes)
  , (k "the base is stored" [i "sw" [("rs2", 11), ("base", 11), ("imm", 8)]] [(11, mid)] []) { kBytes = [ (4096 + 8 + n, b) | (n, b) <- zip [0 .. 3] (low mid), b /= 0 ] }
  , (k "a load outside the data area" [i "lw" [("rd", 10), ("base", 11)]] [(11, cData cpu - 64)] []) { kHow = "FAULT", kTo = Just code }
  , jump "jal" [i "jal" [("rd", 1), ("imm", 8)]] [] [(1, code + 4)] (code + 8)
  , jump "jal back" [i "jal" [("rd", 0), ("imm", -0x1000)]] [] [] (code - 0x1000)
  , jump "jalr: the old ra, bit 0 cleared" [i "jalr" [("rd", 1), ("to", 1)]] [(1, code + 0x101)] [(1, code + 4)] (code + 0x100)
  , jump "jalr with an offset" [i "jalr" [("rd", 0), ("to", 5), ("imm", 4094)]] [(5, code + 0x100)] [] (code + 0xfe)
  , jump "beq taken" [b "beq" 16] [(11, 5), (12, 5)] [] (code + 16), k "beq not taken" [b "beq" 16] [(11, 5), (12, 6)] []
  , jump "bne taken back" [b "bne" (-4096)] [(11, 5), (12, 6)] [] (code - 4096)
  , jump "blt is signed" [b "blt" 16] [(11, -1), (12, 0)] [] (code + 16), k "bltu is not" [b "bltu" 16] [(11, -1), (12, 0)] []
  , jump "bge of equals" [b "bge" 16] [(11, least), (12, least)] [] (code + 16), jump "bgeu" [b "bgeu" 16] [(11, -1), (12, 0)] [] (code + 16)
  , jump "a call of two instructions" [i "auipc" [("rd", 1), ("imm", 0x2000)], i "jalr" [("rd", 1), ("to", 1), ("imm", -2)]] [] [(1, code + 8)] (code + 0x1ffe)
  , k "fence" [i "fence" [("pred", 15), ("succ", 15)]] [] [], k "fence.i" [i "fence.i" []] [] []
  , k "c.addi" [i "c.addi" [("rd", 10), ("imm", 63)]] [(10, 0)] [(10, -1)], k "c.li" [i "c.li" [("rd", 10), ("imm", 31)]] [] [(10, 31)]
  , k "c.li to x0: a hint" [(16, 0x4005)] [] [], k "c.lui" [i "c.lui" [("rd", 10), ("imm", 0x21000)]] [] [(10, -0x1f000)]
  , k "c.addi4spn" [i "c.addi4spn" [("rd'", 2), ("imm", 1020)]] [(2, 4)] [(10, 1024)]
  , k "c.addi16sp" [i "c.addi16sp" [("imm", -512)]] [(2, 512)] [(2, 0)]
  , k "c.sub" [i "c.sub" [("rd'", 0), ("rs2'", 7)]] [(8, 1), (15, 2)] [(8, -1)], k "c.mv" [i "c.mv" [("rd", 31), ("rs2", 1)]] [(1, 6)] [(31, 6)]
  , jump "c.jalr links the address after its 2 bytes" [i "c.jalr" [("to", 1)]] [(1, code + 64)] [(1, code + 2)] (code + 64)
  , jump "c.j" [i "c.j" [("imm", -2048)]] [] [] (code - 2048), jump "c.beqz" [i "c.beqz" [("rs1'", 1), ("imm", 254)]] [(9, 0)] [] (code + 254)
  , (k "c.lwsp" [i "c.lwsp" [("rd", 1), ("imm", 252)]] [(2, mid)] [(1, -0x80000000)]) { kSeed = 2 }
  , (k "c.sw" [i "c.sw" [("base'", 0), ("rs2'", 1), ("imm", 124)]] [(8, mid), (9, 0x55667788)] []) { kBytes = [ (4096 + 124 + n, v) | (n, v) <- take 4 bytes ] }
  , (k "0 is no instruction" [(16, 0)] [] []) { kHow = "ILL", kTo = Just code }
  , (k "ebreak stops where it is" [i "ebreak" []] [] []) { kTo = Just code }
  , amo "amoadd.w" 2 1 (-0x80000000) 0x80000001, amo "amoswap.w" 1 0 (-1) 0, amo "amomin.w" 2 5 (-0x80000000) 0x80000000
  , amo "amominu.w" 2 5 (-0x80000000) 5, amo "amomax.w" 2 5 (-0x80000000) 5, amo "amomaxu.w" 2 5 (-0x80000000) 0x80000000
  , amo "amoand.w" 1 0x0f (-1) 0x0f, amo "amoxor.w" 1 0x0f (-1) 0xfffffff0, amo "amoor.w" 2 1 (-0x80000000) 0x80000001
  , (k "csrrw: the old value, and the new" [csr "csrrw" 11]) [(11, 0x1f)] [(10, 0x65)] `with` (0x65, 0x1f)
  , (k "csrrs with x0 only reads" [csr "csrrs" 0]) [] [(10, 0x65)] `with` (0x65, 0x65)
  , (k "csrrc" [csr "csrrc" 11]) [(11, 0x05)] [(10, 0x65)] `with` (0x65, 0x60)
  , (k "csrrwi" [i "csrrwi" [("rd", 0), ("csr", 3), ("uimm", 9)]]) [] [] `with` (0x65, 9)
  ] ++ [ x | cXlen cpu == 64, x <-
  [ rrr "addw wraps at 32 bits, signed" "addw" 0x7fffffff 1 (-0x80000000), rrr "the upper halves do not count" "addw" 0xdead00000001 0xbeef00000002 3
  , rrr "subw" "subw" 0 1 (-1), rrr "sllw by 33" "sllw" 1 33 2, rrr "srlw by 32 is by 0, signed" "srlw" 0x80000000 32 (-0x80000000)
  , rrr "sraw" "sraw" 0x80000000 31 (-1), rrr "mulw" "mulw" 0x10000 0x8000 (-0x80000000)
  , rrr "divw, least / -1" "divw" 0x80000000 0xffffffff (-0x80000000), rrr "divw by 0" "divw" 7 0x100000000 (-1)
  , rrr "divuw by 0" "divuw" 7 0 (-1), rrr "remw by 0" "remw" 0x80000000 0 (-0x80000000), rrr "remuw by 0, signed" "remuw" 0x80000000 0 (-0x80000000)
  , rrr "remw, least % -1" "remw" 0x80000000 0xffffffff 0, rrr "divuw" "divuw" 0xffffffff 1 (-1)
  , rri "addiw with 0 extends the sign" "addiw" 0x80000000 0 (-0x80000000)
  , k "sraiw" [i "sraiw" [("rd", 10), ("rs1", 11), ("shamt", 31)]] [(11, 0x80000000)] [(10, -1)]
  , k "srliw" [i "srliw" [("rd", 10), ("rs1", 11), ("shamt", 31)]] [(11, 0xf80000000)] [(10, 1)]
  , k "slliw" [i "slliw" [("rd", 10), ("rs1", 11), ("shamt", 31)]] [(11, 1)] [(10, -0x80000000)]
  , load "lwu" 1 0xffffffff, load "ld" 2 (-0x7fffffff80000000), store "sd" bytes
  , k "c.addiw" [i "c.addiw" [("rd", 10), ("imm", 1)]] [(10, 0x7fffffff)] [(10, -0x80000000)]
  , (k "amoadd.d" [i "amoadd.d" [("rd", 10), ("rs2", 12), ("base", 11)]] [(11, mid), (12, 1)] [(10, -1)]) { kSeed = 1, kBytes = [ (4096 + n, 0) | n <- [0 .. 7] ] } ] ]
  where
    w = toInteger (cXlen cpu)
    least = -(2 ^ (w - 1))
    top = 2 ^ (w - 1) - 1
    code = cCode cpu
    mid = cData cpu + 4096
    i = word rows
    k name ws before after = Known name ws before 0 after Nothing [] (0, 0) "AT"
    jump name ws before after to = (k name ws before after) { kTo = Just to }
    with x f = x { kFcsr = f }
    rrr what name a b' c = k (name ++ ": " ++ what) [i name [("rd", 10), ("rs1", 11), ("rs2", 12)]] [(11, a), (12, b')] [(10, c)]
    rri what name a n c = k (name ++ ": " ++ what) [i name [("rd", 10), ("rs1", 11), ("imm", n)]] [(11, a)] [(10, c)]
    b name to = i name [("rs1", 11), ("rs2", 12), ("imm", to)]
    csr name s = i name [("rd", 10), ("csr", 3), ("rs1", s)]
    load name seed v = (k name [i name [("rd", 10), ("base", 11), ("imm", 2048)]] [(11, mid)] [(10, v)]) { kSeed = seed }
    bytes = zip [0 ..] [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
    store name bs = (k name [i name [("rs2", 10), ("base", 11), ("imm", 2047)]] [(10, 0x1122334455667788), (11, mid - 2047)] []) { kBytes = [ (4096 + n, v) | (n, v) <- bs ] }
    low v = [ (v `shiftR` (8 * n)) .&. 0xff | n <- [0 .. 3] ]
    -- memory of seed 1 (ff) or 2 (80000000); what rd gets, and what is there after
    amo name seed v old new = (k name [i name [("rd", 10), ("rs2", 12), ("base", 11)]] [(11, mid), (12, v)] [(10, old)])
      { kSeed = seed, kBytes = [ (4096 + n, x) | (n, x, was) <- zip3 [0 ..] (low new) (low old), x /= was ] }

-- ---------------------------------------------------------------------------
-- Planted errors

-- | Lifted code written here, right and wrong: the comparison agrees with the
-- first and with none of the others.
propPlanted :: Cpu -> [Row] -> IO FilePath -> Property
propPlanted cpu rows getExe = ioProperty $ do
  exe <- getExe
  let ps = if cXlen cpu == 32 then plants @'W32 cpu rows else plants @'W64 cpu rows
      cases = [ knownCase cpu rows (Known what [ws] before 2 [] Nothing [] (0x65, 0) "AT") | (what, ws, before, _, _) <- ps ]
      undefd = Case Nothing [(16, 0)] (replicate 31 1) 0 0
  dids <- runCpu cpu exe cases
  undefdDid <- runCpu cpu exe [undefd]
  let lifts c ss = const (Right [(cCode cpu, lengthOf c, ss)])
      verdict c did ss = judge cpu (lifts c ss) c did
      add = take 1 (zip3 ps cases dids)
  pure $ conjoin $
    [ counterexample (what ++ ", lifted right: " ++ said v) (isSame v)
    | ((what, _, _, right, _), c, did) <- zip3 ps cases dids, let v = verdict c did right ] ++
    [ counterexample (what ++ ", " ++ wrong ++ ": " ++ said v) (isDiffer v)
    | ((what, _, _, _, wrongs), c, did) <- zip3 ps cases dids, (wrong, ss) <- wrongs, let v = verdict c did ss ] ++
    [ counterexample ("no answer: " ++ said v) (isDiffer v) | ((_, _, _, right, _), c, _) <- add, let v = verdict c (Left "no answer") right ] ++
    [ counterexample ("not decoded: " ++ said v) (isDiffer v) | (_, c, did) <- add, let v = judge cpu (const (Left "not decoded")) c did ] ++
    [ counterexample "an undefined word, not decoded" (all (isSame . judge cpu (const (Left "not decoded")) undefd) undefdDid)
    , counterexample "an undefined word, lifted" (all (isDiffer . judge cpu (lifts undefd []) undefd) undefdDid)
    , counterexample "too little compared is not enough" (not (null (enough [] [])) && all (not . null . enough [])
        [ [ (c, if n <= (80 :: Int) then Same else Skip "a fault") | n <- [1 .. 100] ] | (_, c, _) <- add ])
    , counterexample "what a program cannot run, lifted to nothing or unknown" $
        let n = length (badPrivileged cpu rows (const (Left "not decoded")))
        in n == 7 && n == length (badPrivileged cpu rows (const (Right [(0, 4, [])]))) && null (badPrivileged cpu rows (const (Right [(0, 4, [Ret])])))
    , counterexample "a register of another width" $
        let file = M.fromList [ (r, cXlen cpu) | r <- regNames ]
        in badRegs cpu file == [] && badRegs cpu (M.insert "s11" 16 (M.delete "t6" file)) == ["s11", "t6"]
    , counterexample "an instruction never compared is not enough" (and [ not (null (enough rows [(c, Same)])) | (_, c, _) <- add ]) ]
  where
    said v = case v of { Same -> "the same"; Differ s -> "differs: " ++ s; Open s -> "open: " ++ s; Skip s -> "skipped: " ++ s }
    isSame v = case v of { Same -> True; _ -> False }
    isDiffer v = case v of { Differ _ -> True; _ -> False }

plants :: forall w. KnownW w => Cpu -> [Row] -> [(String, (Int, Integer), [(Int, Integer)], [Stmt], [(String, [Stmt])])]
plants cpu rows =
  [ ( "add", i "add" [("rd", 10), ("rs1", 11), ("rs2", 12)], [(11, 5), (12, 3)], [set "a0" (Bin Add a1 a2)]
    , [ ("a difference", [set "a0" (Bin Sub a1 a2)]), ("the wrong register written", [set "a3" (Bin Add a1 a2)])
      , ("one more register written", [set "a0" (Bin Add a1 a2), set "t6" (num 0)]), ("nothing", [])
      , ("a register nobody has", [set "a0" (Bin Add (r "x11") a2)]), ("a Todo", [Todo "add" ReadsAny])
      , ("memory written", [set "a0" (Bin Add a1 a2), Store (num (cData cpu)) (cnst 1 :: Expr 'W8)])
      , ("memory written outside", [set "a0" (Bin Add a1 a2), Store (num 64) (cnst 1 :: Expr 'W8)])
      , ("a return", [set "a0" (Bin Add a1 a2), Ret]) ] )
  , ( "sub of itself", i "sub" [("rd", 11), ("rs1", 12), ("rs2", 11)], [(11, 5), (12, 3)], [set "a1" (Bin Sub a2 a1)]
    , [("an operand read after it was written", [set "a1" a2, set "a1" (Bin Sub a1 a1)])] )
  , ( "add to x0", i "add" [("rd", 0), ("rs1", 11), ("rs2", 12)], [], [], [("x0 read after", [set "zero" a1, set "a0" (r "zero")])] )
  , ( "lbu", i "lbu" [("rd", 10), ("base", 11), ("imm", 3)], [(11, mid)], [set "a0" (Bin And (MemE (off 3)) (num 0xff))]
    , [("the byte beside it", [set "a0" (Bin And (MemE (off 2)) (num 0xff))]), ("with a sign", [set "a0" (num (-128))])] )
  , ( "sw", i "sw" [("rs2", 12), ("base", 11), ("imm", 8)], [(11, mid), (12, 0x12345678)]
    , map (byteAt 8) [0 .. 3]
    , [ ("a byte less", map (byteAt 8) [0 .. 2])
      , ("elsewhere", map (byteAt 12) [0 .. 3]), ("nothing", []) ] )
  , ( "beq, taken", branch, [(11, 7), (12, 7)], [IfGoto (Rel Eq a1 a2) (at 16)], [("the other condition", [IfGoto (Rel Ne a1 a2) (at 16)]), ("elsewhere", [IfGoto (Rel Eq a1 a2) (at 18)]), ("nothing", [])] )
  , ( "beq, not taken", branch, [(11, 7), (12, 8)], [IfGoto (Rel Eq a1 a2) (at 16)], [("the other condition", [IfGoto (Rel Ne a1 a2) (at 16)]), ("always", [Goto (at 16)])] )
  , ( "jal", i "jal" [("rd", 1), ("imm", 64)], [], [Call (num (code + 64)) std [] []]
    , [("a jump", [Goto (at 64)]), ("a call at the end", [Call (num (code + 64)) std [] [], Ret]), ("elsewhere", [Call (num (code + 66)) std [] []])] )
  , ( "jal, no link", i "jal" [("rd", 0), ("imm", 64)], [], [Goto (at 64)], [("a call", [Call (num (code + 64)) std [] []])] )
  , ( "ret", i "jalr" [("rd", 0), ("to", 1)], [(1, code + 64)], [Ret], [("a call", [Call (r "ra") std [] []]), ("nothing", [])] )
  , ( "a jump by a register", i "jalr" [("rd", 0), ("to", 5)], [(5, code + 64)], [Call (r "t0") std [] [], Ret], [("a return", [Ret]), ("by another", [Call (r "t1") std [] [], Ret])] )
  , ( "jalr by ra", i "jalr" [("rd", 1), ("to", 1)], [(1, code + 64)], [Call (r "ra") std [] []], [("a return", [Ret])] )
  , ( "csrrw", i "csrrw" [("rd", 10), ("csr", 3), ("rs1", 11)], [(11, 9)], [set "a0" (r "fcsr"), set "fcsr" a1]
    , [("in the wrong order", [set "fcsr" a1, set "a0" (r "fcsr")]), ("not written", [set "a0" (r "fcsr")])] )
  ]
  where
    i = word rows
    code = cCode cpu
    mid = cData cpu + 4096
    at n = fromInteger (code + n) :: Word64
    r n = RegE (reg n) :: Expr w
    set n e = Set (reg n :: Reg w) e
    num v = cnst v :: Expr w
    a1 = r "a1"
    a2 = r "a2"
    off n = Bin Add a1 (num n)
    byteAt at' n = Store (Bin Add (off at') (num n)) (cnst (0x12345678 `shiftR` (8 * fromInteger n)) :: Expr 'W8)
    branch = i "beq" [("rs1", 11), ("rs2", 12), ("imm", 16)]
