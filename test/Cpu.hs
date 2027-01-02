-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P4: the x86-64 lifter against the real CPU.
--
-- Random instructions (from encoding templates: register, [reg+disp8] and
-- [reg+reg*scale+disp8] operands, the prefixes 66, F2, F3, REX and all
-- segments but fs, whose base the oracle's C library needs: the lifter has
-- one rule for both, and roundtrip/corpus/x86/02_segments.c runs it. Not made:
-- other displacements, rip-relative, 67, lock) run on this machine through a small
-- C oracle (test/cpu/oracle.c) and through the lifted IR in the reference
-- interpreter, from the same registers, flags and data memory. Registers,
-- the flag conditions the lifter defines, and memory must agree.
--
-- Not compared: what the CPU traps on (divide error: undefined in C too),
-- flags the lifter leaves unknown ("?"), and instructions still TODO
-- (counted in the report, so the coverage is visible).
module Cpu
  ( cpuTests
  , hexBytes
  ) where

import           Data.Bits ((.|.), testBit)
import           Data.Char (intToDigit)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Word (Word8)
import           Disasm.Core
  ( Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , semLift
  )
import           Disasm.IR
  ( BinOp(And, Or, Shl, Shr)
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , RegModel(rmRegs, rmViews)
  , Stmt(Set, Store, Todo)
  , viewRows
  )
import           Disasm.IR.Eval (Cfg(Cfg, cfgBits, cfgClobber, cfgResults), evalE, execStmt, initSt)
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Access (extraLoads)
import           Disasm.ISA.X86_64.Decode
  ( Base(GS)
  , D(dLen, dMn, dOps)
  , MemX(mBase, mIdx, mRip, mSeg)
  , Mn(Other)
  , Op(M, R)
  , Seg(Based)
  , decode
  , formatD
  , mnText
  , regName
  )
import           Disasm.ISA.X86_64.Sem (liftInsn, regModel, semantics)
import           GHC.Float (castDoubleToWord64, castFloatToWord32)
import           Numeric (readHex, showHex)
import           System.Directory (getTemporaryDirectory, removeFile)
import           System.IO (hClose, openTempFile)
import           System.Process (callProcess, readProcess)
import           Test.Tasty (TestTree, adjustOption, testGroup, withResource)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , classify
  , counterexample
  , elements
  , forAll
  , forAllShow
  , frequency
  , ioProperty
  , suchThat
  , tabulate
  , testProperty
  , vectorOf
  )

-- | Build the oracle once, run the property against it.
cpuTests :: TestTree
cpuTests = withResource buildOracle removeFile $ \getExe ->
  testGroup "x86 lifter"
    [ adjustOption (max (QuickCheckTests 40)) $ testProperty "x86 lifter matches the CPU" (propCpu getExe)
    , adjustOption (max (QuickCheckTests 20000)) $ testProperty "x86 lifter reads each memory operand once" propStoreOnce ]

buildOracle :: IO FilePath
buildOracle = do
  tmp <- getTemporaryDirectory
  -- (a name from a closed tag file; the program's own path is never opened
  -- here, so no descriptor of ours, inherited by a process another test
  -- spawns, keeps it open for writing: running it would fail as busy)
  (tag, h) <- openTempFile tmp "x86-oracle"
  hClose h
  let exe = tag ++ ".bin"
  callProcess "cc" ["-O1", "-o", exe, "test/cpu/oracle.c"]
  removeFile tag
  pure exe

xmmHalves :: [String]
xmmHalves = [ "xmm" ++ show n ++ h | n <- [0 .. 15 :: Int], h <- ["d", "h"] ]

regs16 :: [String]
regs16 = map (regName 64) [0 .. 15]

dataBase :: Integer
dataBase = 0x10000000

-- | The base of gs in the oracle (GSBASE there): above the data, so that
-- an address is only right if the sum wraps.
gsBase :: Integer
gsBase = 0x30000000

-- ---------------------------------------------------------------------------
-- Random instructions

data Case = Case
  { cBytes :: [Word8]
  , cRegs  :: [Integer]
  , cFlags :: Integer
  , cXmm   :: [Integer]           -- ^ the halves of the xmm registers, the low one first
  , cMem   :: [Word8]
  }

instance Show Case where
  show c = unwords [ hexBytes (cBytes c), maybe "?" formatD (decodeBytes (cBytes c)) ]
           ++ "\n  regs " ++ unwords [ r ++ "=" ++ showHex v "" | (r, v) <- zip regs16 (cRegs c) ]
           ++ "\n  flags " ++ showHex (cFlags c) ""
           ++ "\n  xmm " ++ unwords [ r ++ "=" ++ showHex v "" | (r, v) <- zip xmmHalves (cXmm c) ]

hexBytes :: [Word8] -> String
hexBytes = concatMap (\b -> [intToDigit (fromIntegral b `div` 16), intToDigit (fromIntegral b `mod` 16)])

decodeBytes :: [Word8] -> Maybe D
decodeBytes bs = decode 0x1000 (\i -> if i < length bs then Just (bs !! i) else Nothing)

-- | An encoding template: opcode bytes, ModRM reg field (Nothing: free),
-- immediate size (-1: 2 or 4 by operand size), register-only.
data Tpl = Tpl [Word8] (Maybe Int) Int Bool

templates :: [Tpl]
templates =
  [ Tpl [op] Nothing 0 False | base <- [0x00, 0x08 .. 0x38], op <- [base .. base + 3] ]
  ++ [ Tpl [op] Nothing 0 False | op <- [0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A, 0x8B, 0x63] ]
  ++ [ Tpl [0x80] (Just r) 1 False | r <- [0 .. 7] ] ++ [ Tpl [0x81] (Just r) (-1) False | r <- [0 .. 7] ]
  ++ [ Tpl [0x83] (Just r) 1 False | r <- [0 .. 7] ]
  ++ [ Tpl [0x69] Nothing (-1) False, Tpl [0x6B] Nothing 1 False ]
  ++ [ Tpl [op] (Just r) 1 False | op <- [0xC0, 0xC1], r <- [0 .. 7] ]
  ++ [ Tpl [op] (Just r) 0 False | op <- [0xD0, 0xD1, 0xD2, 0xD3], r <- [0 .. 7] ]
  ++ [ Tpl [0xF6] (Just 0) 1 False, Tpl [0xF7] (Just 0) (-1) False ]
  ++ [ Tpl [op] (Just r) 0 False | op <- [0xF6, 0xF7], r <- [2 .. 7] ]
  ++ [ Tpl [op] (Just r) 0 False | op <- [0xFE, 0xFF], r <- [0, 1] ]
  ++ [ Tpl [0x98] Nothing 0 False, Tpl [0x99] Nothing 0 False ]
  ++ [ Tpl [0x0F, op] Nothing 0 False | op <- [0x40 .. 0x4F] ++ [0xAF, 0xB6, 0xB7, 0xBE, 0xBF, 0xBC, 0xBD] ]
  ++ [ Tpl [0x0F, op] (Just 0) 0 False | op <- [0x90 .. 0x9F] ]
  ++ [ Tpl [0x0F, op] Nothing 0 True | op <- [0xA3, 0xAB, 0xB3, 0xBB] ]   -- bt* reg,reg (a memory bit string may leave the data area)
  ++ [ Tpl [0x0F, 0xBA] (Just r) 1 False | r <- [4 .. 7] ]
  ++ [ Tpl [0x0F, 0xA4] Nothing 1 False, Tpl [0x0F, 0xAC] Nothing 1 False
     , Tpl [0x0F, 0xA5] Nothing 0 False, Tpl [0x0F, 0xAD] Nothing 0 False ]
  ++ [ Tpl [0xF3, 0x0F, op] Nothing 0 False | op <- [0xB8, 0xBC, 0xBD] ]
  ++ [ Tpl [0x0F, op] Nothing (-2) False | op <- [0xC8 .. 0xCF] ]          -- bswap: no ModRM
  ++ [ Tpl [op] Nothing (-2) False | op <- [0xF8, 0xF9] ]                  -- clc, stc
  ++ sseTemplates ++ sseTemplates

-- | SSE: every opcode of the 0F page that the decoder knows with some
-- prefix ('usable' drops the others).
sseTemplates :: [Tpl]
sseTemplates =
  [ Tpl (pre ++ [0x0F, op]) Nothing 0 False
  | pre <- [[], [0x66], [0xF3], [0xF2]]
  , op <- [0x10 .. 0x17] ++ [0x28 .. 0x2F] ++ [0x50 .. 0x7F] ++ [0xD0 .. 0xFE], op `notElem` [0x70 .. 0x73] ]
  ++ [ Tpl (pre ++ [0x0F, op]) Nothing 1 False | pre <- [[], [0x66], [0xF3], [0xF2]], op <- [0x70, 0xC2, 0xC6] ]
  ++ [ Tpl [0x66, 0x0F, op] (Just r) 1 True | op <- [0x72, 0x73], r <- [0 .. 7] ]

genCase :: Gen Case
genCase = do
  Tpl opc rf imm regOnly <- elements templates
  p66 <- frequency [(4, pure False), (1, pure True)]
  rex <- frequency [(3, pure Nothing), (2, Just <$> elements [0x40 .. 0x4F])]
  seg <- frequency [(5, pure []), (2, pure [0x65]), (1, (: []) <$> elements [0x26, 0x2E, 0x36, 0x3E])]
  let -- F3 must come before REX; REX right before the opcode
      (pre, op) = case opc of
        (x : rest) | x `elem` [0x66, 0xF2, 0xF3] -> ([x], rest)
        _             -> ([], opc)
      rexB = maybe [] (: []) rex
      osz16 = p66 && maybe True (\r -> not (testBit r 3)) rex
  modrm <- if imm == -2 then pure [] else do
    reg <- maybe (choose (0, 7)) pure rf
    mem <- if regOnly then pure False else frequency [(7, pure False), (3, pure True)]
    if mem
      then do rm <- elements [0, 1, 2, 3, 5, 6, 7]; d <- choose (0, 64 :: Int)
              sib <- frequency [(2, pure Nothing), (1, Just . fromIntegral <$> choose (0, 255 :: Int))]
              pure $ case sib of
                Nothing -> [fromIntegral (0x40 + reg * 8 + rm), fromIntegral d]
                Just s  -> [fromIntegral (0x44 + reg * 8), s, fromIntegral d]
      else do rm <- choose (0, 7); pure [fromIntegral (0xC0 + reg * 8 + rm)]
  immB <- vectorOf (case imm of { -1 -> if osz16 then 2 else 4; n | n > 0 -> n; _ -> 0 }) arbitrary
  let bytes = seg ++ [ 0x66 | p66 ] ++ pre ++ rexB ++ op ++ modrm ++ immB
  rs <- vectorOf 16 genReg
  fl <- elements [0, 1, 0x40, 0x41, 0x80, 0x800, 0x880, 0x8C1, 0x4, 0x845] >>= \f -> (f .|.) <$> elements [0, 1]
  xs <- vectorOf 32 genHalf
  -- (aligned as the packed instructions need it, most of the time)
  mem <- concat <$> vectorOf 32 (bytesOf <$> genHalf)
  off <- frequency [(3, (16 *) <$> choose (0, 4)), (1, choose (0, 64))]
  -- a memory operand's base register is such that the address is in the data area
  let rs' = case decodeBytes bytes of
        Just d | ((b, before) : _) <- [ (b, segBase (mSeg m) + maybe 0 (\(i, sc) -> rs !! i * toInteger sc) (mIdx m)) | M m <- dOps d, Just b <- [mBase m] ] ->
          [ if i == b then (dataBase + off - before) `mod` 2 ^ (64 :: Int) else v | (i, v) <- zip [0 ..] rs ]
        _ -> rs
  pure (Case bytes rs' fl xs mem)
  where
    bytesOf v = [ fromInteger (v `div` 256 ^ i) | i <- [0 .. 7 :: Int] ]
    segBase s = case s of { Based GS -> gsBase; _ -> 0 }

-- | Half an xmm register: floats, what is special among them, and any bits.
genHalf :: Gen Integer
genHalf = frequency
  [ (4, (\a b -> a + b * 2 ^ (32 :: Int)) <$> genSingle <*> genSingle)
  , (3, toInteger . castDoubleToWord64 <$> ((/ 8) . fromIntegral <$> choose (-100000, 100000 :: Int)))
  , (1, toInteger . castDoubleToWord64 <$> elements [0, -0.0, 1 / 0, -1 / 0, 0 / 0, 1e300, 5e-324, 2147483648, -2147483648.5, 9.3e18])
  , (1, choose (0, 2 ^ (64 :: Int) - 1)) ]

genSingle :: Gen Integer
genSingle = frequency
  [ (6, toInteger . castFloatToWord32 <$> ((/ 8) . fromIntegral <$> choose (-3000, 3000 :: Int)))
  , (2, toInteger . castFloatToWord32 <$> elements [0, -0.0, 1 / 0, -1 / 0, 0 / 0, 1e38, 1e-45, 2147483648, 4e9])
  , (2, choose (0, 300))
  , (1, choose (0, 2 ^ (32 :: Int) - 1)) ]

genReg :: Gen Integer
genReg = frequency
  [ (3, choose (0, 300))
  , (3, choose (0, 2 ^ (64 :: Int) - 1))
  , (2, elements [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF
                 , 2 ^ (63 :: Int), 2 ^ (64 :: Int) - 1, 31, 32, 63, 64])
  , (1, (\x -> 2 ^ (64 :: Int) - x) <$> choose (1, 300)) ]

-- | Usable: decodes to exactly these bytes, to an instruction the decoder
-- knows (another could do anything), and never names rsp. (A base that is
-- the index too cannot be given the address.)
usable :: Case -> Bool
usable c = case decodeBytes (cBytes c) of
  Just d | Other _ <- dMn d -> False
         | otherwise -> dLen d == length (cBytes c) && all okOp (dOps d)
  Nothing -> False
  where okOp o = case o of
          R 4 _ -> False
          M m   -> mBase m `notElem` [Nothing, Just 4] && fmap fst (mIdx m) /= mBase m && mRip m == Nothing
          _     -> True

-- ---------------------------------------------------------------------------
-- Comparing

flagConds :: Integer -> [(String, Integer)]
flagConds f =
  let cf = testBit f 0; pf = testBit f 2; zf = testBit f 6; sf = testBit f 7; of' = testBit f 11
      b x = if x then 1 else 0
  in [ ("cc.e", b zf), ("cc.b", b cf), ("cc.be", b (cf || zf)), ("cc.s", b sf)
     , ("cc.l", b (sf /= of')), ("cc.le", b (zf || sf /= of')), ("cc.o", b of'), ("cc.p", b pf) ]

data Verdict = Same | Differ String | Skip String

judge :: Case -> String -> Verdict
judge c out = case words out of
  ("FAULT" : _) -> Skip "cpu trap"
  ("OK" : rest) | length rest == 50 ->
    let vals = map hexI (take 16 rest)
        fl = hexI (rest !! 16)
        xvals = map hexI (take 32 (drop 17 rest))
        memOut = rest !! 49
        insn = Instruction { insnAddr = 0x1000, insnUnits = length (cBytes c), insnMnemonic = ""
                           , insnOps = [], insnRaw = map fromIntegral (cBytes c), insnComment = Nothing }
        ss = liftInsn insn
        st0 = initSt (\r -> M.findWithDefault 0 r initRegs) memInit
        initRegs = M.fromList (("gs_base", gsBase) : zip regs16 (cRegs c) ++ flagConds (cFlags c) ++ concat [ (r, v) : slices r v | (r, v) <- zip xmmHalves (cXmm c) ])
        memInit a = let i = a - dataBase in if i >= 0 && i < 256 then fromIntegral (cMem c !! fromInteger i) else 0
    in case [ t | Todo t _ <- ss ] of
         (t : _) -> Skip ("todo " ++ takeWhile (/= ' ') t)
         [] -> case foldl (\acc s -> acc >>= step s) (Right (st0, [])) ss of
           Left why -> Skip ("lifter undefined: " ++ take 40 why)
           Right (st, unknown) ->
             let regDiffs = [ r ++ ": cpu " ++ showHex v "" ++ ", ir " ++ maybe "?" (`showHex` "") got
                            | (r, v) <- zip regs16 vals ++ zip xmmHalves xvals, r /= "rsp", r `notElem` unknown
                            , let got = evalE st (RegE r), got /= Just v ]
                 flagDiffs = [ f ++ ": cpu " ++ show v ++ ", ir " ++ show got
                             | (f, v) <- flagConds fl, f `notElem` unknown
                             , let got = evalE st (RegE f), got /= Just v ]
                 memIR = concat [ hexBytes [fromIntegral (maybe 0 id (evalE st (MemE (Const (dataBase + i)) 8)))] | i <- [0 .. 255] ]
                 memDiff = [ "memory differs" | memIR /= memOut ]
             in if null (regDiffs ++ flagDiffs ++ memDiff) then Same
                else Differ (intercalate "; " (regDiffs ++ flagDiffs ++ memDiff) ++ "\n  ir: " ++ show ss)
  _ -> Skip ("oracle said: " ++ take 40 out)
  where
    hexI s = case readHex s of { [(v, "")] -> v; _ -> -1 }
    -- A register written with no defined value (the lifter says the CPU
    -- leaves it undefined, e.g. a flag after a nonzero rotate count) is
    -- poisoned: not compared, and anything computed from it is poisoned
    -- too. Any other statement with an undefined operand ends the case.
    step s (st, poison) = case s of
      Set r e | any (`elem` poison) (exprRegs e) || evalE st e == Nothing -> Right (st, r : overlapping r ++ poison)
              | otherwise -> do
                  (st1, _) <- execStmt cfg0 st s
                  st2 <- foldl (\acc o -> acc >>= \x -> fst <$> execStmt cfg0 x o) (Right st1) (seenAs r)
                  let left = filter (`notElem` (r : partsOf r)) poison
                  pure (st2, [ p | p <- left, not (p `elem` overlapping r && all (`notElem` left) (partsOf p)) ])
      _ | any (`elem` poison) (stmtRegs s) -> Left ("reads an undefined register: " ++ show s)
        | otherwise -> (\(st', _) -> (st', poison)) <$> execStmt cfg0 st s
    -- an xmm register's halves and singles are the same bits
    partsOf r = maybe [] id (lookup r (viewRows (rmViews regModel)))
    wholesOf r = [ (w, ps) | (w, ps) <- viewRows (rmViews regModel), r `elem` ps ]
    overlapping r = partsOf r ++ map fst (wholesOf r)
    slices r v = [ (p, v `div` 2 ^ (32 * i) `mod` 2 ^ (32 :: Int)) | (i, p) <- zip [0 :: Int ..] (partsOf r) ]
    seenAs r = [ Set p (Bin And (Bin Shr (RegE r) (Const (32 * i))) (Const 0xFFFFFFFF)) | (i, p) <- zip [0 ..] (partsOf r) ]
               ++ [ Set w (foldr1 (Bin Or) [ Bin Shl (RegE p) (Const (32 * i)) | (i, p) <- zip [0 ..] ps ]) | (w, ps) <- wholesOf r ]
    cfg0 = Cfg { cfgBits = \r -> maybe 64 T.someBits (M.lookup r (rmRegs regModel)), cfgResults = [], cfgClobber = const [] }
    stmtRegs s = case s of
      Store a _ e -> exprRegs a ++ exprRegs e
      _ -> []
    exprRegs e = case e of
      RegE r -> [r]
      MemE a _ -> exprRegs a
      Bin _ a b -> exprRegs a ++ exprRegs b
      Un _ a -> exprRegs a
      Sel c a b -> exprRegs c ++ exprRegs a ++ exprRegs b
      _ -> []

propCpu :: IO FilePath -> Property
propCpu getExe = forAllShow (vectorOf 300 (genCase `suchThat` usable)) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  let line c = unwords ([hexBytes (cBytes c)] ++ map (`showHex` "") (cRegs c) ++ [showHex (cFlags c) ""] ++ map (`showHex` "") (cXmm c) ++ [hexBytes (cMem c)])
  out <- readProcess exe [] (unlines (map line cs))
  let verdicts = zip cs (zipWith judge cs (lines out ++ repeat "missing"))
      bad = [ (c, why) | (c, Differ why) <- verdicts ]
      tags = [ case v of { Same -> "same: " ++ mnOf c; Skip w -> w; Differ _ -> "DIFFER: " ++ mnOf c } | (c, v) <- verdicts ]
  pure $ tabulate "outcome" tags $ case bad of
    [] -> property True
    ((c, why) : _) -> counterexample (show c ++ "\n  " ++ why) False
  where mnOf c = maybe "?" (mnText . dMn) (decodeBytes (cBytes c))

-- ---------------------------------------------------------------------------
-- An instruction reads each memory operand once, and never reads memory it
-- has just stored to: the CPU computes the rest from that one value (see
-- "Disasm.IR.Typed.Access").

propStoreOnce :: Property
propStoreOnce = forAll genCase $ \c ->
  let insn = Instruction { insnAddr = 0x1000, insnUnits = length (cBytes c), insnMnemonic = ""
                         , insnOps = [], insnRaw = map fromIntegral (cBytes c), insnComment = Nothing }
      ss = semLift semantics insn
      bad = extraLoads ss
  in classify (any hasLoad ss) "reads memory" $
     counterexample (hexBytes (cBytes c) ++ ": " ++ show ss ++ "\n  extra loads: " ++ show bad) (null bad)
  where
    hasLoad st = or [ True | T.SomeExpr e <- T.stmtExprs st, T.SomeExpr (T.MemE _) <- T.subExprs e ]
