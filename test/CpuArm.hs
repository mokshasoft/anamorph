-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P4 for Thumb-2: the lifter against qemu's Cortex-M3.
--
-- As "Cpu" does for x86-64: random instructions, some behind an IT, run
-- under qemu-arm (test/cpu/oracle_arm.c) and through the lifted IR from the
-- same registers, flags and memory. Registers, all the flag conditions and
-- memory must agree. Instructions the manual calls UNPREDICTABLE are not
-- generated.
--
-- Needs arm-none-eabi-gcc (with newlib) and qemu-arm, which `nix develop`
-- has. Without them the property is not run, and its name says so.
module CpuArm
  ( cpuArmTests
  , regs13
  , dataBase
  , genReg
  , flagConds
  ) where

import           Cpu (hexBytes)
import           Data.Bits ((.&.), (.|.), shiftR, testBit)
import           Data.List (intercalate, isSuffixOf)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing)
import           Data.Word (Word16, Word64, Word8)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnMnemonic, insnOps)
  , Isa(isaDecode)
  , MemMode(Offset, PostIndex)
  , MemOff(ImmOff, NoOff, RegOff)
  , Operand(Mem, Reg, RegList, Shifted)
  )
import           Disasm.IR (Expr(Const, MemE, RegE), Stmt(IfGoto, Todo))
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , St
  , evalE
  , execStmt
  , initSt
  )
import           Disasm.ISA.Thumb2 (isa)
import           Disasm.ISA.Thumb2.Decode (D(dLen, dMn, dOps), decode)
import qualified Disasm.ISA.Thumb2.Mn as Mn
import           Disasm.ISA.Thumb2.Sem (liftInsn)
import           Numeric (readHex, showHex)
import           System.Directory (findExecutable, getTemporaryDirectory, removeFile)
import           System.Exit (ExitCode(ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process (callProcess, readProcessWithExitCode)
import           Test.Tasty (TestTree, adjustOption, testGroup, withResource)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , counterexample
  , elements
  , forAllShow
  , frequency
  , ioProperty
  , once
  , suchThatMap
  , tabulate
  , testProperty
  , vectorOf
  )

cpuArmTests :: IO TestTree
cpuArmTests = do
  tools <- mapM findExecutable ["arm-none-eabi-gcc", "qemu-arm"]
  pure $ if any isNothing tools
    then testProperty "Thumb-2 lifter: NOT RUN (no arm-none-eabi-gcc or qemu-arm on PATH)" (once True)
    else withResource buildOracle removeFile $ \getExe -> testGroup "Thumb-2 lifter"
      [ adjustOption (max (QuickCheckTests 40)) $ testProperty "Thumb-2 lifter matches the CPU" (propCpu getExe) ]

buildOracle :: IO FilePath
buildOracle = do
  tmp <- getTemporaryDirectory
  (exe, h) <- openTempFile tmp "arm-oracle"
  hClose h
  callProcess "arm-none-eabi-gcc"
    ["-mcpu=cortex-m3", "-mthumb", "-O1", "--specs=nano.specs", "--specs=rdimon.specs", "-o", exe, "test/cpu/oracle_arm.c"]
  pure exe

regs13 :: [String]
regs13 = ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "sb", "sl", "fp", "ip"]

dataBase :: Integer
dataBase = 0x10000000

-- ---------------------------------------------------------------------------
-- Random instructions

data Case = Case
  { cIt   :: Maybe Word16          -- ^ an IT in front, with this condition
  , cInsn :: [Word16]
  , cRegs :: [Integer]
  , cFlags :: Integer              -- ^ N, Z, C, V in bits 31 to 28
  , cMem  :: [Word8]
  }

instance Show Case where
  show c = hexBytes (codeBytes c) ++ "  " ++ maybe "?" showInsn (insnOf c)
           ++ "\n  regs " ++ unwords [ r ++ "=" ++ showHex v "" | (r, v) <- zip regs13 (cRegs c) ]
           ++ "\n  nzcv " ++ showHex (cFlags c `shiftR` 28) ""
    where showInsn i = insnMnemonic i ++ " " ++ show (insnOps i)

codeBytes :: Case -> [Word8]
codeBytes c = concat [ [fromIntegral (w .&. 0xFF), fromIntegral (w `shiftR` 8)] | w <- halfwords c ]

halfwords :: Case -> [Word16]
halfwords c = maybe [] (\k -> [0xBF08 .|. (k * 16)]) (cIt c) ++ cInsn c

-- | The instruction, decoded in its place after the IT.
insnOf :: Case -> Maybe Instruction
insnOf c = either (const Nothing) Just (isaDecode isa img (0x1000 + it))
  where
    it = maybe 0 (const 2) (cIt c) :: Word64
    bs = codeBytes c
    img = Image { imgSpans = [(0x1000, fromIntegral (length bs))]
                , imgRead = \a -> if a >= 0x1000 && a < 0x1000 + fromIntegral (length bs)
                                    then Just (fromIntegral (bs !! fromIntegral (a - 0x1000))) else Nothing }

-- | Halfwords from one of the encoding groups: fixed bits and random ones.
genHalfwords :: Gen [Word16]
genHalfwords = frequency
  [ (4, one 0x0000 0x3FFF)                          -- shifts, add/sub, mov/cmp immediate
  , (4, one 0x4000 0x03FF)                          -- data processing
  , (1, one 0x4400 0x02FF)                          -- high registers
  , (1, one 0xB200 0x00FF), (1, one 0xBA00 0x00FF)  -- extend, reverse
  , (1, one 0x5000 0x0FFF), (1, one 0x6000 0x1FFF), (1, one 0x8000 0x0FFF)   -- load/store
  , (1, one 0xC000 0x0FFF)                          -- ldm/stm
  , (5, two 0xEA00 0x01FF 0x0000 0x7FFF)            -- data processing, shifted register
  , (5, two 0xF000 0x05FF 0x0000 0x7FFF)            -- data processing, modified immediate
  , (3, two 0xF200 0x05FF 0x0000 0x7FFF)            -- plain immediate, bit fields, saturate
  , (3, two 0xFA00 0x00FF 0xF000 0x0FFF)            -- register shifts, extend, reverse, clz
  , (2, two 0xFB00 0x001F 0x0000 0xFFFF)            -- multiply
  , (3, two 0xFB80 0x007F 0x0000 0xFFFF)            -- long multiply, divide
  , (2, two 0xF800 0x01FF 0x0000 0xFFFF)            -- load/store
  , (2, two 0xE840 0x01BF 0x0000 0xFFFF)            -- load/store dual
  , (1, two 0xF380 0x000F 0x8800 0x0000)            -- msr apsr_nzcvq
  , (1, two 0xE880 0x003F 0x0000 0x1FFF), (1, two 0xE900 0x003F 0x0000 0x1FFF) ]   -- ldm/stm
  where
    one b m = (\x -> [b .|. (x .&. m)]) <$> arbitrary
    two b m b' m' = (\x y -> [b .|. (x .&. m), b' .|. (y .&. m')]) <$> arbitrary <*> arbitrary

genCase :: Gen Case
genCase = do
  (ws, d) <- genHalfwords `suchThatMap` usable
  it <- frequency [(3, pure Nothing), (1, Just <$> choose (0, 13))]
  rs <- vectorOf 13 genReg
  fl <- choose (0, 15)
  mem <- vectorOf 256 arbitrary
  target <- (* 4) <$> choose (16, 47)
  small <- choose (0, 15)
  let set r v = [ if n == r then v else x | (n, x) <- zip regs13 rs ]
      -- the address of a memory operand is in the data area
      rs' = case [ m | m@Mem {} <- dOps d ] of
        Mem b off mode : _ -> case off of
          NoOff -> set b (dataBase + target)
          ImmOff neg n | mode == PostIndex -> set b (dataBase + target)
                       | otherwise -> set b ((dataBase + target - (if neg then negate n else n)) `mod` 2 ^ (32 :: Int))
          -- the index shifted stays under 16: the access stays in the area
          RegOff x sh -> [ if n == b then dataBase + target else if n == x then small `shiftR` fromInteger sh else v | (n, v) <- zip regs13 rs ]
        _ | dMn d `elem` multiple, Reg b : _ <- dOps d -> set (filter (/= '!') b) (dataBase + 128)
          | otherwise -> rs
  pure (Case it ws rs' (fl * 0x10000000) mem)

multiple :: [Mn.Mn]
multiple = [Mn.Ldm, Mn.Ldmdb, Mn.Stm, Mn.Stmdb]

-- | An instruction the lifter should know, on r0-r12 only, and with a
-- defined result.
usable :: [Word16] -> Maybe ([Word16], D)
usable ws = case ws of
  [w] -> ok =<< decode 0x1000 w Nothing
  (w : w' : _) -> ok =<< decode 0x1000 w (Just w')
  [] -> Nothing
  where
    ok d | dLen d == 2 * length ws, dMn d `elem` known, all (`elem` regs13) (regsIn d), defined d = Just (ws, d)
         | otherwise = Nothing
    regsIn d = [ filter (/= '!') r | o <- dOps d, r <- names o ]
    names o = case o of
      Reg r -> [r]
      Shifted r _ _ -> [r]
      RegList rs -> rs
      Mem b off _ -> b : [ x | RegOff x _ <- [off] ]
      _ -> []
    defined d
      -- bits that must be zero or one, and Rm given twice
      | dMn d `elem` [Mn.Ssat, Mn.Usat, Mn.Sbfx, Mn.Ubfx, Mn.Bfi, Mn.Bfc], [v, w] <- ws
      , v .&. 0x0400 /= 0 || w .&. 0x0020 /= 0 = False
      | dMn d `elem` [Mn.Uxtb, Mn.Uxth, Mn.Sxtb, Mn.Sxth], [_, w] <- ws = w .&. 0x0040 == 0
      | dMn d `elem` [Mn.Sdiv, Mn.Udiv], [_, w] <- ws = w .&. 0xF000 == 0xF000
      | dMn d `elem` [Mn.Clz, Mn.Rbit, Mn.Rev, Mn.Rev16, Mn.Revsh], [v, w] <- ws = v .&. 15 == w .&. 15
      | dMn d `elem` [Mn.Umull, Mn.Smull, Mn.Umlal, Mn.Smlal, Mn.Ldrd]
      , Reg a : Reg b : _ <- dOps d, a == b = False
      | [Reg b, RegList rs] <- dOps d = length rs >= length ws && not ("!" `isSuffixOf` b && filter (/= '!') b `elem` rs)
      | Mem b off mode : _ <- [ m | m@Mem {} <- dOps d ] =
          (mode == Offset || b `notElem` [ r | Reg r <- dOps d ])
          && case off of { RegOff x _ -> x /= b && x `notElem` stored d; _ -> True }
          && (dMn d `notElem` stores || b `notElem` stored d)
      | otherwise = True
    -- (the test gives the address registers values: not also as data stored)
    stored d = if dMn d `elem` stores then [ r | Reg r <- dOps d ] else []
    stores = [Mn.Str, Mn.Strb, Mn.Strh, Mn.Strd]
    known = multiple ++ stores ++
      [ Mn.Adc, Mn.Add, Mn.Addw, Mn.And, Mn.Asr, Mn.Bfc, Mn.Bfi, Mn.Bic, Mn.Clz, Mn.Cmn, Mn.Cmp, Mn.Eor
      , Mn.Ldr, Mn.Ldrb, Mn.Ldrd, Mn.Ldrh, Mn.Ldrsb, Mn.Ldrsh, Mn.Lsl, Mn.Lsr, Mn.Mla, Mn.Mls, Mn.Mov
      , Mn.Movt, Mn.Movw, Mn.Msr, Mn.Mul, Mn.Mvn, Mn.Orn, Mn.Orr, Mn.Rbit, Mn.Rev, Mn.Rev16, Mn.Revsh, Mn.Ror
      , Mn.Rrx, Mn.Rsb, Mn.Sbc, Mn.Sbfx, Mn.Sdiv, Mn.Smlal, Mn.Smull, Mn.Ssat, Mn.Sub, Mn.Subw, Mn.Sxtb
      , Mn.Sxth, Mn.Teq, Mn.Tst, Mn.Ubfx, Mn.Udiv, Mn.Umlal, Mn.Umull, Mn.Usat, Mn.Uxtb, Mn.Uxth ]

genReg :: Gen Integer
genReg = frequency
  [ (3, choose (0, 40))
  , (3, choose (0, 2 ^ (32 :: Int) - 1))
  , (3, elements [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 31, 32, 33])
  , (1, (\x -> 2 ^ (32 :: Int) - x) <$> choose (1, 300)) ]

-- ---------------------------------------------------------------------------
-- Comparing

flagConds :: Integer -> [(String, Integer)]
flagConds f =
  let n = testBit f 31; z = testBit f 30; c = testBit f 29; v = testBit f 28
      b x = if x then 1 else 0
  in [ ("cc.eq", b z), ("cc.cs", b c), ("cc.mi", b n), ("cc.vs", b v)
     , ("cc.hi", b (c && not z)), ("cc.lt", b (n /= v)), ("cc.le", b (z || n /= v)) ]

data Verdict = Same | Differ String | Skip String

judge :: Case -> String -> Verdict
judge c out = case words out of
  ("OK" : rest) | length rest == 15, Just insn <- insnOf c ->
    let vals = map hexI (take 14 rest)
        memOut = rest !! 14
        ss = liftInsn insn
        st0 = initSt (\r -> M.findWithDefault 0 r regs0) mem0
        regs0 = M.fromList (zip regs13 (cRegs c) ++ flagConds (cFlags c))
        mem0 a = let i = a - dataBase in if i >= 0 && i < 256 then fromIntegral (cMem c !! fromInteger i) else 0
    in case [ t | Todo t _ <- ss ] of
         t : _ -> Differ ("not lifted: " ++ t)
         [] -> case run st0 ss of
           Left why -> Skip ("lifter undefined: " ++ take 40 why)
           Right st ->
             let diffs = [ r ++ ": cpu " ++ showHex v "" ++ ", ir " ++ maybe "?" (`showHex` "") got
                         | (r, v) <- zip regs13 vals ++ flagConds (vals !! 13)
                         , let got = evalE st (RegE r), got /= Just v ]
                 memIR = hexBytes [ maybe 0 fromIntegral (evalE st (MemE (Const (dataBase + i)) 8)) | i <- [0 .. 255] ]
                 memDiff = [ "memory differs" | memIR /= memOut ]
             in if null (diffs ++ memDiff) then Same
                else Differ (intercalate "; " (diffs ++ memDiff) ++ "\n  ir: " ++ show ss)
  _ -> Differ ("the oracle said: " ++ take 300 out)
  where
    hexI s = case readHex s of { [(v, "")] -> v; _ -> -1 }
    -- a false IT condition jumps over the rest
    run :: St -> [Stmt] -> Either String St
    run st [] = Right st
    run st (s : ss) = case s of
      IfGoto e _ -> case evalE st e of
        Just 0  -> run st ss
        Just _  -> Right st
        Nothing -> Left "condition"
      _ -> execStmt cfg0 st s >>= \(st', _) -> run st' ss
    cfg0 = Cfg { cfgBits = bits, cfgResults = [], cfgClobber = const [] }
    bits r | r == "tmp" = 64
           | take 3 r == "cc." = 1
           | otherwise = 32

propCpu :: IO FilePath -> Property
propCpu getExe = forAllShow (vectorOf 300 genCase) (const "a batch of 300") $ \cs -> ioProperty $ do
  exe <- getExe
  let line c = unwords ([hexBytes (codeBytes c)] ++ map (`showHex` "") (cRegs c) ++ [showHex (cFlags c) "", hexBytes (cMem c)])
  -- One instruction from a given state has one outcome. So what differs must
  -- differ again in a new machine, and one that does not finish says why: an
  -- emulator short of memory is not a wrong lifter.
  let attempt = do
        (code, out, err) <- readProcessWithExitCode "qemu-arm" ["-cpu", "cortex-m3", exe] (unlines (map line cs))
        let ended = if code == ExitSuccess then "nothing" else "nothing (" ++ show code ++ ", here or before: " ++ take 200 err ++ ")"
            verdicts = zip cs (zipWith judge cs (lines out ++ repeat ended))
        pure (verdicts, [ (c, why) | (c, Differ why) <- verdicts ])
  (verdicts, bad) <- attempt
  again <- if null bad then pure [] else snd <$> attempt
  let tags = [ case v of { Same -> "same: " ++ mnOf c; Skip w -> w; Differ _ -> "DIFFER: " ++ mnOf c } | (c, v) <- verdicts ]
  pure $ tabulate "outcome" tags $ case again of
    [] -> tabulate "differed once, not again" [ take 100 why | (_, why) <- take 1 bad ] (property True)
    ((c, why) : _) -> counterexample (show c ++ "\n  " ++ why) False
  where mnOf = maybe "?" (Mn.mnText . dMn . snd) . usable . cInsn
