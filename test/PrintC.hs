-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | P3: the C printer against the IR's meaning.
--
-- Random expressions over variables of every C width (uint8_t v8,
-- uint16_t v16, uint32_t v32, uint64_t v64) are printed with the
-- decompiler's printer, compiled in one batch with clang and UBSan (no
-- -fwrapv: signed overflow counts as a failure too), and run on random
-- values. Each result, as uint64_t, must equal 'evalE' of the expression;
-- where the IR has no value (division by zero, Unk), the C is not run.
module PrintC (printTests) where

import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Disasm.Decompile.Print (printExpr, printExprN)
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64, SDiv, SDiv64,
          Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod, UMulHi64, Xor )
  , Expr(Bin, Const, RegE, Sel, Un)
  , RegModel
        ( RegModel, rmAddrBits, rmArgRegs, rmArgsPositional, rmCallerSave, rmCallPush, rmCodePtr,
          rmIO, rmLinkReg, rmMemSym, rmModes, rmOverlaps, rmParts, rmPtrSym, rmRegs, rmRetRegs,
          rmSP, rmSplit, rmStackDown, rmVirtual )
  , UnOp(Clz64, Ctz64, Inv, Neg, Not, Popcnt, SExt16, SExt32, SExt64, SExt8)
  )
import           Disasm.IR.Eval (evalE, initSt)
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Numeric (readHex, showHex)
import           System.Directory (getTemporaryDirectory, makeAbsolute, removeFile)
import           System.Exit (ExitCode(ExitFailure, ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process (readProcessWithExitCode)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , counterexample
  , elements
  , frequency
  , ioProperty
  , testProperty
  , vectorOf
  )
import           Typed (genTWith)

printTests :: TestTree
printTests = adjustOption (max (QuickCheckTests 30)) $ testGroup "C printer"
  [ testProperty "C printer matches the IR (UBSan)" propPrint
  , testProperty "C printer matches the IR (UBSan, typed expressions lowered)" propPrintT ]

vars :: [(String, Int)]
vars = [("v8", 8), ("v16", 16), ("v32", 32), ("v64", 64)]

bitsOf :: String -> Int
bitsOf v = maybe 64 id (lookup v vars)

rm :: RegModel
rm = RegModel
  { rmOverlaps = \r -> [r], rmParts = \r -> [r], rmSplit = const []
  , rmVirtual = const False, rmModes = [], rmArgRegs = [], rmCallerSave = []
  , rmRetRegs = [], rmArgsPositional = True
  , rmRegs = T.regFile [ T.SomeReg (T.Reg v w) | (v, n) <- vars, Just (T.SomeW w) <- [T.someW n] ]
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmIO = const False
  , rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 64 }

-- ---------------------------------------------------------------------------
-- Generators: the shapes lifters produce (masks, sign extensions, shifts by
-- constants near the widths) as well as arbitrary combinations.

genE :: Int -> Gen Expr
genE 0 = leaf
genE n = frequency
  [ (2, leaf)
  , (6, Bin <$> elements binOps <*> sub <*> sub)
  , (3, Un <$> elements unOps <*> sub)
  , (2, (\o a k -> Bin o a (Const k)) <$> elements [Shl, Shr, Sar16, Sar32, Sar64] <*> sub <*> choose (0, 70))
  , (2, (\a m -> Bin And a (Const m)) <$> sub <*> elements [0xFF, 0xFFFF, 0xFFFFFFFF, 0xFFFFFF00, 0x3F, 0x1F])
  , (1, (\o a b -> Bin o a (Bin And b (Const 0x3F))) <$> elements [Shl, Shr, Sar64] <*> sub <*> sub)
  , (1, Sel <$> sub <*> sub <*> sub) ]
  where sub = genE (n - 1)

leaf :: Gen Expr
leaf = frequency
  [ (5, RegE . fst <$> elements vars)
  , (3, Const <$> elements [0, 1, 2, 3, 7, 31, 32, 63, 64, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF
                           , 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x55555556, 0x80808081
                           , 2 ^ (63 :: Int), 2 ^ (64 :: Int) - 1])
  , (1, Const . negate <$> choose (1, 9)) ]

binOps :: [BinOp]
binOps = [ Add, Sub, Mul, And, Or, Xor, Shl, Shr, Sar16, Sar32, Sar64, SDiv, SMod, SDiv64, SMod64
         , UDiv, UMod, UMulHi64, SMulHi64, Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe, LAnd, LOr ]

unOps :: [UnOp]
unOps = [Neg, Not, Inv, SExt8, SExt16, SExt32, SExt64, Popcnt, Ctz64, Clz64]

genVals :: Gen [Integer]
genVals = mapM gen vars
  where gen (_, w) = frequency
          [ (3, choose (0, 2 ^ w - 1))
          , (2, elements [ v `mod` 2 ^ w | v <- [0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF
                                                , 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 2 ^ (63 :: Int)
                                                , 2 ^ (64 :: Int) - 1] ])
          , (1, choose (0, min 300 (2 ^ w - 1))) ]

-- ---------------------------------------------------------------------------

-- | Expressions, each with a demand (64: the whole value; 8/16/32: only the
-- low bits, as an assignment to a narrow variable keeps), and values.
data Batch = Batch [(Expr, Int)] [[Integer]]

instance Show Batch where
  show (Batch es _) = show (length es) ++ " expressions"

instance Arbitrary Batch where
  arbitrary = Batch <$> vectorOf 150 ((,) <$> (choose (1, 5) >>= genE) <*> elements [64, 64, 32, 16, 8])
                    <*> vectorOf 6 genVals

-- | The header the decompiler's output includes (the tests run from disasm/).
fwdecH :: IO FilePath
fwdecH = makeAbsolute "include/fwdec.h"

propPrint :: Batch -> Property
propPrint (Batch ens vss) = ioProperty $ do
  tmp <- getTemporaryDirectory
  hdr <- fwdecH
  (src, h) <- openTempFile tmp "p3.c"
  hClose h
  (exe, h2) <- openTempFile tmp "p3"
  hClose h2
  let es = map fst ens
      texts = [ if n == 64 then printExpr rm bitsOf e
                else "(uint" ++ show n ++ "_t)(" ++ printExprN rm bitsOf n e ++ ")" | (e, n) <- ens ]
      fn i t = "static uint64_t f" ++ show (i :: Int)
               ++ "(uint8_t v8, uint16_t v16, uint32_t v32, uint64_t v64) { (void)v8; (void)v16; (void)v32; (void)v64; return "
               ++ t ++ "; }"
      prog = unlines $
        [ "#include <stdint.h>", "#include <stdio.h>", "#include \"" ++ hdr ++ "\"" ]
        ++ zipWith fn [0 ..] texts
        ++ [ "typedef uint64_t (*F)(uint8_t, uint16_t, uint32_t, uint64_t);"
           , "static F fs[] = {" ++ intercalate ", " [ "f" ++ show i | i <- [0 .. length es - 1] ] ++ "};"
           , "int main(void) { int i; unsigned long long a, b, c, d;"
           , "  while (scanf(\"%d %llx %llx %llx %llx\", &i, &a, &b, &c, &d) == 5)"
           , "    printf(\"%llx\\n\", (unsigned long long)fs[i](a, b, c, d));"
           , "  return 0; }" ]
  writeFile src prog
  (cc, _, cerr) <- readProcessWithExitCode "clang"
    ["-x", "c", "-std=gnu11", "-O1", "-w", "-fsanitize=undefined", "-fno-sanitize-recover=all", src, "-o", exe] ""
  r <- case cc of
    ExitFailure _ -> pure (counterexample ("C does not compile:\n" ++ take 1500 cerr) False)
    ExitSuccess -> do
      let cases = [ (i, vs, v `mod` 2 ^ n) | (i, (e, n)) <- zip [0 :: Int ..] ens, vs <- vss
                                           , Just v <- [evalE (st vs) e] ]
          input = unlines [ unwords (show i : map (`showHex` "") vs) | (i, vs, _) <- cases ]
      (_, out, err) <- readProcessWithExitCode exe [] input
      let got = map (\l -> case readHex l of { [(v, "")] -> Just v; _ -> Nothing }) (lines out)
          bad = [ (i, vs, v, g) | ((i, vs, v), g) <- zip cases (got ++ repeat Nothing), g /= Just v ]
          lineOf = case words (map (\c -> if c == ':' then ' ' else c) err) of
                     (_ : l : _) -> reads l
                     _ -> []
      pure $ case (lines err, bad) of
        (e1 : _, _) ->
          -- three #include lines come before f0
          let i = case lineOf of { [(l, "")] -> l - 4; _ -> -1 } :: Int
          in counterexample (e1 ++ "\n  expr: " ++ (if i >= 0 && i < length es then show (ens !! i) ++ "\n  C:    " ++ texts !! i else "?")) False
        ([], (i, vs, v, g) : _) ->
          counterexample ("IR " ++ showHex v "" ++ ", C " ++ maybe "nothing" (`showHex` "") g
                          ++ "\n  values " ++ show (zip (map fst vars) vs)
                          ++ "\n  expr: " ++ show (ens !! i) ++ "\n  C:    " ++ texts !! i) False
        _ -> property True
  removeFile src
  removeFile exe
  pure r
  where
    st vs = initSt (\r -> M.findWithDefault 0 r (M.fromList (zip (map fst vars) vs))) (const 0)

-- ---------------------------------------------------------------------------
-- The printer's real input: typed expressions, lowered

-- | The test's variables at their widths.
varRegs :: T.SW w -> [T.Reg w]
varRegs w = [ T.Reg n w | (n, b) <- vars, b == T.bitsW w ]

newtype TBatch = TBatch Batch

instance Show TBatch where
  show (TBatch b) = show b

instance Arbitrary TBatch where
  arbitrary = do
    es <- vectorOf 150 $ do
      T.SomeW w <- elements [T.SomeW T.SW8, T.SomeW T.SW16, T.SomeW T.SW32, T.SomeW T.SW64, T.SomeW T.SW1]
      d <- choose (1, 4)
      e <- genTWith varRegs False w d
      n <- elements [64, 64, 32, 16, 8]
      pure (Lo.exact e, n)
    TBatch . Batch es <$> vectorOf 6 genVals

propPrintT :: TBatch -> Property
propPrintT (TBatch b) = propPrint b
