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

import           Anamorph.C.PrintE (PCfg(MkPCfg), pe, prD)
import           Data.Char (isDigit)
import           Data.List (intercalate, isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as M
import           Disasm.Decompile.CText (ceText)
import           Disasm.Decompile.Pointers (Kind(Floating, Signed, Unsigned))
import           Disasm.Decompile.Print (printAccesses, printExpr, printExprN, stype)
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Fp, FpIs, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64,
          SDiv, SDiv64, Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod,
          UMulHi64, Xor )
  , Expr(Bin, Const, RegE, Sel, Un)
  , MemSym(MemVar)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , UnOp(Clz64, Ctz64, FpTo, Inv, Neg, Not, Popcnt, Sat32, SExt16, SExt32, SExt64, SExt8)
  , simplifyE
  , views
  )
import           Disasm.IR.Eval (evalE, initSt)
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Simplify (toU)
import           Disasm.Notes
  ( Field(Field)
  , GlobalNote(gnType)
  , Notes(nGlobals, nStructs)
  , Scalar(I16, I8, U32, U8)
  , Struct(Struct)
  , Type(Array, Structs)
  , checkNotes
  , noGlobal
  , noNotes
  )
import           Numeric (readHex, showHex)
import           System.Directory (doesFileExist, getTemporaryDirectory, makeAbsolute, removeFile)
import           System.Environment (getEnvironment)
import           System.Exit (ExitCode(ExitFailure, ExitSuccess))
import           System.IO (hClose, openTempFile)
import           System.Process
  ( CreateProcess(env)
  , proc
  , readCreateProcessWithExitCode
  , readProcessWithExitCode
  )
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , choose
  , conjoin
  , counterexample
  , elements
  , sublistOf
  , forAll
  , frequency
  , ioProperty
  , testProperty
  , vectorOf
  )
import           Typed (genTWith)

printTests :: TestTree
printTests = adjustOption (max (QuickCheckTests 30)) $ testGroup "C printer"
  [ testProperty "C printer matches the IR (UBSan)" propPrint
  , testProperty "C printer matches the IR (UBSan, typed expressions lowered)" propPrintT
  , testProperty "C printer for an int of 16 bits matches the IR there (UBSan)" (propInt16 True)
  , testProperty "C printer for an int of 16 bits matches the IR where it has 32 (UBSan)" (propInt16 False)
  , testProperty "C printer: arrays and records are at the address the IR computes" propAccess
  , testProperty "formal printer (Anamorph.C.PrintE) matches the IR (UBSan)" propPrintE ]

vars :: [(String, Int)]
vars = [("v8", 8), ("v16", 16), ("v32", 32), ("v64", 64)]

bitsOf :: String -> Int
bitsOf v = maybe 64 id (lookup v vars)

rm :: RegModel
rm = RegModel
  { rmViews = views []
  , rmVirtual = const False, rmModes = [], rmModesAtCalls = [], rmRareArgs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False, rmArgRegs = [], rmCallerSave = []
  , rmRetRegs = [], rmArgOrder = [map (: []) ["a", "b"]]
  , rmRegs = T.regFile [ T.SomeReg (T.Reg v w) | (v, n) <- vars, Just (T.SomeW w) <- [T.someW n] ]
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmControl = const Nothing, rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  , rmCodeBits = 0, rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 64, rmIntBits = 32, rmPointerArgs = [] }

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
                           , 0x3F800000, 0xC0490FDB, 0x7F800000, 1, 0x3FF0000000000000, 0xC00921FB54442D18
                           , 2 ^ (63 :: Int), 2 ^ (64 :: Int) - 1])
  , (1, Const . negate <$> choose (1, 9)) ]

binOps :: [BinOp]
binOps = [ Add, Sub, Mul, And, Or, Xor, Shl, Shr, Sar16, Sar32, Sar64, SDiv, SMod, SDiv64, SMod64
         , UDiv, UMod, UMulHi64, SMulHi64, Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe, LAnd, LOr ]
         ++ [ Fp n o | n <- [32, 64], o <- [minBound ..] ] ++ [ FpIs n o | n <- [32, 64], o <- [minBound ..] ]

unOps :: [UnOp]
unOps = [Neg, Not, Inv, SExt8, SExt16, SExt32, SExt64, Popcnt, Ctz64, Clz64, Sat32] ++ map FpTo [minBound ..]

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
propPrint (Batch ens vss) = forAll kindsOf $ \sg -> runTexts False sg [] ens (textsOf rm sg ens) vss

textsOf :: RegModel -> M.Map String Kind -> [(Expr, Int)] -> [String]
textsOf m sg ens =
  [ if n == 64 then printExpr m bitsOf sg e
      else "(uint" ++ show n ++ "_t)(" ++ printExprN m bitsOf sg n e ++ ")" | (e, n) <- ens ]

-- | What is printed for a machine whose int has 16 bits, compiled for one and
-- for the host. (There is no 128-bit integer on the former.)
propInt16 :: Bool -> Batch -> Property
propInt16 there (Batch ens vss) = forAll kindsOf $ \sg -> runTexts there sg [] small (textsOf rm { rmIntBits = 16 } sg small) vss
  where
    small = [ x | x@(e, _) <- ens, not (wide e) ]
    wide e = case e of
      Bin op a b -> op `elem` [UMulHi64, SMulHi64] || wide a || wide b
      Un _ a -> wide a
      Sel c a b -> any wide [c, a, b]
      _ -> False

-- | How the variables are declared: in any way, the meaning is the same.
kindsOf :: Gen (M.Map String Kind)
kindsOf = M.fromList <$> mapM (\(v, n) -> (,) v <$> elements ([Unsigned, Signed] ++ [ Floating | n >= 32 ])) vars

-- | Compile and run texts, each of which must have its expression's value:
-- for the host, or with the C of a machine whose int has 16 bits. For that
-- the functions are compiled to LLVM's language for such a machine (MSP430),
-- in which the width of every operation is written out, and that for the host.
runTexts :: Bool -> M.Map String Kind -> [String] -> [(Expr, Int)] -> [String] -> [[Integer]] -> Property
runTexts int16 = runTextsP int16 []

-- (the variables of ptrs declared pointers, holding the arguments as
-- addresses)
runTextsP :: Bool -> [String] -> M.Map String Kind -> [String] -> [(Expr, Int)] -> [String] -> [[Integer]] -> Property
runTextsP int16 ptrs sg decls ens texts vss = ioProperty $ do
  tmp <- getTemporaryDirectory
  hdr <- fwdecH
  (src, h) <- openTempFile tmp "p3.c"
  hClose h
  -- (the program's path is never opened here: a descriptor of ours open on
  -- it, inherited by a process another test spawns meanwhile, made running
  -- it fail with "text file busy")
  let exe = src ++ ".bin"
  let es = map fst ens
      fn i t = (if int16 then "" else "static ") ++ "uint64_t f" ++ show (i :: Int)
               ++ "(uint8_t a8, uint16_t a16, uint32_t a32, uint64_t a64) { " ++ params ++ "return "
               ++ t ++ "; }"
      params = concat [ (if v `elem` ptrs then "uint8_t *" ++ v ++ " = (uint8_t *)(uintptr_t)a" ++ show n
                         else stype k n ++ " " ++ v ++ " = " ++ (if k == Floating then "as_f" ++ show n ++ "(a" ++ show n ++ ")" else 'a' : show n)) ++ "; (void)" ++ v ++ "; "
                      | (v, n) <- vars, let k = M.findWithDefault Unsigned v sg ]
      header = [ "#include <stdint.h>", if int16 then "" else "#include <stdio.h>", "#include \"" ++ hdr ++ "\"" ]
      functions = header ++ decls ++ zipWith fn [0 ..] texts
      caller =
           [ "typedef uint64_t (*F)(uint8_t, uint16_t, uint32_t, uint64_t);"
           , "static F fs[] = {" ++ intercalate ", " [ "f" ++ show i | i <- [0 .. length es - 1] ] ++ "};"
           , "int main(void) { int i; unsigned long long a, b, c, d;"
           , "  while (scanf(\"%d %llx %llx %llx %llx\", &i, &a, &b, &c, &d) == 5)"
           , "    printf(\"%llx\\n\", (unsigned long long)fs[i](a, b, c, d));"
           , "  return 0; }" ]
  (cc, _, cerr) <- if not int16
    then do
      writeFile src (unlines (functions ++ caller))
      clang (["-x", "c", "-O1", "-fno-sanitize-recover=all", src, "-o", exe, "-lm"] ++ checked)
    else do
      writeFile src (unlines functions)
      let ll = exe ++ ".ll"
          callerC = exe ++ ".c"
      r1@(c1, _, _) <- clang16 (["-x", "c", "-target", "msp430", "-ffreestanding", "-O0", "-fsanitize-trap=undefined", "-S", "-emit-llvm", src, "-o", ll] ++ checked)
      case c1 of
        ExitFailure _ -> pure r1
        ExitSuccess -> do
          text <- readFile ll
          length text `seq` writeFile ll (unlines (map plainLine (filter (not . ofTarget) (lines text))))
          writeFile callerC (unlines (["#include <stdint.h>", "#include <stdio.h>"] ++ [ "uint64_t f" ++ show i ++ "(uint8_t, uint16_t, uint32_t, uint64_t);" | i <- [0 .. length es - 1] ] ++ caller))
          r2 <- clang ["-O1", callerC, ll, "-o", exe, "-lm"]
          mapM_ removeFile [ll, callerC]
          pure r2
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
          -- three #include lines and the declarations come before f0
          let i = case lineOf of { [(l, "")] -> l - 4 - length decls; _ -> -1 } :: Int
          in counterexample (e1 ++ "\n  expr: " ++ (if i >= 0 && i < length es then show (ens !! i) ++ "\n  C:    " ++ texts !! i else "?")) False
        ([], (i, vs, v, g) : _) ->
          counterexample ("IR " ++ showHex v "" ++ ", C " ++ maybe (if int16 then "nothing (stopped: undefined behaviour where int has 16 bits, here or in an expression after)" else "nothing") (`showHex` "") g
                          ++ "\n  values " ++ show (zip (map fst vars) vs)
                          ++ "\n  expr: " ++ show (ens !! i) ++ "\n  C:    " ++ texts !! i) False
        _ -> property True
  removeFile src
  built <- doesFileExist exe
  if built then removeFile exe else pure ()
  pure r
  where
    -- nix's cc-wrapper adds hardening flags: -fwrapv among them, which turns
    -- UBSan's checks of signed overflow off, and some clang refuses for
    -- msp430: none here
    clang as = do
      e <- getEnvironment
      readCreateProcessWithExitCode (proc "clang" (["-std=gnu11", "-w", "-ffp-contract=off"] ++ as))
        { env = Just (("NIX_HARDENING_ENABLE", "") : filter ((/= "NIX_HARDENING_ENABLE") . fst) e) } ""
    clang16 as = do
      e <- getEnvironment
      readCreateProcessWithExitCode (proc "clang" (["-std=gnu11", "-w", "-ffp-contract=off"] ++ as))
        { env = Just (("NIX_HARDENING_ENABLE", "") : filter ((/= "NIX_HARDENING_ENABLE") . fst) e) } ""
    checked = ["-fsanitize=undefined"]
    -- the lines, and the references to them, that are about the machine
    ofTarget l = any (`isPrefixOf` l) ["target ", "attributes "]
    plainLine l = case l of
      ' ' : '#' : c : cs | isDigit c -> plainLine (dropWhile isDigit cs)
      c : cs -> c : plainLine cs
      [] -> []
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

-- | The formal printer (formal/Anamorph/C/PrintE.agda, extracted), on
-- typed expressions, its C text compiled and run: what it prints is the
-- value modulo 2^width, with no undefined behaviour. (What it does not
-- print yet is left out.)
newtype EBatch = EBatch ([(T.SomeExpr, Int)], [[Integer]])

instance Show EBatch where
  show (EBatch (es, _)) = show (length es) ++ " expressions"

instance Arbitrary EBatch where
  arbitrary = do
    es <- vectorOf 150 $ do
      T.SomeW w <- elements [T.SomeW T.SW8, T.SomeW T.SW16, T.SomeW T.SW32, T.SomeW T.SW64, T.SomeW T.SW1]
      d <- choose (1, 4)
      e <- genTWith varRegs False w d
      pure (T.SomeExpr e, T.bitsW w)
    EBatch . (,) es <$> vectorOf 6 genVals

-- (each expression printed where only its low d bits are wanted, d at
-- most its width: what is printed has those bits right)
propPrintE :: EBatch -> Property
propPrintE (EBatch (es, vss)) = forAll (M.fromList <$> mapM (\(v, _) -> (,) v <$> elements [Unsigned, Signed]) vars) $ \sg ->
  forAll (sublistOf (map fst vars)) $ \ptrs ->
  forAll (vectorOf (length es) (elements [1, 8, 16, 32, 64])) $ \ds ->
  let cfg = MkPCfg 32 (\v -> M.lookup v sg == Just Signed) (\_ _ -> Nothing) (`elem` ptrs) (\_ _ _ -> Nothing) (\_ _ _ -> False) (\_ _ _ -> Nothing) (\_ _ _ -> False) (\_ _ -> False) (const Nothing) id (const Nothing)
      printed = [ (Lo.exact e, d, ceText 32 (pe p)) | ((T.SomeExpr e, n), d0) <- zip es ds, let d = min n d0
                                                   , Just p <- [prD cfg (toInteger d) (toU e)] ]
      text n t = if n == 64 then "(uint64_t)(" ++ t ++ ")" else "((uint64_t)(" ++ t ++ ") & " ++ show (2 ^ n - 1 :: Integer) ++ "ULL)"
  in counterexample (show (length printed) ++ " printed") $
       runTextsP False ptrs sg [] [ (if n == 64 then e else Bin And e (Const (2 ^ n - 1)), 64) | (e, n, _) <- printed ] [ text n t | (_, n, t) <- printed ] vss

-- ---------------------------------------------------------------------------
-- Accesses to arrays and records at fixed addresses

-- | Addresses in the shapes code computes them: a fixed address, offsets
-- and scaled indices, added in any order and nesting. Few addresses and
-- strides, so that accesses meet in the same records.
newtype Accesses = Accesses ([(Expr, Int)], [[Integer]])

instance Show Accesses where
  show (Accesses (as, _)) = "accesses " ++ show (take 2 as) ++ " ..."

instance Arbitrary Accesses where
  arbitrary = do
    as <- vectorOf 150 $ do
      k <- (+) <$> elements [0x8000, 0x9000, 0x20000000] <*> choose (0, 40)
      ts <- vectorOf 1 term >>= \t1 -> frequency [(3, pure t1), (1, (: t1) <$> term)]
      off <- elements [0, 1, 4, 8, -1, -4]
      a <- summed (Const k : [ Const off | off /= 0 ] ++ ts)
      n <- elements [8, 16, 32]
      pure (a, n)
    -- fields of the structs the notes give, at fixed addresses
    fixed <- vectorOf 10 ((\i (o, n) -> (Const (0x8000 + 12 * i + o), n)) <$> choose (0, 3) <*> elements [(0, 32), (4, 16), (6, 8), (7, 8), (8, 32)])
    -- whole elements of the notes' array, so that it is accessed in every case
    elems <- vectorOf 3 ((\j v -> (Bin Add (Bin Shl (Bin And (RegE v) (Const 0xF)) (Const 1)) (Const (0x9000 + 2 * j)), 16)) <$> choose (0, 4) <*> elements ["v8", "v16", "v32"])
    vss <- vectorOf 6 (mapM (\(_, b) -> choose (1, 2 ^ min 20 b - 1)) vars)
    pure (Accesses (as ++ fixed ++ elems, vss))
    where
      term = do
        v <- RegE <$> elements ["v8", "v16", "v32"]
        x <- frequency [(3, pure v), (1, pure (Bin And v (Const 0xF))), (1, pure (Bin Add v (Const 1)))]
        elements [x, Bin Shl x (Const 1), Bin Shl x (Const 2), Bin Mul x (Const 12), Bin Mul (Const 12) x, Bin Mul x (Const 6)]
      -- a random tree over the terms, in a random order
      summed [x] = pure x
      summed xs = do
        i <- choose (0, length xs - 1)
        let (before, after) = splitAt i xs
            rotated = after ++ before
        j <- choose (1, length xs - 1)
        Bin Add <$> summed (take j rotated) <*> summed (drop j rotated)

propAccess :: Accesses -> Property
propAccess (Accesses (as, vss)) = forAll kindsOf $ \sg -> forAll arbitrary $ \noted ->
 flip (either (`counterexample` False)) (checkNotes 8 (if noted then notes else noNotes)) $ \valid ->
  let (decls, lvals) = printAccesses valid ramRm bitsOf sg 8 (if noted then as' else random)
      as'' = if noted then as' else random
  in -- (the declarations twice: every function printed to a file has its own)
     conjoin [ runTexts False sg (decls ++ decls) [ (a, 64) | (a, _) <- as'' ] [ "(uint64_t)(uintptr_t)&" ++ l | l <- lvals ] vss
             , counterexample "no record is accessed" (any ("rec_" `isPrefixOf`) lvals)
             , counterexample "no field of a known struct is accessed" (not noted || or [ ("." ++ f) `isSuffixOf` l | f <- ["total", "gain", "lo", "hi", "last"], l <- lvals ])
             , counterexample "an array of the notes is accessed as another" (not noted || or [ "arr_9000" `isPrefixOf` l | l <- lvals ] && null [ () | ((Bin Add t (Const k), 16), l) <- zip as'' lvals, isWhole t, k `elem` [0x9000, 0x9002 .. 0x9026], not ("arr_9000" `isPrefixOf` l) ])
             , counterexample "no array is accessed" (any ("arr_" `isPrefixOf`) lvals) ]
  where
    as' = [ (simplifyE a, n) | (a, n) <- as ]
    -- (a fixed address is otherwise a variable, which has no declaration here)
    random = [ (a, n) | (a, n) <- as', not (isConst a) ]
    -- an index of whole elements of two bytes
    isWhole t = case t of { Bin Shl _ (Const c) -> c `elem` [1, 2]; Bin Mul _ (Const c) -> even c; _ -> False }
    isConst a = case a of { Const _ -> True; _ -> False }
    notes = noNotes
      { nGlobals = M.fromList [ (0x8000, noGlobal { gnType = Just (Structs "channel" 4) }), (0x9000, noGlobal { gnType = Just (Array I16 20) }) ]
      , nStructs = M.singleton "channel" (Struct 12 [Field 0 U32 "total", Field 4 I16 "gain", Field 6 U8 "lo", Field 7 I8 "hi", Field 8 U32 "last"]) }
    ramRm = rm { rmMemSym = \k _ -> if k >= 0x1000 then Just (MemVar ("g_" ++ showHex k "")) else Nothing }
