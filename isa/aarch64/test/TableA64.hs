-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64's table of encodings, by itself:
--
--  * what the proofs ask of a table (formal/Anamorph/Isa/Table/Sound.agda):
--    each fixed number fits its field, and no two rows match one word; and
--    each row is 32 bits;
--  * a row's fields come back from the word they make;
--  * the decoder that looks rows up gives what all the rows in turn give;
--  * nothing of a word is thrown away: an encoder gives the word back from the
--    instruction. But a logical constant has more than one encoding, which
--    mean the same: those decode to one instruction.
module TableA64
  ( tableA64Tests
  ) where

import           Anamorph.Isa.Table (Field(Fix, Free), Pattern, Row(MkRow), clash, decodeBy, fill)
import           Disasm.ISA.AArch64.Insn
  ( Access(Load, LoadS, Store)
  , At(Index, Post, Pre, Scaled, Unpriv, Unscaled)
  , BarrierK(Clrex, Dmb, Dsb, Isb)
  , Dp1K(RevAll)
  , Dp2K(Asrv, Lslv, Lsrv, Rorv, Sdiv, Udiv)
  , ExcK(Brk, Dcps1, Dcps2, Dcps3, Hlt, Hvc, Smc, Svc)
  , Insn
        ( AddSubCarry, AddSubExt, AddSubImm, AddSubShift, Adr, Adrp, Barrier, BCond, BImm,
          Bitfield, BlImm, Blr, Br, CmpBranch, CondCmp, CondSel, Crc32, Dp1, Dp2, Drps, Eret, Exc,
          Extract, Hint, Ldst, LoadAcq, LoadEx, LoadExPair, LoadLit, LogImm, LogShift, MoveWide,
          Mrs, Msr, MsrImm, MulAdd, MulAddLong, MulHigh, Pair, Prfm, PrfmLit, RetTo, StoreEx,
          StoreExPair, StoreRel, Sys, TestBranch, Udf )
  , PairAt(PairNt, PairOff, PairPost, PairPre)
  , PairK(LdpSw, LdpW, LdpX, StpW, StpX)
  , Rn(SP, ZR)
  , Second(ByImm, ByReg)
  , Sf(S32, S64)
  )
import           Disasm.ISA.AArch64.Table
  ( Form
        ( FAddSubExt, FAddSubImm, FAddSubShift, FBarrier, FBCond, FBitfield, FBranchImm,
          FBranchReg, FCarry, FCmpBranch, FCondCmp, FCondSel, FDp1, FDp2, FDp3, FExc, FExclusive,
          FExtract, FHint, FImm12, FImm9, FLoadLit, FLogShift, FMoveWide, FPair, FPcRel, FPstate,
          FRegOff, FSys, FSysReg, FTestBranch, FUdf )
  , decode
  , decodeSlow
  , rows
  )
import           Numeric (showHex)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , (===)
  , choose
  , classify
  , counterexample
  , elements
  , forAll
  , frequency
  , once
  , property
  , testProperty
  )

tableA64Tests :: TestTree
tableA64Tests = testGroup "AArch64's table"
  [ testProperty "numbers fit, rows are words, no two match one word" (once (counterexample (show bad) (null bad)))
  , many $ testProperty "the fields a row is filled with come back" propFields
  , many $ testProperty "looked up as from all rows" (forAll genWord (\w -> decode w === decodeSlow w))
  , many $ testProperty "the word comes back from the instruction" propBack
  ]
  where
    many = adjustOption (max (QuickCheckTests 20000))
    ps = [ (f, p) | MkRow p _ f <- rows ]
    bad = [ show f ++ ": a number too big" | (f, p) <- ps, Fix n v <- p, v >= 2 ^ n ]
          ++ [ show f ++ ": no word" | (f, p) <- ps, sum (map width p) /= 32 ]
          ++ [ show f ++ " and " ++ show g | (k, (f, p)) <- zip [0 :: Int ..] ps, (g, q) <- drop (k + 1) ps, not (clash p q) ]

width :: Field -> Integer
width f = case f of
  Fix n _ -> n
  Free n  -> n

-- | A row's word: any fields, and often ones or equal registers.
genRow :: Gen (Form, [Integer], Integer)
genRow = do
  MkRow p _ f <- elements rows
  vs <- mapM (\n -> frequency [(6, choose (0, 2 ^ n - 1)), (1, pure (2 ^ n - 1)), (1, pure 0), (1, pure (1 `mod` 2 ^ n))]) [ n | Free n <- p ]
  pure (f, vs, fill p vs)

genWord :: Gen Integer
genWord = frequency [(4, (\(_, _, w) -> w) <$> genRow), (1, choose (0, 2 ^ (32 :: Int) - 1))]

propFields :: Property
propFields = forAll genRow (\(f, vs, w) -> decodeBy rows w === Just (f, vs))

propBack :: Property
propBack = forAll genRow $ \(_, _, w) -> counterexample (showHex w "") $ case decode w of
  Left why -> classify True (show why) (property True)
  Right i  -> classify True "an instruction" $ counterexample (show i) $ case encode i of
    Just w' -> w' === w
    -- a logical constant: its other encodings are the same instruction's
    Nothing -> classify True "a logical constant" (property True)

-- | The word of an instruction. Nothing: it has more than one.
encode :: Insn -> Maybe Integer
encode i = case i of
  Udf n -> word FUdf [n]
  Adr d off -> word FPcRel [r d, at 19 (off `div` 4), off `mod` 4, 0]
  Adrp d off -> word FPcRel [r d, at 19 (off `div` 0x4000), off `div` 0x1000 `mod` 4, 1]
  AddSubImm sf op f d n v sh -> word FAddSubImm [r d, r n, v, b sh, b f, num op, size sf]
  LogImm {} -> Nothing
  MoveWide sf k d v sh -> word FMoveWide [r d, v, sh `div` 16, if num k == 0 then 0 else num k + 1, size sf]
  Bitfield sf k d n immr imms -> word FBitfield [r d, r n, imms, immr, size sf, num k, size sf]
  Extract sf d n m lsb -> word FExtract [r d, r n, lsb, r m, size sf, size sf]
  LogShift sf k inv d n m sk s -> word FLogShift [r d, r n, s, r m, b inv, num sk, num k, size sf]
  AddSubShift sf op f d n m sk s -> word FAddSubShift [r d, r n, s, r m, num sk, b f, num op, size sf]
  AddSubExt sf op f d n m k s -> word FAddSubExt [r d, r n, s, num k, r m, b f, num op, size sf]
  AddSubCarry sf op f d n m -> word FCarry [r d, r n, r m, b f, num op, size sf]
  CondCmp sf op n (ByReg m) nzcv c -> word FCondCmp [nzcv, r n, 0, num c, r m, num op, size sf]
  CondCmp sf op n (ByImm v) nzcv c -> word FCondCmp [nzcv, r n, 1, num c, v, num op, size sf]
  CondSel sf k d n m c -> word FCondSel [r d, r n, num k `mod` 2, num c, r m, num k `div` 2, size sf]
  Dp2 sf k d n m -> word FDp2 [r d, r n, case k of { Udiv -> 2; Sdiv -> 3; Lslv -> 8; Lsrv -> 9; Asrv -> 10; Rorv -> 11 }, r m, size sf]
  Crc32 c s d n m -> word FDp2 [r d, r n, 16 + 4 * b c + num s, r m, b (num s == 3)]
  Dp1 S32 RevAll d n -> word FDp1 [r d, r n, 2, 0]
  Dp1 sf k d n -> word FDp1 [r d, r n, num k, size sf]
  MulAdd sf op d n m a -> word FDp3 [r d, r n, r a, num op, r m, 0, size sf]
  MulAddLong s op d n m a -> word FDp3 [r d, r n, r a, num op, r m, if s then 1 else 5, 1]
  MulHigh s d n m -> word FDp3 [r d, r n, 31, 0, r m, if s then 2 else 6, 1]
  BCond c off -> word FBCond [num c, at 19 (off `div` 4)]
  BImm off -> word FBranchImm [at 26 (off `div` 4), 0]
  BlImm off -> word FBranchImm [at 26 (off `div` 4), 1]
  CmpBranch sf nz t off -> word FCmpBranch [r t, at 19 (off `div` 4), b nz, size sf]
  TestBranch nz t n off -> word FTestBranch [r t, at 14 (off `div` 4), n `mod` 32, b nz, n `div` 32]
  Br n -> word FBranchReg [r n, 0]
  Blr n -> word FBranchReg [r n, 1]
  RetTo n -> word FBranchReg [r n, 2]
  Eret -> word FBranchReg [31, 4]
  Drps -> word FBranchReg [31, 5]
  Exc k n -> let (ll, opc) = case k of
                   Svc   -> (1, 0)
                   Hvc   -> (2, 0)
                   Smc   -> (3, 0)
                   Brk   -> (0, 1)
                   Hlt   -> (0, 2)
                   Dcps1 -> (1, 5)
                   Dcps2 -> (2, 5)
                   Dcps3 -> (3, 5)
             in word FExc [ll, n, opc]
  Hint n -> word FHint [n]
  Barrier k c -> word FBarrier [case k of { Clrex -> 2; Dsb -> 4; Dmb -> 5; Isb -> 6 }, c]
  MsrImm op1 op2 c -> word FPstate [op2, c, op1]
  Sys l op1 n m op2 t -> word FSys [r t, op2, m, n, op1, b l]
  Mrs t s -> word FSysReg [r t, s - 0x8000, 1]
  Msr s t -> word FSysReg [r t, s - 0x8000, 0]
  Ldst k t n a -> case k of
    Load s       -> single (num s) 1 (r t) n a
    Store s      -> single (num s) 0 (r t) n a
    LoadS s S64  -> single (num s) 2 (r t) n a
    LoadS s S32  -> single (num s) 3 (r t) n a
  Prfm op n a -> single 3 2 op n a
  LoadLit k t off -> word FLoadLit [r t, at 19 (off `div` 4), num k]
  PrfmLit op off -> word FLoadLit [op, at 19 (off `div` 4), 3]
  Pair k t t2 n off a ->
    let (opc, l, s) = case k of
          LdpW  -> (0, 1, 4)
          LdpX  -> (2, 1, 8)
          LdpSw -> (1, 1, 4)
          StpW  -> (0, 0, 4)
          StpX  -> (2, 0, 8)
    in word FPair [r t, r n, r t2, at 7 (off `div` s), l, case a of { PairNt -> 0; PairPost -> 1; PairOff -> 2; PairPre -> 3 }, opc]
  LoadAcq s t n -> ex [r t, r n, 31, 1, 31, 0, 1, 1, num s]
  StoreRel s t n -> ex [r t, r n, 31, 1, 31, 0, 0, 1, num s]
  LoadEx q s t n -> ex [r t, r n, 31, b q, 31, 0, 1, 0, num s]
  StoreEx q s st t n -> ex [r t, r n, 31, b q, r st, 0, 0, 0, num s]
  LoadExPair q sf t t2 n -> ex [r t, r n, r t2, b q, 31, 1, 1, 0, 2 + size sf]
  StoreExPair q sf st t t2 n -> ex [r t, r n, r t2, b q, r st, 1, 0, 0, 2 + size sf]
  where
    ex = word FExclusive
    b x = if x then 1 else 0
    size sf = num sf
    at n v = v `mod` 2 ^ (n :: Integer)
    r x = case x of
      SP -> 31
      ZR -> 31
      _  -> read (drop 1 (show x)) :: Integer
    single s opc t n a = case a of
      Scaled v   -> word FImm12 [t, r n, v `div` 2 ^ s, opc, s]
      Unscaled v -> word FImm9 [t, r n, 0, at 9 v, opc, s]
      Post v     -> word FImm9 [t, r n, 1, at 9 v, opc, s]
      Unpriv v   -> word FImm9 [t, r n, 2, at 9 v, opc, s]
      Pre v      -> word FImm9 [t, r n, 3, at 9 v, opc, s]
      Index m k sc -> word FRegOff [t, r n, b sc, num k, r m, opc, s]

word :: Form -> [Integer] -> Maybe Integer
word f vs = case [ p | MkRow p _ g <- rows, g == f ] :: [Pattern] of
  p : _ -> Just (fill p vs)
  []    -> Nothing

-- | A constructor's place among its type's.
num :: Enum a => a -> Integer
num x = toInteger (fromEnum x)
