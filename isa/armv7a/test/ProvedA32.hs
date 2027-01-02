-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The proved A32 decoder ("Anamorph.Isa.Arm.A32", extracted from
-- formal/) against the shipped one ("Disasm.ISA.ARMv7A.Decode", itself
-- checked against llvm-objdump by isa/armv7a/tools/a32_check.py).
--
-- What is proved is what the lifter makes of an instruction, and that the
-- table gives each word one row. That the table is the manual's is not: a
-- pattern or a field's meaning written wrong is found here. On random
-- words, most in the space of one class: both decoders say the same
-- instruction, or the proved one says nothing and the word is one it is to
-- leave out ('leftOut'), or not of its classes yet ('known').
module ProvedA32
  ( provedA32Tests
  ) where

import           Anamorph.Isa.Arm.A32 (decode)
import           Anamorph.Isa.Arm.Insn
  ( Addr(At)
  , Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CPl, CVc, CVs)
  , Dp(OAdc, OAdd, OAnd, OBic, OEor, OMov, OMvn, OOrr, ORsb, ORsc, OSbc, OSub)
  , Insn
        ( Back, Bits, DataP, Insert, Jump, Ldm, Ldr, Leave, Link, Long, Maal, MulA, MulS, Stm, Str,
          Test, Top, Zeros )
  , Mode(Off, Post, Pre)
  , Op2(ByImm, ByReg, Imm, Plain, Rrx)
  , Rn(LR, PC, R0, R1, R10, R11, R12, R2, R3, R4, R5, R6, R7, R8, R9, SP)
  , ShiftK(Asr, Lsl, Lsr, Ror)
  , Size(SByte, SHalf, SWord)
  )
import           Data.Bits ((.&.), (.|.), rotateR, shiftR, testBit)
import           Data.Word (Word32)
import qualified Disasm.ISA.ARMv7A.Decode as O
import qualified Disasm.ISA.ARMv7A.Mn as M
import           Test.Tasty (TestTree, adjustOption)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , arbitrary
  , counterexample
  , elements
  , forAll
  , label
  , property
  , testProperty
  )

provedA32Tests :: TestTree
provedA32Tests = adjustOption (max (QuickCheckTests 20000)) $
  testProperty "the proved A32 decoder decodes as the shipped one" (forAll genWord propDecode)

propDecode :: Word32 -> Property
propDecode w = case (decode (toInteger w), O.decode 0 w) of
  (Just (c, i), Right d)
    | leftOut w d -> bad "to be left out, and decoded"
    | said (condNum c) i d -> label "the same" (property True)
  (Just _, _) -> bad "another instruction"
  (Nothing, Right d)
    | dMnIn known d -> if leftOut w d then label "left out" (property True) else bad "not decoded"
  _ -> label "not of its classes" (property True)
  where bad why = counterexample (why ++ ": " ++ show (O.decode 0 w)) False

-- | Any word, or one with the bits of a class put in.
genWord :: Gen Word32
genWord = do
  w <- arbitrary
  (off, on) <- elements
    [ (0, 0)
    , (0x0F0000F0, 0x00000090)  -- multiplies
    , (0x0FB00000, 0x03000000)  -- movw, movt
    , (0x0FFF0FF0, 0x016F0F10)  -- clz
    , (0x0E000F90, 0x00000090)  -- halves and signed, by a register
    , (0x0E000090, 0x00400090)  -- and by a number
    , (0x0E000000, 0x04000000)  -- words and bytes, by a number
    , (0x0E000010, 0x06000000)  -- and by a register
    , (0x0FA00070, 0x07A00050)  -- ubfx, sbfx
    , (0x0FE00070, 0x07C00010)  -- bfi, bfc
    , (0x0F8003F0, 0x06800070)  -- uxtb and the like
    , (0x0E400000, 0x08000000)  -- ldm, stm
    , (0x0E000000, 0x0A000000)  -- b, bl
    , (0x0FFFFFFF, 0x012FFF1E)  -- bx lr
    , (0x0FFFFFFF, 0x049DF004)  -- pop of the pc
    ]
  pure ((w .&. complement' off) .|. on)
  where complement' x = 0xFFFFFFFF - x

dMnIn :: [M.Mn] -> O.D -> Bool
dMnIn ms d = O.dMn d `elem` ms

mems, several, multiplies, fields, known :: [M.Mn]
several = [M.Ldm, M.Ldmda, M.Ldmdb, M.Ldmib, M.Pop, M.Stm, M.Stmda, M.Stmdb, M.Stmib, M.Push]
mems = [M.Ldr, M.Ldrb, M.Ldrh, M.Ldrsb, M.Ldrsh, M.Str, M.Strb, M.Strh]
multiplies = [M.Mul, M.Mla, M.Mls, M.Umull, M.Umlal, M.Smull, M.Smlal, M.Umaal]
fields = [M.Ubfx, M.Sbfx, M.Bfi, M.Bfc, M.Uxtb, M.Uxth, M.Uxtab, M.Uxtah, M.Sxtb, M.Sxth, M.Sxtab, M.Sxtah]
known = mems ++ several ++ multiplies ++ fields ++
  [ M.And, M.Eor, M.Sub, M.Rsb, M.Add, M.Adc, M.Sbc, M.Rsc, M.Tst, M.Teq, M.Cmp, M.Cmn, M.Orr, M.Mov
  , M.Bic, M.Mvn, M.Lsl, M.Lsr, M.Asr, M.Ror, M.Rrx, M.Movw, M.Movt, M.Clz, M.B, M.Bl, M.Bx ]

-- | What the shipped decoder takes and the proved one is not to: the pc as
-- a result (a jump; but a pop of it) or where the manual calls it UNPREDICTABLE, one
-- register for both halves of a result, a base written back that is the
-- register moved (of several: loaded, or stored and not the lowest), the pc
-- stored among several, the registers of another mode; a bx that is no return.
leftOut :: Word32 -> O.D -> Bool
leftOut w d
  | dMnIn mems d = case O.dOps d of
      [O.R t, O.MemI n _ _ m _]  -> (t == 15 && w .&. 0x0FFFFFFF /= 0x049DF004) || writes n t m
      [O.R t, O.MemR n _ i _ _ m] -> t == 15 || i == 15 || writes n t m
      _ -> False
  | dMnIn [M.B, M.Bl] d = False
  | O.dMn d == M.Bx = O.dOps d /= [O.R 14]
  | dMnIn several d = at 16 == 15 || (testBit w 15 && not (testBit w 20)) || testBit w 22
      || (testBit w 21 && testBit w (base w) && (testBit w 20 || w .&. (2 ^ base w - 1) /= 0))
  | dMnIn [M.Bfi, M.Bfc] d = at 12 == 15
  | dMnIn fields d = at 12 == 15 || at 0 == 15
  | dMnIn multiplies d = 15 `elem` map at ([0, 8, 16] ++ [ 12 | O.dMn d /= M.Mul ])
      || (dMnIn [M.Umull, M.Umlal, M.Smull, M.Smlal, M.Umaal] d && at 12 == at 16)
  | otherwise = at 12 == 15 || (not (testBit w 25) && testBit w 4 && 15 `elem` map at byReg)
  where
    at k = (w `shiftR` k) .&. 15
    base x = fromIntegral ((x `shiftR` 16) .&. 15) :: Int
    writes n t m = m /= O.Off && (n == 15 || n == t)
    byReg = if O.dMn d == M.Clz then [0] else [0, 8, 16]

-- | Is this what the shipped decoder says?
said :: Int -> Insn -> O.D -> Bool
said c i d = O.dCond d == c && case i of
  Test o n b -> is (case o of { OAnd -> M.Tst; OEor -> M.Teq; OSub -> M.Cmp; _ -> M.Cmn }) False (reg n : op2 b)
  DataP OMov s r _ b -> case b of
    Rrx m       -> is M.Rrx s [reg r, reg m]
    ByImm m k n -> is (shiftMn k) s [reg r, reg m, N n]
    ByReg m k n -> is (shiftMn k) s [reg r, reg m, reg n]
    Plain _     -> is M.Mov s (reg r : op2 b)
    Imm v _     -> is M.Mov s (reg r : op2 b) || is M.Movw s [reg r, N v]
  DataP OMvn s r _ b -> is M.Mvn s (reg r : op2 b)
  DataP o s r n b -> is (dpMn o) s (reg r : reg n : op2 b)
  MulA s r n m Nothing  -> is M.Mul s [reg r, reg n, reg m]
  MulA s r n m (Just a) -> is M.Mla s [reg r, reg n, reg m, reg a]
  MulS r n m a -> is M.Mls False [reg r, reg n, reg m, reg a]
  Long sg ac s l h n m -> is (if sg then (if ac then M.Smlal else M.Smull) else (if ac then M.Umlal else M.Umull)) s [reg l, reg h, reg n, reg m]
  Maal l h n m -> is M.Umaal False [reg l, reg h, reg n, reg m]
  Top r v -> is M.Movt False [reg r, N v]
  Zeros r m -> is M.Clz False [reg r, reg m]
  -- a field from bit 0 of 8 or 16 bits is an instruction of its own too
  Bits sg o n r a b
    | Nothing <- a, Plain m <- b, is (if sg then M.Sbfx else M.Ubfx) False [reg r, reg m, N o, N n] -> True
    | otherwise -> o == 0 && is (extend sg n (maybe False (const True) a)) False (reg r : maybe [] (\x -> [reg x]) a ++ op2 b)
  Insert o n r Nothing  -> is M.Bfc False [reg r, N o, N n]
  Insert o n r (Just a) -> is M.Bfi False [reg r, reg a, N o, N n]
  Ldr z sg t a -> is (case z of { SWord -> M.Ldr; SByte -> if sg then M.Ldrsb else M.Ldrb; SHalf -> if sg then M.Ldrsh else M.Ldrh }) False (reg t : addr a)
  Str z t a -> is (case z of { SWord -> M.Str; SByte -> M.Strb; SHalf -> M.Strh }) False (reg t : addr a)
  Jump o -> O.dMn d == M.B && goesTo o
  Link o -> O.dMn d == M.Bl && goesTo o
  Back -> O.dMn d == M.Bx && O.dOps d == [O.R 14]
  Leave n o z rs -> moved d == Just (True, num n, o, z, map num rs ++ [15]) || (null rs && popPc n o z)
  Ldm n o z rs -> moved d == Just (True, num n, o, z, map num rs)
  Stm n o z rs -> moved d == Just (False, num n, o, z, map num rs)
  where
    goesTo o = case O.dOps d of
      [O.Target t] -> toInteger t == (8 + o) `mod` 2 ^ (32 :: Int)
      _ -> False
    popPc n o z = num n == 13 && o == 0 && z == Just 4 && O.dMn d == M.Ldr && case O.dOps d of
      [O.R 15, O.MemI 13 False 4 O.Post _] -> True
      _ -> False
    is mn s ops = O.dMn d == mn && O.dS d == s && map plain (O.dOps d) == ops
    extend sg n added = case (n == 8, sg, added) of
      (True, True, False)   -> M.Sxtb
      (True, True, True)    -> M.Sxtab
      (True, False, False)  -> M.Uxtb
      (True, False, True)   -> M.Uxtab
      (False, True, False)  -> M.Sxth
      (False, True, True)   -> M.Sxtah
      (False, False, False) -> M.Uxth
      (False, False, True)  -> M.Uxtah

-- | Several registers moved: loaded, the base, where the first word is from
-- it, what it changes by, and the registers.
moved :: O.D -> Maybe (Bool, Int, Integer, Maybe Integer, [Int])
moved d = case (O.dMn d, O.dOps d) of
  (M.Pop, [O.List rs False])  -> Just (True, 13, 0, Just (k rs), rs)
  (M.Push, [O.List rs False]) -> Just (False, 13, negate (k rs), Just (negate (k rs)), rs)
  (mn, [O.R n, O.List rs False])     -> go mn n False rs
  (mn, [O.RBang n, O.List rs False]) -> go mn n True rs
  _ -> Nothing
  where
    k rs = 4 * toInteger (length rs)
    go mn n wb rs = (\(l, start, by) -> (l, n, start, if wb then Just by else Nothing, rs)) <$> lookup mn
      [ (m, (l, start, by)) | (l, ms) <- [(True, [M.Ldm, M.Ldmib, M.Ldmda, M.Ldmdb]), (False, [M.Stm, M.Stmib, M.Stmda, M.Stmdb])]
      , (m, (start, by)) <- zip ms [(0, k rs), (4, k rs), (4 - k rs, negate (k rs)), (negate (k rs), negate (k rs))] ]

-- | An operand, without how it is printed.
data Arg
  = Reg Int
  | N Integer
  | Turned Integer (Maybe Bool)             -- ^ a constant, and the carry it makes
  | Sh Int O.Shift Integer
  | ShR Int O.Shift Int
  | Mem Int Bool (Either Integer (Int, O.Shift, Integer)) O.Mode
  | Other String
  deriving (Eq)

reg :: Rn -> Arg
reg = Reg . num

op2 :: Op2 -> [Arg]
op2 b = [ case b of
  Imm v c     -> Turned v c
  Plain m     -> reg m
  ByImm m k n -> Sh (num m) (shiftO k) n
  Rrx m       -> Sh (num m) O.SRrx 0
  ByReg m k r -> ShR (num m) (shiftO k) (num r) ]

addr :: Addr -> [Arg]
addr (At n up b m) = [ Mem (num n) (not up) by mode ]
  where
    by = case b of
      Imm v _     -> Left v
      Plain i     -> Right (num i, O.SLsl, 0)
      ByImm i k h -> Right (num i, shiftO k, h)
      Rrx i       -> Right (num i, O.SRrx, 0)
      ByReg i k _ -> Right (num i, shiftO k, -1)  -- (no address has one)
    mode = case m of { Off -> O.Off; Pre -> O.Pre; Post -> O.Post }

plain :: O.Op -> Arg
plain o = case o of
  O.R n -> Reg n
  O.ImmD n -> N n
  O.ImmH n -> N n
  O.ModImm _ b r ->
    let v = rotateR (fromIntegral b :: Word32) r
    in Turned (toInteger v) (if r == 0 then Nothing else Just (testBit v 31))
  O.ShImm m k n -> Sh m k (toInteger n)
  O.ShReg m k r -> ShR m k r
  O.MemI n neg v m _ -> Mem n neg (Left v) m
  O.MemR n neg i k h m -> Mem n neg (Right (i, k, toInteger h)) m
  _ -> Other (show o)

num :: Rn -> Int
num r = case r of
  R0 -> 0; R1 -> 1; R2 -> 2; R3 -> 3; R4 -> 4; R5 -> 5; R6 -> 6; R7 -> 7; R8 -> 8
  R9 -> 9; R10 -> 10; R11 -> 11; R12 -> 12; SP -> 13; LR -> 14; PC -> 15

condNum :: Cond -> Int
condNum c = case c of
  CEq -> 0; CNe -> 1; CCs -> 2; CCc -> 3; CMi -> 4; CPl -> 5; CVs -> 6; CVc -> 7
  CHi -> 8; CLs -> 9; CGe -> 10; CLt -> 11; CGt -> 12; CLe -> 13; CAl -> 14

shiftO :: ShiftK -> O.Shift
shiftO k = case k of { Lsl -> O.SLsl; Lsr -> O.SLsr; Asr -> O.SAsr; Ror -> O.SRor }

shiftMn :: ShiftK -> M.Mn
shiftMn k = case k of { Lsl -> M.Lsl; Lsr -> M.Lsr; Asr -> M.Asr; Ror -> M.Ror }

dpMn :: Dp -> M.Mn
dpMn o = case o of
  OAnd -> M.And; OEor -> M.Eor; OSub -> M.Sub; ORsb -> M.Rsb; OAdd -> M.Add; OAdc -> M.Adc
  OSbc -> M.Sbc; ORsc -> M.Rsc; OOrr -> M.Orr; OBic -> M.Bic; OMov -> M.Mov; OMvn -> M.Mvn
