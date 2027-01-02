-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64's encodings (Arm Architecture Reference Manual, DDI 0487, C4):
-- the integer, load and store, and control instructions of Armv8.0-A, and
-- the CRC32 ones, which are optional there. Floats and Advanced SIMD, and
-- what came later, have no row: 'NotYet'.
--
-- A row is one of the manual's encoding classes, in the form the proofs
-- have ("Anamorph.Isa.Table"): its fields from the lowest bits up. No two
-- rows match one word, so that their order says nothing (computed by
-- isa/aarch64/test/TableA64.hs). From a class's fields, 'build' makes the
-- instruction, or says that the word is none.
module Disasm.ISA.AArch64.Table
  ( Why(..)
  , Form(..)
  , rows
  , decode
  , decodeSlow
  ) where

import           Anamorph.Isa.Table
  ( Field(Fix, Free)
  , Pattern
  , Row(MkRow)
  , bitsOfP
  , decodeBy
  , maskOf
  )
import           Data.Array (Array, (!), listArray)
import           Data.Bits ((.&.))
import           Disasm.ISA.AArch64.Insn
  ( Access(Load, LoadS, Store)
  , AddSub(OAdd, OSub)
  , At(Index, Post, Pre, Scaled, Unpriv, Unscaled)
  , BarrierK(Clrex, Dmb, Dsb, Isb)
  , Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CNv, CPl, CVc, CVs)
  , Dp1K(Cls, Clz, Rbit, Rev16, Rev32, RevAll)
  , Dp2K(Asrv, Lslv, Lsrv, Rorv, Sdiv, Udiv)
  , ExcK(Brk, Dcps1, Dcps2, Dcps3, Hlt, Hvc, Smc, Svc)
  , ExtK(Sxtb, Sxth, Sxtw, Sxtx, Uxtb, Uxth, Uxtw, Uxtx)
  , FieldK(Bfm, Sbfm, Ubfm)
  , Insn
        ( AddSubCarry, AddSubExt, AddSubImm, AddSubShift, Adr, Adrp, Barrier, BCond, BImm,
          Bitfield, BlImm, Blr, Br, CmpBranch, CondCmp, CondSel, Crc32, Dp1, Dp2, Drps, Eret, Exc,
          Extract, Hint, Ldst, LoadAcq, LoadEx, LoadExPair, LoadLit, LogImm, LogShift, MoveWide,
          Mrs, Msr, MsrImm, MulAdd, MulAddLong, MulHigh, Pair, Prfm, PrfmLit, RetTo, StoreEx,
          StoreExPair, StoreRel, Sys, TestBranch, Udf )
  , LitK(LitSw, LitW, LitX)
  , LogK(OAnd, OAnds, OEor, OOrr)
  , PairAt(PairNt, PairOff, PairPost, PairPre)
  , PairK(LdpSw, LdpW, LdpX, StpW, StpX)
  , Rn
        ( SP, X0, X1, X10, X11, X12, X13, X14, X15, X16, X17, X18, X19, X2, X20, X21, X22, X23,
          X24, X25, X26, X27, X28, X29, X3, X30, X4, X5, X6, X7, X8, X9, ZR )
  , Second(ByImm, ByReg)
  , SelK(Csel, Csinc, Csinv, Csneg)
  , Sf(S32, S64)
  , ShiftK(Asr, Lsl, Lsr, Ror)
  , Size(SzB, SzH, SzW, SzX)
  , WideK(MovK, MovN, MovZ)
  , bitsOfSf
  )

-- | Why a word is no instruction: the manual leaves it undefined; it leaves
-- to the CPU what it does (constrained unpredictable: a load that writes its
-- base twice, say); or it is not in this table.
data Why = Undefined | Unpredictable | NotYet
  deriving (Eq, Show)

-- | The encoding classes, by the manual's names where they have a short one.
data Form
  = FUdf | FPcRel | FAddSubImm | FLogImm | FMoveWide | FBitfield | FExtract
  | FBCond | FExc | FHint | FBarrier | FPstate | FSys | FSysReg | FBranchReg | FBranchImm | FCmpBranch | FTestBranch
  | FExclusive | FLoadLit | FPair | FImm9 | FRegOff | FImm12
  | FDp2 | FDp1 | FLogShift | FAddSubShift | FAddSubExt | FCarry | FCondCmp | FCondSel | FDp3
  deriving (Eq, Show)

rows :: [Row Form]
rows = map (\(f, p) -> MkRow p (const True) f)
  -- rd or rt first, then rn, as almost all have them in the lowest bits
  [ (FUdf,         [Free 16, Fix 16 0])
  , (FPcRel,       [Free 5, Free 19, Fix 5 0x10, Free 2, Free 1])
  , (FAddSubImm,   [Free 5, Free 5, Free 12, Free 1, Fix 6 0x22, Free 1, Free 1, Free 1])
  , (FLogImm,      [Free 5, Free 5, Free 6, Free 6, Free 1, Fix 6 0x24, Free 2, Free 1])
  , (FMoveWide,    [Free 5, Free 16, Free 2, Fix 6 0x25, Free 2, Free 1])
  , (FBitfield,    [Free 5, Free 5, Free 6, Free 6, Free 1, Fix 6 0x26, Free 2, Free 1])
  , (FExtract,     [Free 5, Free 5, Free 6, Free 5, Fix 1 0, Free 1, Fix 8 0x27, Free 1])
  -- the system
  , (FBCond,       [Free 4, Fix 1 0, Free 19, Fix 8 0x54])
  , (FExc,         [Free 2, Fix 3 0, Free 16, Free 3, Fix 8 0xD4])
  , (FHint,        [Fix 5 31, Free 7, Fix 20 0xD5032])
  , (FBarrier,     [Fix 5 31, Free 3, Free 4, Fix 20 0xD5033])
  , (FPstate,      [Fix 5 31, Free 3, Free 4, Fix 4 4, Free 3, Fix 13 0x1AA0])
  , (FSys,         [Free 5, Free 3, Free 4, Free 4, Free 3, Fix 2 1, Free 1, Fix 10 0x354])
  , (FSysReg,      [Free 5, Free 15, Fix 1 1, Free 1, Fix 10 0x354])
  -- branches
  , (FBranchReg,   [Fix 5 0, Free 5, Fix 6 0, Fix 5 31, Free 4, Fix 7 0x6B])
  , (FBranchImm,   [Free 26, Fix 5 5, Free 1])
  , (FCmpBranch,   [Free 5, Free 19, Free 1, Fix 6 0x1A, Free 1])
  , (FTestBranch,  [Free 5, Free 14, Free 5, Free 1, Fix 6 0x1B, Free 1])
  -- loads and stores
  , (FExclusive,   [Free 5, Free 5, Free 5, Free 1, Free 5, Free 1, Free 1, Free 1, Fix 6 8, Free 2])
  , (FLoadLit,     [Free 5, Free 19, Fix 6 0x18, Free 2])
  , (FPair,        [Free 5, Free 5, Free 5, Free 7, Free 1, Free 2, Fix 5 0x14, Free 2])
  , (FImm9,        [Free 5, Free 5, Free 2, Free 9, Fix 1 0, Free 2, Fix 6 0x38, Free 2])
  , (FRegOff,      [Free 5, Free 5, Fix 2 2, Free 1, Free 3, Free 5, Fix 1 1, Free 2, Fix 6 0x38, Free 2])
  , (FImm12,       [Free 5, Free 5, Free 12, Free 2, Fix 6 0x39, Free 2])
  -- data processing with registers
  , (FDp2,         [Free 5, Free 5, Free 6, Free 5, Fix 10 0x0D6, Free 1])
  , (FDp1,         [Free 5, Free 5, Free 6, Fix 5 0, Fix 10 0x2D6, Free 1])
  , (FLogShift,    [Free 5, Free 5, Free 6, Free 5, Free 1, Free 2, Fix 5 0x0A, Free 2, Free 1])
  , (FAddSubShift, [Free 5, Free 5, Free 6, Free 5, Fix 1 0, Free 2, Fix 5 0x0B, Free 1, Free 1, Free 1])
  , (FAddSubExt,   [Free 5, Free 5, Free 3, Free 3, Free 5, Fix 1 1, Fix 2 0, Fix 5 0x0B, Free 1, Free 1, Free 1])
  , (FCarry,       [Free 5, Free 5, Fix 6 0, Free 5, Fix 8 0xD0, Free 1, Free 1, Free 1])
  , (FCondCmp,     [Free 4, Fix 1 0, Free 5, Fix 1 0, Free 1, Free 4, Free 5, Fix 8 0xD2, Fix 1 1, Free 1, Free 1])
  , (FCondSel,     [Free 5, Free 5, Free 1, Fix 1 0, Free 4, Free 5, Fix 8 0xD4, Fix 1 0, Free 1, Free 1])
  , (FDp3,         [Free 5, Free 5, Free 5, Free 1, Free 5, Free 3, Fix 5 0x1B, Fix 2 0, Free 1])
  ]

-- | A word's instruction. The rows that can match are looked up by eight of
-- its bits: a whole image is read word by word.
decode :: Integer -> Either Why Insn
decode w = built (decodeBy (near ! fromInteger (w `div` 2 ^ nearAt `mod` 256)) w)

-- | The same from all the rows, as the proofs have it: what 'decode' is
-- tested against.
decodeSlow :: Integer -> Either Why Insn
decodeSlow = built . decodeBy rows

built :: Maybe (Form, [Integer]) -> Either Why Insn
built r = case r of
  Nothing      -> Left NotYet
  Just (f, vs) -> build f vs

nearAt :: Integer
nearAt = 21

near :: Array Int [Row Form]
near = listArray (0, 255) [ filter (fits k) rows | k <- [0 .. 255] ]
  where
    fits k (MkRow p _ _) = (k * 2 ^ nearAt) .&. maskOf p == bitsOfP p .&. (255 * 2 ^ nearAt) .&. maskOf (p :: Pattern)

-- ---------------------------------------------------------------------------
-- Fields

pick :: a -> [a] -> Integer -> a
pick d [] _       = d
pick d (x : xs) n = if n == 0 then x else pick d xs (n - 1)

-- | Registers 0 to 30.
plain :: Rn -> Integer -> Rn
plain other = pick other
  [ X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15
  , X16, X17, X18, X19, X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30 ]

-- | A register whose number 31 is the zero register, or the stack pointer.
zr, sp :: Integer -> Rn
zr = plain ZR
sp = plain SP

sfOf :: Integer -> Sf
sfOf = pick S64 [S32]

on :: Integer -> Bool
on n = n == 1

condOf :: Integer -> Cond
condOf = pick CNv [CEq, CNe, CCs, CCc, CMi, CPl, CVs, CVc, CHi, CLs, CGe, CLt, CGt, CLe, CAl]

shiftOf :: Integer -> ShiftK
shiftOf = pick Ror [Lsl, Lsr, Asr]

extOf :: Integer -> ExtK
extOf = pick Sxtx [Uxtb, Uxth, Uxtw, Uxtx, Sxtb, Sxth, Sxtw]

addSubOf :: Integer -> AddSub
addSubOf = pick OSub [OAdd]

logOf :: Integer -> LogK
logOf = pick OAnds [OAnd, OOrr, OEor]

sizeOf :: Integer -> Size
sizeOf = pick SzX [SzB, SzH, SzW]

-- | A field of so many bits as a signed number.
signed :: Integer -> Integer -> Integer
signed n v = if v >= 2 ^ (n - 1) then v - 2 ^ n else v

undef, unpred, notYet :: Either Why a
undef  = Left Undefined
unpred = Left Unpredictable
notYet = Left NotYet

-- | The mask that N, immr and imms stand for (the manual's DecodeBitMasks):
-- ones, rotated within an element, and that repeated.
bitMask :: Sf -> Integer -> Integer -> Integer -> Maybe Integer
bitMask sf n immr imms = case [ k | k <- [6, 5, 4, 3, 2, 1 :: Integer], on ((n * 64 + (63 - imms)) `div` 2 ^ k `mod` 2) ] of
  k : _ | ones < size, size <= bitsOfSf sf -> Just (sum [ elt * 2 ^ (size * i) | i <- [0 .. bitsOfSf sf `div` size - 1] ])
    where
      size = 2 ^ k :: Integer
      ones = imms `mod` size + 1
      rot  = immr `mod` size
      run  = 2 ^ ones - 1
      elt  = run `div` 2 ^ rot + run * 2 ^ (size - rot) `mod` 2 ^ size
  _ -> Nothing

-- ---------------------------------------------------------------------------
-- Instructions

build :: Form -> [Integer] -> Either Why Insn
build form fields = case (form, fields) of
  (FUdf, [imm]) -> Right (Udf imm)
  (FPcRel, [rd, hi, lo, op])
    | on op     -> Right (Adrp (zr rd) (4096 * signed 21 (4 * hi + lo)))
    | otherwise -> Right (Adr (zr rd) (signed 21 (4 * hi + lo)))
  -- (flags written: the destination is the zero register, not sp)
  (FAddSubImm, [rd, rn, imm, sh, s, op, sf]) ->
    Right (AddSubImm (sfOf sf) (addSubOf op) (on s) (if on s then zr rd else sp rd) (sp rn) imm (on sh))
  (FLogImm, [rd, rn, imms, immr, n, opc, sf]) -> case bitMask (sfOf sf) n immr imms of
    Just m  -> Right (LogImm (sfOf sf) (logOf opc) (if opc == 3 then zr rd else sp rd) (zr rn) m)
    Nothing -> undef
  (FMoveWide, [rd, imm, hw, opc, sf])
    | opc == 1 || (sf == 0 && hw >= 2) -> undef
    | otherwise -> Right (MoveWide (sfOf sf) (pick MovK [MovN, MovN, MovZ] opc) (zr rd) imm (16 * hw))
  (FBitfield, [rd, rn, imms, immr, n, opc, sf])
    | opc == 3 || n /= sf || (sf == 0 && (immr >= 32 || imms >= 32)) -> undef
    | otherwise -> Right (Bitfield (sfOf sf) (pick Ubfm [Sbfm, Bfm] opc) (zr rd) (zr rn) immr imms)
  (FExtract, [rd, rn, lsb, rm, n, sf])
    | n /= sf || (sf == 0 && lsb >= 32) -> undef
    | otherwise -> Right (Extract (sfOf sf) (zr rd) (zr rn) (zr rm) lsb)

  (FBCond, [c, off]) -> Right (BCond (condOf c) (4 * signed 19 off))
  (FExc, [ll, imm, opc]) -> case (opc, ll) of
    (0, 1) -> Right (Exc Svc imm)
    (0, 2) -> Right (Exc Hvc imm)
    (0, 3) -> Right (Exc Smc imm)
    (1, 0) -> Right (Exc Brk imm)
    (2, 0) -> Right (Exc Hlt imm)
    (5, 1) -> Right (Exc Dcps1 imm)
    (5, 2) -> Right (Exc Dcps2 imm)
    (5, 3) -> Right (Exc Dcps3 imm)
    _      -> undef
  (FHint, [n]) -> Right (Hint n)
  (FBarrier, [op2, crm]) -> case op2 of
    2 -> Right (Barrier Clrex crm)
    4 -> Right (Barrier Dsb crm)
    5 -> Right (Barrier Dmb crm)
    6 -> Right (Barrier Isb crm)
    -- (the speculation barrier, and a dsb of a later version)
    _ -> notYet
  -- (0 to 2 of op1 0 change the flags, in later versions)
  (FPstate, [op2, crm, op1]) -> if op1 == 0 && op2 <= 2 then notYet else Right (MsrImm op1 op2 crm)
  (FSys, [rt, op2, crm, crn, op1, l]) -> Right (Sys (on l) op1 crn crm op2 (zr rt))
  (FSysReg, [rt, r, l]) -> Right (if on l then Mrs (zr rt) (r + 0x8000) else Msr (r + 0x8000) (zr rt))

  (FBranchReg, [rn, opc]) -> case (opc, rn) of
    (0, _)  -> Right (Br (zr rn))
    (1, _)  -> Right (Blr (zr rn))
    (2, _)  -> Right (RetTo (zr rn))
    (4, 31) -> Right Eret
    (5, 31) -> Right Drps
    _       -> undef
  (FBranchImm, [off, op]) -> Right ((if on op then BlImm else BImm) (4 * signed 26 off))
  (FCmpBranch, [rt, off, op, sf]) -> Right (CmpBranch (sfOf sf) (on op) (zr rt) (4 * signed 19 off))
  (FTestBranch, [rt, off, lo, op, hi]) -> Right (TestBranch (on op) (zr rt) (32 * hi + lo) (4 * signed 14 off))

  (FExclusive, [rt, rn, rt2, o0, rs, o1, l, o2, size]) -> exclusive (on o2) (on l) (on o1) (on o0) size rs rt2 rn rt
  (FLoadLit, [rt, off, opc])
    | opc == 3  -> Right (PrfmLit rt (4 * signed 19 off))
    | otherwise -> Right (LoadLit (pick LitSw [LitW, LitX] opc) (zr rt) (4 * signed 19 off))
  (FPair, [rt, rn, rt2, imm, l, mode, opc]) -> pair (on l) opc (pick PairPre [PairNt, PairPost, PairOff] mode) rt rt2 rn (signed 7 imm)
  (FImm9, [rt, rn, mode, imm, opc, size]) -> ldst size opc rt rn (pick Pre [Unscaled, Post, Unpriv] mode (signed 9 imm))
  (FRegOff, [rt, rn, s, option, rm, opc, size])
    -- (an index is a word, or 64 bits)
    | option `div` 2 `mod` 2 == 0 -> undef
    | otherwise -> ldst size opc rt rn (Index (zr rm) (extOf option) (on s))
  (FImm12, [rt, rn, imm, opc, size]) -> ldst size opc rt rn (Scaled (imm * 2 ^ size))

  (FDp2, [rd, rn, op, rm, sf]) -> case (op, lookup op [(2, Udiv), (3, Sdiv), (8, Lslv), (9, Lsrv), (10, Asrv), (11, Rorv)]) of
    (_, Just k) -> Right (Dp2 (sfOf sf) k (zr rd) (zr rn) (zr rm))
    -- (the 64-bit one, and only it, in an X register)
    _ | op >= 16, op < 24 -> if on sf == (op `mod` 4 == 3) then Right (Crc32 (op >= 20) (sizeOf (op `mod` 4)) (zr rd) (zr rn) (zr rm)) else undef
      | otherwise -> notYet
  (FDp1, [rd, rn, op, sf]) -> case op of
    0 -> Right (Dp1 (sfOf sf) Rbit (zr rd) (zr rn))
    1 -> Right (Dp1 (sfOf sf) Rev16 (zr rd) (zr rn))
    2 -> Right (Dp1 (sfOf sf) (if on sf then Rev32 else RevAll) (zr rd) (zr rn))
    3 -> if on sf then Right (Dp1 S64 RevAll (zr rd) (zr rn)) else undef
    4 -> Right (Dp1 (sfOf sf) Clz (zr rd) (zr rn))
    5 -> Right (Dp1 (sfOf sf) Cls (zr rd) (zr rn))
    _ -> notYet
  (FLogShift, [rd, rn, imm, rm, n, sh, opc, sf])
    | sf == 0 && imm >= 32 -> undef
    | otherwise -> Right (LogShift (sfOf sf) (logOf opc) (on n) (zr rd) (zr rn) (zr rm) (shiftOf sh) imm)
  (FAddSubShift, [rd, rn, imm, rm, sh, s, op, sf])
    | sh == 3 || (sf == 0 && imm >= 32) -> undef
    | otherwise -> Right (AddSubShift (sfOf sf) (addSubOf op) (on s) (zr rd) (zr rn) (zr rm) (shiftOf sh) imm)
  (FAddSubExt, [rd, rn, imm, option, rm, s, op, sf])
    | imm > 4   -> undef
    | otherwise -> Right (AddSubExt (sfOf sf) (addSubOf op) (on s) (if on s then zr rd else sp rd) (sp rn) (zr rm) (extOf option) imm)
  (FCarry, [rd, rn, rm, s, op, sf]) -> Right (AddSubCarry (sfOf sf) (addSubOf op) (on s) (zr rd) (zr rn) (zr rm))
  (FCondCmp, [nzcv, rn, k, c, rm, op, sf]) ->
    Right (CondCmp (sfOf sf) (addSubOf op) (zr rn) (if on k then ByImm rm else ByReg (zr rm)) nzcv (condOf c))
  (FCondSel, [rd, rn, k, c, rm, op, sf]) ->
    Right (CondSel (sfOf sf) (pick Csneg [Csel, Csinc, Csinv] (2 * op + k)) (zr rd) (zr rn) (zr rm) (condOf c))
  (FDp3, [rd, rn, ra, o0, rm, op, sf]) -> case op of
    0           -> Right (MulAdd (sfOf sf) (addSubOf o0) (zr rd) (zr rn) (zr rm) (zr ra))
    _ | sf == 0 -> undef
    1           -> Right (MulAddLong True (addSubOf o0) (zr rd) (zr rn) (zr rm) (zr ra))
    5           -> Right (MulAddLong False (addSubOf o0) (zr rd) (zr rn) (zr rm) (zr ra))
    2 | o0 == 0 -> high True ra (MulHigh True (zr rd) (zr rn) (zr rm))
    6 | o0 == 0 -> high False ra (MulHigh False (zr rd) (zr rn) (zr rm))
    _           -> notYet
  -- (a row's fields are as many as its pattern has free ones)
  _ -> undef
  where
    -- the field of the register that the high half of a product has not
    -- should be ones
    high _ ra i = if ra == 31 then Right i else unpred

-- | A load or store of one register, or a prefetch.
ldst :: Integer -> Integer -> Integer -> Integer -> At -> Either Why Insn
ldst size opc rt rn at = case opc of
  0 -> based (Ldst (Store (sizeOf size)) (zr rt) (sp rn) at)
  1 -> based (Ldst (Load (sizeOf size)) (zr rt) (sp rn) at)
  2 | size == 3 -> case at of
        Post _   -> undef
        Pre _    -> undef
        Unpriv _ -> undef
        _        -> Right (Prfm rt (sp rn) at)
    | otherwise -> based (Ldst (LoadS (sizeOf size) S64) (zr rt) (sp rn) at)
  _ | size >= 2 -> undef
    | otherwise -> based (Ldst (LoadS (sizeOf size) S32) (zr rt) (sp rn) at)
  where
    -- a base that changes may not be the register loaded or stored
    based i = case at of
      Post _ | rt == rn, rn /= 31 -> unpred
      Pre _  | rt == rn, rn /= 31 -> unpred
      _                           -> Right i

-- | A load or store of two registers.
pair :: Bool -> Integer -> PairAt -> Integer -> Integer -> Integer -> Integer -> Either Why Insn
pair load opc at rt rt2 rn imm = case (opc, load) of
  (0, True)  -> ok (Pair LdpW (zr rt) (zr rt2) (sp rn) (4 * imm) at)
  (0, False) -> ok (Pair StpW (zr rt) (zr rt2) (sp rn) (4 * imm) at)
  (1, True)  -> if at == PairNt then undef else ok (Pair LdpSw (zr rt) (zr rt2) (sp rn) (4 * imm) at)
  -- (a pair with its tag, in a later version)
  (1, False) -> if at == PairNt then undef else notYet
  (2, True)  -> ok (Pair LdpX (zr rt) (zr rt2) (sp rn) (8 * imm) at)
  (2, False) -> ok (Pair StpX (zr rt) (zr rt2) (sp rn) (8 * imm) at)
  -- (pairs with the rights of EL0, in a later version)
  _          -> notYet
  where
    ok i | load, rt == rt2 = unpred
         | at `elem` [PairPost, PairPre], rn /= 31, rn `elem` [rt, rt2] = unpred
         | otherwise = Right i

-- | Exclusive, and ordered, loads and stores. Registers they have no use
-- for are fields of ones.
exclusive :: Bool -> Bool -> Bool -> Bool -> Integer -> Integer -> Integer -> Integer -> Integer -> Either Why Insn
exclusive o2 load o1 o0 size rs rt2 rn rt
  -- (compare and swap, and the limited ordering regions: later versions)
  | o2, o1 || not o0 = notYet
  | o2 = if rs /= 31 || rt2 /= 31 then unpred else Right ((if load then LoadAcq else StoreRel) (sizeOf size) (zr rt) (sp rn))
  | o1, size < 2 = notYet
  | o1, load = if rs /= 31 || rt == rt2 then unpred else Right (LoadExPair o0 (sfOf (size - 2)) (zr rt) (zr rt2) (sp rn))
  | o1 = if status [rt, rt2] then unpred else Right (StoreExPair o0 (sfOf (size - 2)) (zr rs) (zr rt) (zr rt2) (sp rn))
  | rt2 /= 31 = unpred
  | load = if rs /= 31 then unpred else Right (LoadEx o0 (sizeOf size) (zr rt) (sp rn))
  | otherwise = if status [rt] then unpred else Right (StoreEx o0 (sizeOf size) (zr rs) (zr rt) (sp rn))
  where
    -- the register for the outcome may be none of the others
    status rts = rs `elem` rts || (rs == rn && rn /= 31)
