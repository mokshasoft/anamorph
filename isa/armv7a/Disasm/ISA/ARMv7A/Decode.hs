-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A32 instruction decoding (ARMv7-A, the ARM instruction set), following
-- the decode tables of the ARMv7-A/R Architecture Reference Manual (A5):
-- the integer instructions, the media instructions (SIMD on halves and
-- bytes, saturation, bit fields), division, the system instructions of
-- the virtualization and security extensions, and the coprocessor
-- instructions as such. VFP and Advanced SIMD (coprocessors 10 and 11, and
-- the unconditional SIMD space) are not decoded yet: they give 'NotYet'.
--
-- 'decode' turns one word into a 'D': base mnemonic, whether it sets the
-- flags, its condition, and operands. The operands are this module's own
-- 'Op', not the core's 'Disasm.Core.Operand', which has no register
-- shifted by a register, no subtracted index register, and no index
-- shifted other than left: A32 has all three.
--
-- Spelling follows LLVM (llvm-objdump), so a listing can be checked line
-- by line against it (isa/armv7a/tools/a32_check.py). That includes which immediates
-- it prints in hex and which in decimal: it depends on the operand's kind,
-- and each 'Op' says which.
--
-- Encodings that are UNDEFINED or UNPREDICTABLE give which; the caller emits a
-- placeholder for the word. A32 instructions are all one word long, so an
-- unknown one does not put the next out of step.
module Disasm.ISA.ARMv7A.Decode
  ( D(..)
  , Op(..)
  , Shift(..)
  , Mode(..)
  , Style(..)
  , Why(..)
  , decode
  , render
  , mnemonic
  , renderOp
  , shiftName
  , regName
  , condName
  , writesPc
  ) where

import           Data.Bits ((.&.), (.|.), complement, rotateL, rotateR, shiftL, shiftR, testBit)
import           Data.List (intercalate)
import           Data.Word (Word32, Word64)
import           Disasm.ISA.ARMv7A.Mn
  ( Mn
        ( Adc, Add, And, Asr, B, Bfc, Bfi, Bic, Bkpt, Bl, Blx, Bx, Bxj, Cdp, Cdp2, Clrex, Clz, Cmn,
          Cmp, Cps, Cpsid, Cpsie, Dbg, Dmb, Dsb, Eor, Eret, Hvc, Isb, Ldc, Ldc2, Ldc2l, Ldcl, Ldm,
          Ldmda, Ldmdb, Ldmib, Ldr, Ldrb, Ldrbt, Ldrd, Ldrex, Ldrexb, Ldrexd, Ldrexh, Ldrh, Ldrht,
          Ldrsb, Ldrsbt, Ldrsh, Ldrsht, Ldrt, Lsl, Lsr, Mcr, Mcr2, Mcrr, Mcrr2, Mla, Mls, Mov,
          Movt, Movw, Mrc, Mrc2, Mrrc, Mrrc2, Mrs, Msr, Mul, Mvn, Nop, Orr, Parallel, Pkhbt, Pkhtb,
          Pld, Pldw, Pli, Pop, Push, Qadd, Qdadd, Qdsub, Qsub, Rbit, Rev, Rev16, Revsh, Rfeda,
          Rfedb, Rfeia, Rfeib, Ror, Rrx, Rsb, Rsc, Sbc, Sbfx, Sdiv, Sel, Setend, Sev, Smc, Smlabb,
          Smlabt, Smlad, Smladx, Smlal, Smlalbb, Smlalbt, Smlald, Smlaldx, Smlaltb, Smlaltt,
          Smlatb, Smlatt, Smlawb, Smlawt, Smlsd, Smlsdx, Smlsld, Smlsldx, Smmla, Smmlar, Smmls,
          Smmlsr, Smmul, Smmulr, Smuad, Smuadx, Smulbb, Smulbt, Smull, Smultb, Smultt, Smulwb,
          Smulwt, Smusd, Smusdx, Srsda, Srsdb, Srsia, Srsib, Ssat, Ssat16, Stc, Stc2, Stc2l, Stcl,
          Stm, Stmda, Stmdb, Stmib, Str, Strb, Strbt, Strd, Strex, Strexb, Strexd, Strexh, Strh,
          Strht, Strt, Sub, Svc, Swp, Swpb, Sxtab, Sxtab16, Sxtah, Sxtb, Sxtb16, Sxth, Teq, Tst,
          Ubfx, Udf, Udiv, Umaal, Umlal, Umull, Usad8, Usada8, Usat, Usat16, Uxtab, Uxtab16, Uxtah,
          Uxtb, Uxtb16, Uxth, Wfe, Wfi, Yield )
  , POp(Add16, Add8, Asx, Sax, Sub16, Sub8)
  , PPre(PQ, PS, PSH, PU, PUH, PUQ)
  )
import qualified Disasm.ISA.ARMv7A.Mn as Mn
import           Numeric (showHex)

data Shift = SLsl | SLsr | SAsr | SRor | SRrx
  deriving (Eq, Show)

-- | How an immediate offset is printed: LLVM prints some in hex, some in
-- decimal.
data Style = Hex | Dec
  deriving (Eq, Show)

-- | @[b, o]@, @[b, o]!@ or @[b], o@.
data Mode = Off | Pre | Post
  deriving (Eq, Show)

data Op
  = R !Int                      -- ^ a core register
  | RBang !Int                  -- ^ a base register written back, @r0!@
  | ImmH !Integer               -- ^ an immediate printed in hex
  | ImmD !Integer               -- ^ an immediate printed in decimal
  | ModImm !Bool !Int !Int      -- ^ a modified immediate: unsigned?, 8 bits, rotation (right, even)
  | Target !Word64              -- ^ where a branch goes
  | ShImm !Int !Shift !Int      -- ^ a register shifted by a constant (as done: @lsr #32@)
  | ShReg !Int !Shift !Int      -- ^ a register shifted by a register
  | MemI !Int !Bool !Integer !Mode !Style
                                -- ^ base, subtract?, offset, mode
  | MemR !Int !Bool !Int !Shift !Int !Mode
                                -- ^ base, subtract?, index, its shift and amount (0: none), mode
  | List ![Int] !Bool           -- ^ registers, and @^@ (the user registers, or a return from an exception)
  | Txt !String                 -- ^ a name: a status register, a coprocessor, a barrier
  deriving (Eq, Show)

-- | Why a word is no instruction here.
data Why
  = Undefined        -- ^ UNDEFINED, or unallocated
  | Unpredictable    -- ^ UNPREDICTABLE: bits the encoding fixes do not hold, a bit field past the register, ...
  | NotYet           -- ^ an instruction not decoded yet (VFP, Advanced SIMD, banked registers)
  deriving (Eq, Show)

data D = D
  { dMn   :: !Mn
  , dS    :: !Bool               -- ^ sets the flags (the @s@ suffix)
  , dCond :: !Int                -- ^ 0-14 (14: always); 15 for the unconditional instructions
  , dOps  :: ![Op]
  } deriving (Eq, Show)

regName :: Int -> String
regName n = case n of
  13 -> "sp"; 14 -> "lr"; 15 -> "pc"
  _  -> 'r' : show n

condName :: Int -> String
condName c = ["eq","ne","hs","lo","mi","pl","vs","vc","hi","ls","ge","lt","gt","le","",""] !! (c .&. 15)

-- | As LLVM prints it.
mnemonic :: D -> String
mnemonic d = Mn.mnText (dMn d) ++ (if dS d then "s" else "") ++ condName (dCond d)

render :: D -> String
render d = case dOps d of
  []  -> mnemonic d
  ops -> mnemonic d ++ " " ++ intercalate ", " (map renderOp ops)

renderOp :: Op -> String
renderOp o = case o of
  R n            -> regName n
  RBang n        -> regName n ++ "!"
  ImmH n         -> '#' : hexS n
  ImmD n         -> '#' : show n
  ModImm u b rot -> modImm u b rot
  Target t       -> "0x" ++ showHex t ""
  ShImm r k n    -> regName r ++ shiftS k n
  ShReg r k s    -> regName r ++ ", " ++ shiftName k ++ " " ++ regName s
  List rs up     -> "{" ++ intercalate ", " (map regName rs) ++ "}" ++ (if up then " ^" else "")
  Txt s          -> s
  MemI b neg n mode st ->
    let k = "#" ++ (if neg then "-" else "") ++ (if st == Hex then hexS n else show n)
    in case mode of
         Off | n == 0 && not neg -> "[" ++ regName b ++ "]"
             | otherwise         -> "[" ++ regName b ++ ", " ++ k ++ "]"
         Pre  -> "[" ++ regName b ++ ", " ++ k ++ "]!"
         Post -> "[" ++ regName b ++ "], " ++ k
  MemR b neg i k n mode ->
    let x = (if neg then "-" else "") ++ regName i ++ (if k == SLsl && n == 0 then "" else shiftS k n)
    in case mode of
         Off  -> "[" ++ regName b ++ ", " ++ x ++ "]"
         Pre  -> "[" ++ regName b ++ ", " ++ x ++ "]!"
         Post -> "[" ++ regName b ++ "], " ++ x
  where
    shiftS SRrx _ = ", rrx"
    shiftS k n    = ", " ++ shiftName k ++ " #" ++ show n

shiftName :: Shift -> String
shiftName k = case k of
  SLsl -> "lsl"; SLsr -> "lsr"; SAsr -> "asr"; SRor -> "ror"; SRrx -> "rrx"

hexS :: Integer -> String
hexS n
  | n < 0     = "-0x" ++ showHex (negate n) ""
  | otherwise = "0x" ++ showHex n ""

-- | A modified immediate as LLVM prints it: its value (signed, unless it
-- goes to pc or a status register) when the encoding is the one LLVM
-- would choose for that value, else its two fields.
modImm :: Bool -> Int -> Int -> String
modImm u b rot
  | soImmVal v == Just (rot `div` 2 * 256 + b) =
      '#' : (if u || v < 0x80000000 then show v else show (toInteger v - 0x100000000))
  | otherwise = "#" ++ show b ++ ", #" ++ show rot
  where v = (fromIntegral b :: Word32) `rotateR` rot

-- | LLVM's ARM_AM::getSOImmVal: the encoding it chooses for a value.
soImmVal :: Word32 -> Maybe Int
soImmVal a
  | a .&. complement 255 == 0 = Just (fromIntegral a)
  | (complement 255 `rotateR` r) .&. a /= 0 = Nothing
  | otherwise = Just (fromIntegral (a `rotateL` r) .|. (r `div` 2) `shiftL` 8)
  where
    r = rotate
    rotate
      | ok tz = (32 - tz) .&. 31
      | a .&. 63 /= 0, ok tz2 = (32 - tz2) .&. 31
      | otherwise = (32 - tz) .&. 31
    tz = ctz a .&. complement 1
    tz2 = ctz (a .&. complement 63) .&. complement 1
    ok k = (a `rotateR` k) .&. complement 255 == 0
    ctz x = length (takeWhile (not . testBit x) [0 .. 31])

-- | Does it write the pc, so that it is a jump? (A load of the pc, an
-- operation into it, or a branch.)
writesPc :: D -> Bool
writesPc d = case (dMn d, dOps d) of
  (m, _) | m `elem` [B, Bl, Blx, Bx, Bxj, Eret, Rfeda, Rfedb, Rfeia, Rfeib] -> True
  (m, List rs _ : _) | m `elem` [Pop] -> 15 `elem` rs
  (m, _ : List rs _ : _) | m `elem` [Ldm, Ldmda, Ldmdb, Ldmib] -> 15 `elem` rs
  (m, R 15 : _) | m `notElem` [Str, Strb, Strh, Strd, Strt, Strbt, Strht, Tst, Teq, Cmp, Cmn, Bkpt, Svc] -> m `notElem` [Mcr, Mcr2, Mcrr, Mcrr2]
  _ -> False

-- ---------------------------------------------------------------------------

bits :: Word32 -> Int -> Int -> Int
bits x hi lo = fromIntegral ((x `shiftR` lo) .&. ((1 `shiftL` (hi - lo + 1)) - 1))

signExt :: Int -> Int -> Integer
signExt nbits v = toInteger (if testBit v (nbits - 1) then v - (1 `shiftL` nbits) else v)

-- | DecodeImmShift: a shift as encoded (type, 5 bits) and as done.
immShift :: Int -> Int -> (Shift, Int)
immShift ty n = case (ty, n) of
  (0, _) -> (SLsl, n)
  (1, 0) -> (SLsr, 32)
  (1, _) -> (SLsr, n)
  (2, 0) -> (SAsr, 32)
  (2, _) -> (SAsr, n)
  (_, 0) -> (SRrx, 0)
  _      -> (SRor, n)

shiftOf :: Int -> Shift
shiftOf ty = [SLsl, SLsr, SAsr, SRor] !! ty

-- | Decode the word at a byte address.
decode :: Word64 -> Word32 -> Either Why D
decode addr w
  | cond == 15 = unconditional
  | otherwise = case f 27 25 of
      0 -> dpMisc
      1 -> dpMisc
      2 -> loadStore
      3 | not (t 4) -> loadStore
        | otherwise -> media
      4 -> block
      5 -> mk (if t 24 then Bl else B) [Target (target (toInteger (f 23 0) * 4) 26)]
      _ -> coproc
  where
    cond = f 31 28
    f = bits w
    t = testBit w
    rn = f 19 16
    rd = f 15 12
    rs = f 11 8
    rm = f 3 0
    s = t 20
    mk mn ops = Right (D mn False cond ops)
    mkS mn ops = Right (D mn s cond ops)
    undef = Left Undefined
    unpredictable = Left Unpredictable
    notYet = Left NotYet
    target off nb = fromInteger ((toInteger addr + 8 + signExt nb (fromInteger off)) `mod` 0x100000000)
    regs = [ i | i <- [0 .. 15], t i ]
    mode = case (t 24, t 21) of
      (False, _)   -> Post
      (True, True) -> Pre
      _            -> Off
    cp = Txt ('p' : show (f 11 8))
    cr n = Txt ('c' : show n)
    -- The bits an encoding fixes, "(0)" and "(1)" in the manual: where they
    -- do not hold, the instruction is UNPREDICTABLE, and unknown here.
    ones hi lo = f hi lo == (1 `shiftL` (hi - lo + 1)) - 1
    zeros hi lo = f hi lo == 0
    fixed c x = if c then x else unpredictable

    -- data processing and miscellaneous (A5.2) ----------------------------
    dpMisc
      | t 25 = case op1 of
          0x10 -> mk Movw [R rd, ImmH (toInteger (rn * 4096 + f 11 0))]
          0x14 -> mk Movt [R rd, ImmH (toInteger (rn * 4096 + f 11 0))]
          _ | op1 .&. 0x1B == 0x12 -> msrImmHints
            | otherwise -> dataProc (ModImm (rd == 15 && f 24 21 == 13) (f 7 0) (2 * f 11 8))
      | op2 .&. 9 /= 9 =
          if op1 .&. 0x19 == 0x10
            then (if op2 < 8 then misc else halfMul)
            else if even op2
              then dataProc (let (k, n) = immShift (f 6 5) (f 11 7) in if k == SLsl && n == 0 then R rm else ShImm rm k n)
              else dataProc (ShReg rm (shiftOf (f 6 5)) rs)
      | op2 == 9 = if op1 < 16 then multiply else sync
      | op1 .&. 0x12 == 0x02 = extraUnpriv
      | otherwise = extra
      where op1 = f 24 20
            op2 = f 7 4

    dataProc op2 = case f 24 21 of
      8  -> fixed (zeros 15 12) (mk Tst [R rn, op2])
      9  -> fixed (zeros 15 12) (mk Teq [R rn, op2])
      10 -> fixed (zeros 15 12) (mk Cmp [R rn, op2])
      11 -> fixed (zeros 15 12) (mk Cmn [R rn, op2])
      13 -> fixed (zeros 19 16) $ case op2 of
              ShImm m SRrx _ -> mkS Rrx [R rd, R m]
              ShImm m k n    -> mkS (shiftMn k) [R rd, R m, ImmD (toInteger n)]
              ShReg m k x    -> mkS (shiftMn k) [R rd, R m, R x]
              _              -> mkS Mov [R rd, op2]
      15 -> fixed (zeros 19 16) (mkS Mvn [R rd, op2])
      o  -> mkS ([And, Eor, Sub, Rsb, Add, Adc, Sbc, Rsc, Tst, Teq, Cmp, Cmn, Orr, Mov, Bic] !! o) [R rd, R rn, op2]
    shiftMn k = case k of
      SLsl -> Lsl; SLsr -> Lsr; SAsr -> Asr; _ -> Ror

    msrImmHints
      | not (ones 15 12) = unpredictable
      | not (t 22) && rn == 0 = fixed (zeros 11 8) $ case f 7 0 of
          0 -> mk Nop []
          1 -> mk Yield []
          2 -> mk Wfe []
          3 -> mk Wfi []
          4 -> mk Sev []
          v | v >= 0xF0 -> mk Dbg [ImmH (toInteger (v .&. 15))]
          _ -> undef
      | otherwise = mk Msr [Txt (msrMask (t 22) rn), ModImm True (f 7 0) (2 * f 11 8)]

    misc = case (f 6 4, f 22 21) of
      (0, op) | t 9 -> notYet          -- banked registers (virtualization)
              | even op -> fixed (ones 19 16 && zeros 11 0) (mk Mrs [R rd, Txt (if t 22 then "spsr" else "apsr")])
              | otherwise -> fixed (ones 15 12 && zeros 11 8) (mk Msr [Txt (msrMask (t 22) rn), R rm])
      (1, 1) -> fixed (ones 19 8) (mk Bx [R rm])
      (1, 3) -> fixed (ones 19 16 && ones 11 8) (mk Clz [R rd, R rm])
      (2, 1) -> fixed (ones 19 8) (mk Bxj [R rm])
      (3, 1) -> fixed (ones 19 8) (mk Blx [R rm])
      (5, op) -> fixed (zeros 11 8) (mk ([Qadd, Qsub, Qdadd, Qdsub] !! op) [R rd, R rm, R rn])
      (6, 3) -> fixed (zeros 19 8 && rm == 14) (mk Eret [])
      -- (only unconditional: a condition is UNPREDICTABLE)
      (7, 1) -> fixed (cond == 14) (mk Bkpt [ImmH (toInteger (f 19 8 * 16 + rm))])
      (7, 2) -> fixed (cond == 14) (mk Hvc [ImmH (toInteger (f 19 8 * 16 + rm))])
      (7, 3) -> fixed (zeros 19 8) (mk Smc [ImmH (toInteger rm)])
      _ -> undef

    halfMul =
      let x = if t 5 then 2 else 0; y = if t 6 then 1 else 0
          dd = R rn; nn = R rm; mm = R rs; aa = R rd
      in case f 22 21 of
           0 -> mk ([Smlabb, Smlabt, Smlatb, Smlatt] !! (x + y)) [dd, nn, mm, aa]
           1 | t 5 -> fixed (zeros 15 12) (mk ([Smulwb, Smulwt] !! y) [dd, nn, mm])
             | otherwise -> mk ([Smlawb, Smlawt] !! y) [dd, nn, mm, aa]
           2 -> mk ([Smlalbb, Smlalbt, Smlaltb, Smlaltt] !! (x + y)) [R rd, R rn, nn, mm]
           _ -> fixed (zeros 15 12) (mk ([Smulbb, Smulbt, Smultb, Smultt] !! (x + y)) [dd, nn, mm])

    multiply =
      let long = [R rd, R rn, R rm, R rs]
      in case f 23 21 of
           0 -> fixed (zeros 15 12) (mkS Mul [R rn, R rm, R rs])
           1 -> mkS Mla [R rn, R rm, R rs, R rd]
           2 | not s -> mk Umaal long
           3 | not s -> mk Mls [R rn, R rm, R rs, R rd]
           4 -> mkS Umull long
           5 -> mkS Umlal long
           6 -> mkS Smull long
           7 -> mkS Smlal long
           _ -> undef

    sync =
      let at = MemI rn False 0 Off Hex
      in case f 23 20 of
           o | o .&. 0xB == 0 -> fixed (zeros 11 8) (mk (if t 22 then Swpb else Swp) [R rd, R rm, at])
             | o .&. 0x8 == 0 -> unpredictable
             | even o, not (ones 11 8) -> unpredictable
             | odd o, not (ones 11 8 && ones 3 0) -> unpredictable
           8  -> mk Strex [R rd, R rm, at]
           9  -> mk Ldrex [R rd, at]
           -- (a pair: an even register and the next)
           10 -> fixed (even rm && rm /= 14) (mk Strexd [R rd, R rm, R (rm + 1), at])
           11 -> fixed (even rd && rd /= 14) (mk Ldrexd [R rd, R (rd + 1), at])
           12 -> mk Strexb [R rd, R rm, at]
           13 -> mk Ldrexb [R rd, at]
           14 -> mk Strexh [R rd, R rm, at]
           _  -> mk Ldrexh [R rd, at]

    -- LDRH and the like (addressing mode 3: offsets in decimal)
    am3
      | t 22 = MemI rn (not (t 23)) (toInteger (f 11 8 * 16 + rm)) mode Dec
      | otherwise = MemR rn (not (t 23)) rm SLsl 0 mode
    -- (part of a word does not go to the pc, nor comes from it)
    part m = if rd == 15 then unpredictable else mk m [R rd, am3]
    extra = fixed (t 22 || zeros 11 8) $ case (f 6 5, s) of
      (1, False) -> part Strh
      (1, True)  -> part Ldrh
      (2, False) -> fixed (even rd && rd /= 14) (mk Ldrd [R rd, R (rd + 1), am3])
      (2, True)  -> part Ldrsb
      (3, False) -> fixed (even rd && rd /= 14) (mk Strd [R rd, R (rd + 1), am3])
      _          -> part Ldrsh
    extraUnpriv = fixed (t 22 || zeros 11 8) $ case (f 6 5, s) of
      (1, False) -> part Strht
      (1, True)  -> part Ldrht
      (2, True)  -> part Ldrsbt
      (3, True)  -> part Ldrsht
      _          -> undef

    -- load and store word or byte (A5.3) ----------------------------------
    loadStore =
      let unpriv = not (t 24) && t 21
          mn = case (s, t 22, unpriv) of
                 (False, False, False) -> Str
                 (False, False, True)  -> Strt
                 (False, True, False)  -> Strb
                 (False, True, True)   -> Strbt
                 (True, False, False)  -> Ldr
                 (True, False, True)   -> Ldrt
                 (True, True, False)   -> Ldrb
                 (True, True, True)    -> Ldrbt
          a | not (t 25) = MemI rn (not (t 23)) (toInteger (f 11 0)) mode (if mode == Post then Dec else Hex)
            | otherwise = let (k, n) = immShift (f 6 5) (f 11 7) in MemR rn (not (t 23)) rm k n mode
      -- (only a whole word goes to the pc)
      in if rd == 15 && (t 22 || s && unpriv) then unpredictable else mk mn [R rd, a]

    -- media (A5.4) ---------------------------------------------------------
    media = case f 24 20 of
      o | o < 8  -> parallel
        | o < 16 -> packing
        | o < 24 -> signedMul
      24 | f 7 5 == 0 ->
             if rd == 15 then mk Usad8 [R rn, R rm, R rs] else mk Usada8 [R rn, R rm, R rs, R rd]
      31 | f 7 5 == 7 -> fixed (cond == 14) $ mk Udf [ImmH (toInteger (f 19 8 * 16 + rm))]
      o | o .&. 0x1E == 0x1A, f 6 5 == 2 -> field (f 20 16 + 1) >>= \wd -> mk Sbfx [R rd, R rm, ImmH (toInteger lsb), ImmH wd]
        | o .&. 0x1E == 0x1C, f 6 5 == 0 -> field (f 20 16 - lsb + 1) >>= \wd ->
            if rm == 15 then mk Bfc [R rd, ImmD (toInteger lsb), ImmD wd]
                        else mk Bfi [R rd, R rm, ImmD (toInteger lsb), ImmD wd]
        | o .&. 0x1E == 0x1E, f 6 5 == 2 -> field (f 20 16 + 1) >>= \wd -> mk Ubfx [R rd, R rm, ImmH (toInteger lsb), ImmH wd]
      _ -> undef
      where
        lsb = f 11 7
        -- only a field inside the register; the rest is UNPREDICTABLE
        field wd | wd >= 1 && lsb + wd <= 32 = Right (toInteger wd)
                 | otherwise = unpredictable

    parallel = do
      _ <- fixed (ones 11 8) (Right ())
      pre <- maybe undef Right $ lookup (t 22, f 21 20) [ ((False, 1), PS), ((False, 2), PQ), ((False, 3), PSH)
                                    , ((True, 1), PU), ((True, 2), PUQ), ((True, 3), PUH) ]
      op <- maybe undef Right $ lookup (f 7 5) [(0, Add16), (1, Asx), (2, Sax), (3, Sub16), (4, Add8), (7, Sub8)]
      mk (Parallel pre op) [R rd, R rn, R rm]

    packing =
      let rot = f 11 10 * 8
          rmRot = if rot == 0 then R rm else ShImm rm SRor rot
          ext a b = fixed (zeros 9 8) (if rn == 15 then mk a [R rd, rmRot] else mk b [R rd, R rn, rmRot])
          rev mn = fixed (ones 19 16 && ones 11 8) (mk mn [R rd, R rm])
          imm5 = f 11 7
          satShift = case (t 6, imm5) of
            (False, 0) -> []
            (False, n) -> [ShImm rm SLsl n]
            (True, 0)  -> [ShImm rm SAsr 32]
            (True, n)  -> [ShImm rm SAsr n]
          sat k = ImmH (toInteger k) : (if null satShift then [R rm] else satShift)
      in case (f 22 20, f 7 5) of
           (0, o) | even o ->
             if t 6 then mk Pkhtb [R rd, R rn, ShImm rm SAsr (if imm5 == 0 then 32 else imm5)]
                    else mk Pkhbt [R rd, R rn, if imm5 == 0 then R rm else ShImm rm SLsl imm5]
           (0, 3) -> ext Sxtb16 Sxtab16
           (0, 5) -> fixed (ones 11 8) (mk Sel [R rd, R rn, R rm])
           (o, x) | o .&. 6 == 2, even x -> mk Ssat (R rd : sat (f 20 16 + 1))
           (2, 1) -> fixed (ones 11 8) (mk Ssat16 [R rd, ImmH (toInteger (f 19 16 + 1)), R rm])
           (2, 3) -> ext Sxtb Sxtab
           (3, 1) -> rev Rev
           (3, 3) -> ext Sxth Sxtah
           (3, 5) -> rev Rev16
           (4, 3) -> ext Uxtb16 Uxtab16
           (o, x) | o .&. 6 == 6, even x -> mk Usat (R rd : sat (f 20 16))
           (6, 1) -> fixed (ones 11 8) (mk Usat16 [R rd, ImmH (toInteger (f 19 16)), R rm])
           (6, 3) -> ext Uxtb Uxtab
           (7, 1) -> rev Rbit
           (7, 3) -> ext Uxth Uxtah
           (7, 5) -> rev Revsh
           _ -> undef

    signedMul =
      let x = t 5
          pick a b = if x then b else a
          dd = R rn; nn = R rm; mm = R rs; aa = R rd
      in case (f 22 20, f 7 5 `div` 2) of
           (0, 0) | rd /= 15  -> mk (pick Smlad Smladx) [dd, nn, mm, aa]
                  | otherwise -> mk (pick Smuad Smuadx) [dd, nn, mm]
           (0, 1) | rd /= 15  -> mk (pick Smlsd Smlsdx) [dd, nn, mm, aa]
                  | otherwise -> mk (pick Smusd Smusdx) [dd, nn, mm]
           (1, 0) | f 7 5 == 0 -> fixed (ones 15 12) (mk Sdiv [dd, nn, mm])
           (3, 0) | f 7 5 == 0 -> fixed (ones 15 12) (mk Udiv [dd, nn, mm])
           (4, 0) -> mk (pick Smlald Smlaldx) [R rd, R rn, nn, mm]
           (4, 1) -> mk (pick Smlsld Smlsldx) [R rd, R rn, nn, mm]
           (5, 0) | rd /= 15  -> mk (pick Smmla Smmlar) [dd, nn, mm, aa]
                  | otherwise -> mk (pick Smmul Smmulr) [dd, nn, mm]
           (5, 3) -> mk (pick Smmls Smmlsr) [dd, nn, mm, aa]
           _ -> undef

    -- branches and block transfer (A5.5) -----------------------------------
    block =
      let base = if t 21 then RBang rn else R rn
          up = t 22
          mn = case (f 24 23, s) of
                 (0, False) -> Stmda; (0, True) -> Ldmda
                 (1, False) -> Stm;   (1, True) -> Ldm
                 (2, False) -> Stmdb; (2, True) -> Ldmdb
                 (_, False) -> Stmib; (_, True) -> Ldmib
      in if null regs then unpredictable else case mn of
           Ldm | not up, t 21, rn == 13, length regs >= 2 -> mk Pop [List regs False]
           Stmdb | not up, t 21, rn == 13, length regs >= 2 -> mk Push [List regs False]
           _ -> mk mn [base, List regs up]

    -- coprocessors and SVC (A5.6) -------------------------------------------
    coproc
      | f 25 24 == 3 = mk Svc [ImmH (toInteger (f 23 0))]
      | f 25 21 == 0 = undef
      | f 11 9 == 5 = notYet                    -- VFP and Advanced SIMD: not yet
      | otherwise = coprocessor False

    coprocessor two
      | two && f 11 9 == 5 = undef
      | f 25 21 == 2 = mk (pick (if s then Mrrc else Mcrr) (if s then Mrrc2 else Mcrr2))
                          [cp, ImmH (toInteger (f 7 4)), R rd, R rn, cr rm]
      | not (t 25) =
          let mn = case (s, t 22) of
                     (False, False) -> pick Stc Stc2
                     (False, True)  -> pick Stcl Stc2l
                     (True, False)  -> pick Ldc Ldc2
                     (True, True)   -> pick Ldcl Ldc2l
              a | t 24 || t 21 = MemI rn (not (t 23)) (toInteger (f 7 0 * 4)) mode Dec
                | otherwise = Txt ("[" ++ regName rn ++ "], {" ++ show (f 7 0) ++ "}")
          in mk mn [cp, cr rd, a]
      | not (t 4) = mk (pick Cdp Cdp2) [cp, ImmH (toInteger (f 23 20)), cr rd, cr rn, cr rm, ImmH (toInteger (f 7 5))]
      | otherwise =
          mk (if s then pick Mrc Mrc2 else pick Mcr Mcr2)
             [cp, ImmH (toInteger (f 23 21)), if s && rd == 15 then Txt "apsr_nzcv" else R rd, cr rn, cr rm, ImmH (toInteger (f 7 5))]
      where pick a b = if two then b else a

    -- unconditional (A5.7) ---------------------------------------------------
    unconditional = case f 27 25 of
      o | o < 4 -> uncondMisc
      4 | f 22 20 .&. 5 == 4 -> fixed (f 19 5 == 0x6828) $ mk ([Srsda, Srsia, Srsdb, Srsib] !! f 24 23) [if t 21 then RBang 13 else R 13, ImmH (toInteger (f 4 0))]
        | f 22 20 .&. 5 == 1 -> fixed (f 15 0 == 0x0A00) $ mk ([Rfeda, Rfeia, Rfedb, Rfeib] !! f 24 23) [if t 21 then RBang rn else R rn]
        | otherwise -> undef
      5 -> mk Blx [Target (target (toInteger (f 23 0) * 4 + (if t 24 then 2 else 0)) 26)]
      6 | f 25 21 == 0 -> undef
        | otherwise -> coprocessor True
      _ | not (t 24) -> coprocessor True
        | otherwise -> undef

    uncondMisc =
      let op1 = f 26 20; op2 = f 7 4
          hint mn
            | not (ones 15 12) = unpredictable
            | t 25 = if even op2 then let (k, n) = immShift (f 6 5) (f 11 7) in mk mn [MemR rn (not (t 23)) rm k n Off] else undef
            | otherwise = mk mn [MemI rn (not (t 23)) (toInteger (f 11 0)) Off Hex]
      in case () of
           _ | op1 == 0x10, op2 .&. 2 == 0, not (t 16) -> cps
             | op1 == 0x10, op2 == 0, t 16 -> fixed (zeros 19 17 && zeros 15 10 && zeros 8 0) $ mk Setend [Txt (if t 9 then "be" else "le")]
             | op1 .&. 0x60 == 0x20 -> notYet        -- Advanced SIMD data processing
             | op1 .&. 0x71 == 0x40 -> notYet        -- Advanced SIMD loads and stores
             | op1 .&. 0x57 == 0x45 -> hint Pli
             | op1 .&. 0x57 == 0x51 -> hint Pldw
             | op1 .&. 0x57 == 0x55 -> hint Pld
             | op1 == 0x57, not (ones 19 12 && zeros 11 8) -> unpredictable
             | op1 == 0x57 -> case op2 of
                 1 -> fixed (ones 3 0) (mk Clrex [])
                 4 -> mk Dsb [Txt (barrier (f 3 0))]
                 5 -> mk Dmb [Txt (barrier (f 3 0))]
                 6 -> mk Isb [Txt (if f 3 0 == 15 then "sy" else '#' : hexS (toInteger (f 3 0)))]
                 _ -> undef
             | otherwise -> undef

    cps =
      let flags = concat [ c | (i, c) <- [(8, "a"), (7, "i"), (6, "f")], t i ]
          m = [ ImmH (toInteger (f 4 0)) | t 17 ]
      in if not (zeros 15 9) || t 5 || (not (t 17) && f 4 0 /= 0) then unpredictable else case f 19 18 of
           2 | flags /= "" -> mk Cpsie (Txt flags : m)
           3 | flags /= "" -> mk Cpsid (Txt flags : m)
           0 | t 17, flags == "" -> mk Cps m
           _ -> undef

barrier :: Int -> String
barrier o = case o of
  15 -> "sy"; 14 -> "st"; 11 -> "ish"; 10 -> "ishst"; 7 -> "nsh"; 6 -> "nshst"
  3 -> "osh"; 2 -> "oshst"; _ -> '#' : hexS (toInteger o)

-- | The field mask of an MSR, as LLVM prints it.
msrMask :: Bool -> Int -> String
msrMask spsr mask
  | not spsr, mask `elem` [4, 8, 12] = "APSR_" ++ (case mask of { 4 -> "g"; 8 -> "nzcvq"; _ -> "nzcvqg" })
  | otherwise = (if spsr then "SPSR" else "CPSR") ++ (if mask == 0 then "" else '_' : concat [ c | (i, c) <- [(3, "f"), (2, "s"), (1, "x"), (0, "c")], testBit mask i ])
