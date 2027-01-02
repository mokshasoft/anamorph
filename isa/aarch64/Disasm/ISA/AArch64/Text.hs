-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64's instructions as text: LLVM's, so that a listing can be compared
-- with llvm-objdump's, with the aliases it prefers (@cmp@, @mov@, @lsl@, ...).
-- Made from the decoded instruction; nothing reads it back.
module Disasm.ISA.AArch64.Text
  ( render
  , text
  , nameX
  , nameW
  , sysRegName
  , hex
  , targetOf
  ) where

import           Data.Bits ((.&.), xor)
import           Data.Char (toLower)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Word (Word64)
import           Disasm.ISA.AArch64.Insn
  ( Access(Load, LoadS, Store)
  , AddSub(OAdd, OSub)
  , At(Index, Post, Pre, Scaled, Unpriv, Unscaled)
  , BarrierK(Clrex, Dmb, Dsb, Isb)
  , Cond(CAl, CNv)
  , Dp1K(RevAll)
  , Dp2K(Asrv, Lslv, Lsrv, Rorv, Sdiv, Udiv)
  , ExtK(Sxtx, Uxtw, Uxtx)
  , FieldK(Bfm, Sbfm, Ubfm)
  , Insn
        ( AddSubCarry, AddSubExt, AddSubImm, AddSubShift, Adr, Adrp, Barrier, BCond, BImm,
          Bitfield, BlImm, Blr, Br, CmpBranch, CondCmp, CondSel, Crc32, Dp1, Dp2, Drps, Eret, Exc,
          Extract, Hint, Ldst, LoadAcq, LoadEx, LoadExPair, LoadLit, LogImm, LogShift, MoveWide,
          Mrs, Msr, MsrImm, MulAdd, MulAddLong, MulHigh, Pair, Prfm, PrfmLit, RetTo, StoreEx,
          StoreExPair, StoreRel, Sys, TestBranch, Udf )
  , LitK(LitSw, LitW, LitX)
  , LogK(OAnd, OAnds, OEor, OOrr)
  , PairAt(PairNt, PairPost, PairPre)
  , PairK(LdpSw, LdpW, LdpX, StpW, StpX)
  , Rn(SP, X30, ZR)
  , Second(ByImm, ByReg)
  , SelK(Csinc, Csinv, Csneg)
  , Sf(S32, S64)
  , ShiftK(Lsl)
  , Size(SzB, SzH, SzW, SzX)
  , WideK(MovN, MovZ)
  , bitsOfSf
  , bytesOf
  , negated
  )
import           Disasm.ISA.AArch64.SysReg (sysOps, sysRegs)
import           Numeric (readHex, showHex)

-- | As one line.
render :: Word64 -> Insn -> String
render a i = case text a i of
  (m, []) -> m
  (m, os) -> m ++ " " ++ intercalate ", " os

nameX, nameW :: Rn -> String
nameX SP = "sp"
nameX ZR = "xzr"
nameX r  = map toLower (show r)
nameW SP = "wsp"
nameW ZR = "wzr"
nameW r  = 'w' : drop 1 (show r)

-- | A register of an operation's size, and of a loaded value's.
nameR :: Sf -> Rn -> String
nameR S32 = nameW
nameR S64 = nameX

nameSz :: Size -> Rn -> String
nameSz SzX = nameX
nameSz _   = nameW

hex :: Integer -> String
hex n = (if n < 0 then "-0x" else "0x") ++ showHex (abs n) ""

imm, dec, imm0 :: Integer -> String
imm n = '#' : hex n
dec n = '#' : show n
-- (the exceptions' numbers have a 0 without the 0x)
imm0 n = if n == 0 then "#0" else imm n

low :: Show a => a -> String
low = map toLower . show

condName :: Cond -> String
condName c = case drop 1 (low c) of
  "cs" -> "hs"
  "cc" -> "lo"
  n    -> n

-- | Where the instruction at an address leads to, or what it reads the
-- address of or the constant at: the distance added, adrp's to the page.
targetOf :: Word64 -> Insn -> Maybe Word64
targetOf a i = case i of
  Adr _ d             -> Just (a + fromInteger d)
  Adrp _ d            -> Just (a - a `mod` 4096 + fromInteger d)
  BCond _ d           -> Just (a + fromInteger d)
  BImm d              -> Just (a + fromInteger d)
  BlImm d             -> Just (a + fromInteger d)
  CmpBranch _ _ _ d   -> Just (a + fromInteger d)
  TestBranch _ _ _ d  -> Just (a + fromInteger d)
  LoadLit _ _ d       -> Just (a + fromInteger d)
  PrfmLit _ d         -> Just (a + fromInteger d)
  _                   -> Nothing

-- | The mnemonic and the operands of the instruction at an address.
text :: Word64 -> Insn -> (String, [String])
text a i = case i of
  Udf n      -> ("udf", [imm n])
  Adr d _    -> ("adr", [nameX d, there])
  Adrp d _   -> ("adrp", [nameX d, there])

  AddSubImm sf OAdd False d n 0 False | d == SP || n == SP -> ("mov", [nameR sf d, nameR sf n])
  AddSubImm sf op f d n v sh ->
    addSub sf op f d ([nameR sf n, imm v] ++ [ "lsl #12" | sh ])
  LogImm sf OAnds ZR n m -> ("tst", [nameR sf n, imm m])
  LogImm sf OOrr d ZR m | not (anyWide sf m) -> ("mov", [nameR sf d, imm (signedAt sf m)])
  LogImm sf k d n m -> (logName k False, [nameR sf d, nameR sf n, imm m])
  MoveWide sf MovZ d v sh | v /= 0 || sh == 0 -> ("mov", [nameR sf d, imm (signedAt sf (v * 2 ^ sh))])
  MoveWide sf MovN d v sh | v /= 0 || sh == 0, let m = ones sf `xor` (v * 2 ^ sh), not (wide sf m) ->
    ("mov", [nameR sf d, imm (signedAt sf m)])
  MoveWide sf k d v sh -> (low k, [nameR sf d, imm v] ++ [ "lsl " ++ dec sh | sh /= 0 ])
  Bitfield sf k d n r s -> bitfield sf k d n r s
  Extract sf d n m lsb
    | n == m    -> ("ror", [nameR sf d, nameR sf n, imm lsb])
    | otherwise -> ("extr", [nameR sf d, nameR sf n, nameR sf m, imm lsb])

  LogShift sf OOrr False d ZR m Lsl 0 -> ("mov", [nameR sf d, nameR sf m])
  LogShift sf OOrr True d ZR m k s -> ("mvn", nameR sf d : shifted sf m k s)
  LogShift sf OAnds False ZR n m k s -> ("tst", nameR sf n : shifted sf m k s)
  LogShift sf op inv d n m k s -> (logName op inv, nameR sf d : nameR sf n : shifted sf m k s)
  AddSubShift sf OSub f d ZR m k s | not (f && d == ZR) -> (if f then "negs" else "neg", nameR sf d : shifted sf m k s)
  AddSubShift sf op f d n m k s -> addSub sf op f d (nameR sf n : shifted sf m k s)
  AddSubExt sf op f d n m k s -> addSub sf op f d (nameR sf n : extended sf (SP `elem` [d, n]) m k s)
  AddSubCarry sf OSub f d ZR m -> (if f then "ngcs" else "ngc", [nameR sf d, nameR sf m])
  AddSubCarry sf op f d n m -> ((if op == OAdd then "adc" else "sbc") ++ [ 's' | f ], map (nameR sf) [d, n, m])
  CondCmp sf op n o nzcv c ->
    (if op == OAdd then "ccmn" else "ccmp", [nameR sf n, case o of { ByReg m -> nameR sf m; ByImm v -> imm v }, imm nzcv, condName c])
  CondSel sf k d n m c -> condSel sf k d n m c
  Dp2 sf k d n m -> (dp2Name k, map (nameR sf) [d, n, m])
  Crc32 c sz d n m -> ("crc32" ++ [ 'c' | c ] ++ case sz of { SzB -> "b"; SzH -> "h"; SzW -> "w"; SzX -> "x" }
                      , [nameW d, nameW n, nameSz sz m])
  Dp1 sf k d n -> (if k == RevAll then "rev" else low k, [nameR sf d, nameR sf n])
  MulAdd sf op d n m ZR -> (if op == OAdd then "mul" else "mneg", map (nameR sf) [d, n, m])
  MulAdd sf op d n m r -> (if op == OAdd then "madd" else "msub", map (nameR sf) [d, n, m, r])
  MulAddLong s op d n m ZR -> (su s ++ (if op == OAdd then "mull" else "mnegl"), [nameX d, nameW n, nameW m])
  MulAddLong s op d n m r -> (su s ++ (if op == OAdd then "maddl" else "msubl"), [nameX d, nameW n, nameW m, nameX r])
  MulHigh s d n m -> (su s ++ "mulh", map nameX [d, n, m])

  BCond c _  -> ("b." ++ condName c, [there])
  BImm _     -> ("b", [there])
  BlImm _    -> ("bl", [there])
  CmpBranch sf nz t _ -> (if nz then "cbnz" else "cbz", [nameR sf t, there])
  TestBranch nz t b _ -> (if nz then "tbnz" else "tbz", [nameR (if b >= 32 then S64 else S32) t, imm b, there])
  Br n       -> ("br", [nameX n])
  Blr n      -> ("blr", [nameX n])
  RetTo X30  -> ("ret", [])
  RetTo n    -> ("ret", [nameX n])
  Eret       -> ("eret", [])
  Drps       -> ("drps", [])

  Exc k n | take 4 (low k) == "dcps" -> (low k, [ imm n | n /= 0 ])
          | otherwise -> (low k, [imm0 n])
  Hint n     -> hint n
  Barrier k c -> barrier k c
  MsrImm op1 op2 c -> case lookup (op1, op2) pstates of
    Just p  -> ("msr", [p, imm c])
    Nothing -> ("msr", ["S0_" ++ show op1 ++ "_C4_C" ++ show c ++ "_" ++ show op2, "xzr"])
  Sys False op1 n m op2 t
    | Just (o, named) <- M.lookup (packed op1 n m op2) opNames, hasReg named || t == ZR -> (o, map toLower named : [ nameX t | hasReg named ])
    | otherwise -> ("sys", [imm op1, 'c' : show n, 'c' : show m, imm op2] ++ [ nameX t | t /= ZR ])
  Sys True op1 n m op2 t -> ("sysl", [nameX t, imm op1, 'c' : show n, 'c' : show m, imm op2])
  Mrs t r    -> ("mrs", [nameX t, sysRegName False r])
  Msr r t    -> ("msr", [sysRegName True r, nameX t])

  Ldst k t n at -> (access k at, [case k of { Load s -> nameSz s t; Store s -> nameSz s t; LoadS _ sf -> nameR sf t }, address (sizeOf k) n at])
  Prfm op n at -> (case at of { Unscaled _ -> "prfum"; _ -> "prfm" }, [prefetch op, address SzX n at])
  LoadLit k t _ -> case k of
    LitW  -> ("ldr", [nameW t, there])
    LitX  -> ("ldr", [nameX t, there])
    LitSw -> ("ldrsw", [nameX t, there])
  PrfmLit op _ -> ("prfm", [prefetch op, there])
  Pair k t t2 n off at ->
    let (m, name) = case k of
          LdpW  -> ("ldp", nameW)
          LdpX  -> ("ldp", nameX)
          LdpSw -> ("ldpsw", nameX)
          StpW  -> ("stp", nameW)
          StpX  -> ("stp", nameX)
    in (if at == PairNt then take 2 m ++ "np" else m, [name t, name t2, case at of
          PairPost -> address SzX n (Post off)
          PairPre  -> address SzX n (Pre off)
          _        -> address SzX n (Scaled off)])
  LoadAcq s t n  -> ("ldar" ++ part s, [nameSz s t, base n])
  StoreRel s t n -> ("stlr" ++ part s, [nameSz s t, base n])
  LoadEx q s t n -> ((if q then "ldaxr" else "ldxr") ++ part s, [nameSz s t, base n])
  StoreEx q s st t n -> ((if q then "stlxr" else "stxr") ++ part s, [nameW st, nameSz s t, base n])
  LoadExPair q sf t t2 n -> (if q then "ldaxp" else "ldxp", [nameR sf t, nameR sf t2, base n])
  StoreExPair q sf st t t2 n -> (if q then "stlxp" else "stxp", [nameW st, nameR sf t, nameR sf t2, base n])
  where
    there = maybe "" (hex . toInteger) (targetOf a i)
    su s = if s then "s" else "u"
    base n = "[" ++ nameX n ++ "]"

-- | add and sub; with the flags alone, cmn and cmp.
addSub :: Sf -> AddSub -> Bool -> Rn -> [String] -> (String, [String])
addSub sf op f d os
  | f, d == ZR = (if op == OAdd then "cmn" else "cmp", os)
  | otherwise  = ((if op == OAdd then "add" else "sub") ++ [ 's' | f ], nameR sf d : os)

logName :: LogK -> Bool -> String
logName k inv = case (k, inv) of
  (OAnd, False)  -> "and"
  (OOrr, False)  -> "orr"
  (OEor, False)  -> "eor"
  (OAnds, False) -> "ands"
  (OAnd, True)   -> "bic"
  (OOrr, True)   -> "orn"
  (OEor, True)   -> "eon"
  (OAnds, True)  -> "bics"

dp2Name :: Dp2K -> String
dp2Name k = case k of
  Udiv -> "udiv"
  Sdiv -> "sdiv"
  Lslv -> "lsl"
  Lsrv -> "lsr"
  Asrv -> "asr"
  Rorv -> "ror"

shifted :: Sf -> Rn -> ShiftK -> Integer -> [String]
shifted sf m k s = nameR sf m : [ low k ++ " " ++ dec s | not (k == Lsl && s == 0) ]

-- | An extended register. Beside the stack pointer, the extension that
-- does nothing is called a shift.
extended :: Sf -> Bool -> Rn -> ExtK -> Integer -> [String]
extended sf beside m k s
  | beside, k == (if sf == S64 then Uxtx else Uxtw) = reg : [ "lsl " ++ dec s | s /= 0 ]
  | otherwise = [reg, low k ++ (if s == 0 then "" else ' ' : dec s)]
  where reg = if sf == S64 && k `elem` [Uxtx, Sxtx] then nameX m else nameW m

bitfield :: Sf -> FieldK -> Rn -> Rn -> Integer -> Integer -> (String, [String])
bitfield sf k d n r s = case k of
  Bfm | s < r     -> ("bfi", [rd, rn, dec ((w - r) `mod` w), dec (s + 1)])
      | otherwise -> ("bfxil", [rd, rn, dec r, dec (s - r + 1)])
  _ | r == 0, s == 7, signed || sf == S32  -> (x ++ "xtb", [rd, nameW n])
    | r == 0, s == 15, signed || sf == S32 -> (x ++ "xth", [rd, nameW n])
    | r == 0, s == 31, signed, sf == S64   -> ("sxtw", [rd, nameW n])
    | k == Ubfm, s + 1 == r                -> ("lsl", [rd, rn, dec (w - 1 - s)])
    | s == w - 1                           -> (if signed then "asr" else "lsr", [rd, rn, dec r])
    | s < r                                -> (x ++ "bfiz", [rd, rn, dec (w - r), dec (s + 1)])
    | otherwise                            -> (x ++ "bfx", [rd, rn, dec r, dec (s - r + 1)])
  where
    signed = k == Sbfm
    x = if signed then "s" else "u"
    w = bitsOfSf sf
    rd = nameR sf d
    rn = nameR sf n

condSel :: Sf -> SelK -> Rn -> Rn -> Rn -> Cond -> (String, [String])
condSel sf k d n m c = case k of
  Csinc | always        -> plain
        | n == m, n == ZR -> ("cset", [rd, not'])
        | n == m        -> ("cinc", [rd, nameR sf n, not'])
  Csinv | always        -> plain
        | n == m, n == ZR -> ("csetm", [rd, not'])
        | n == m        -> ("cinv", [rd, nameR sf n, not'])
  Csneg | not always, n == m -> ("cneg", [rd, nameR sf n, not'])
  _ -> plain
  where
    always = c `elem` [CAl, CNv]
    rd = nameR sf d
    not' = condName (negated c)
    plain = (low k, [rd, nameR sf n, nameR sf m, condName c])

-- | Is it a constant one movz can make, or one movz or movn? (Then an orr of
-- it is not called mov.)
wide, anyWide :: Sf -> Integer -> Bool
wide sf v = or [ v .&. (ones sf - 0xFFFF * 2 ^ k) == 0 | k <- [0, 16 .. bitsOfSf sf - 16] ]
anyWide sf v = wide sf v || wide sf (ones sf `xor` v)

ones :: Sf -> Integer
ones sf = 2 ^ bitsOfSf sf - 1

signedAt :: Sf -> Integer -> Integer
signedAt sf v = if v >= 2 ^ (bitsOfSf sf - 1) then v - 2 ^ bitsOfSf sf else v

-- ---------------------------------------------------------------------------
-- Loads and stores

sizeOf :: Access -> Size
sizeOf k = case k of
  Load s    -> s
  LoadS s _ -> s
  Store s   -> s

part :: Size -> String
part s = case s of
  SzB -> "b"
  SzH -> "h"
  _   -> ""

access :: Access -> At -> String
access k at = case k of
  Load s    -> "ld" ++ u ++ part s
  Store s   -> "st" ++ u ++ part s
  LoadS s _ -> "ld" ++ u ++ "s" ++ (if s == SzW then "w" else part s)
  where
    u = case at of
      Unscaled _ -> "ur"
      Unpriv _   -> "tr"
      _          -> "r"

-- | An address, for an access of this size.
address :: Size -> Rn -> At -> String
address s n at = case at of
  Scaled v   -> off v
  Unscaled v -> off v
  Unpriv v   -> off v
  Post v     -> "[" ++ nameX n ++ "], " ++ imm v
  Pre v      -> "[" ++ nameX n ++ ", " ++ imm v ++ "]!"
  Index m k sc ->
    let amount = [ dec (log2 (bytesOf s)) | sc ]
        x = k `elem` [Uxtx, Sxtx]
        how = if k == Uxtx then [ unwords ("lsl" : amount) | sc ] else [unwords (low k : amount)]
    in "[" ++ intercalate ", " ([nameX n, if x then nameX m else nameW m] ++ how) ++ "]"
  where
    off v = if v == 0 then "[" ++ nameX n ++ "]" else "[" ++ nameX n ++ ", " ++ imm v ++ "]"
    log2 b = toInteger (length (takeWhile (< b) (iterate (* 2) 1)))

prefetch :: Integer -> String
prefetch op = case (lookup (op `div` 8) kinds, op `div` 2 `mod` 4) of
  (Just k, l) -> k ++ (if l == 3 then "slc" else 'l' : show (l + 1)) ++ (if odd op then "strm" else "keep")
  _           -> imm op
  where kinds = [(0, "pld"), (1, "pli"), (2, "pst")]

-- ---------------------------------------------------------------------------
-- The system

-- | The hints that have names, those of later versions too: they are
-- hints here.
hint :: Integer -> (String, [String])
hint n = case lookup n names of
  Just m | (k, _ : o) <- break (== ' ') m -> (k, [o])
         | otherwise -> (m, [])
  Nothing -> ("hint", [imm n])
  where
    names =
      [ (0, "nop"), (1, "yield"), (2, "wfe"), (3, "wfi"), (4, "sev"), (5, "sevl"), (6, "dgh"), (7, "xpaclri")
      , (8, "pacia1716"), (10, "pacib1716"), (12, "autia1716"), (14, "autib1716"), (16, "esb"), (17, "psb csync")
      , (18, "tsb csync"), (19, "gcsb dsync"), (20, "csdb"), (22, "clrbhb"), (24, "paciaz"), (25, "paciasp")
      , (26, "pacibz"), (27, "pacibsp"), (28, "autiaz"), (29, "autiasp"), (30, "autibz"), (31, "autibsp")
      , (32, "bti"), (34, "bti c"), (36, "bti j"), (38, "bti jc"), (39, "pacm"), (40, "chkfeat x16") ]

barrier :: BarrierK -> Integer -> (String, [String])
barrier k c = case k of
  Clrex -> ("clrex", [ imm c | c /= 15 ])
  Isb   -> ("isb", [ dec c | c /= 15 ])
  Dsb | c == 0  -> ("ssbb", [])
      | c == 4  -> ("pssbb", [])
      | c == 12 -> ("dfb", [])
  Dsb   -> ("dsb", [domain])
  Dmb   -> ("dmb", [domain])
  where
    domain = case (c `div` 4, c `mod` 4) of
      (_, 0) -> dec c
      (3, 3) -> "sy"
      (3, t) -> if t == 1 then "ld" else "st"
      (d, t) -> (if d == 0 then "osh" else if d == 1 then "nsh" else "ish") ++ (if t == 3 then "" else if t == 1 then "ld" else "st")

-- | The fields of the processor state that MSR can set to a constant, by op1
-- and op2.
pstates :: [((Integer, Integer), String)]
pstates =
  [ ((0, 3), "UAO"), ((0, 4), "PAN"), ((0, 5), "SPSel"), ((3, 1), "SSBS"), ((3, 2), "DIT"), ((3, 4), "TCO")
  , ((3, 6), "DAIFSet"), ((3, 7), "DAIFClr") ]

packed :: Integer -> Integer -> Integer -> Integer -> Integer
packed op1 n m op2 = ((op1 * 16 + n) * 16 + m) * 8 + op2

-- | A system instruction's name, and that of what it does.
opNames :: M.Map Integer (String, String)
opNames = M.fromList [ (k - 0x4000, (map toLower o, drop 1 n)) | (w, k) <- entries sysOps, let (o, n) = break (== '/') w ]

-- | Whether it takes an address (or a set and way), in a register.
hasReg :: String -> Bool
hasReg n = not (any (\p -> take (length p) n == p) ["ALL", "VMALL", "PAALL", "IALLU"])

-- | A system register, by op0:op1:CRn:CRm:op2, as one that is written or read:
-- the two can have different names.
sysRegName :: Bool -> Integer -> String
sysRegName written r = case M.lookup (written, r) regNames of
  Just n  -> n
  Nothing -> intercalate "_" ["S" ++ show (r `div` 2 ^ (14 :: Int)), show (field 11 8), 'C' : show (field 7 16), 'C' : show (field 3 16), show (field 0 8)]
  where field k n = r `div` 2 ^ (k :: Int) `mod` n

regNames :: M.Map (Bool, Integer) String
regNames = M.fromList (concat [ [ ((w, k), n) | w <- way ] | (e, k) <- entries sysRegs, let (n, d) = break (== '/') e
                              , let way = case d of { "/R" -> [False]; "/W" -> [True]; _ -> [False, True] } ])

entries :: String -> [(String, Integer)]
entries t = [ (n, k) | w <- words t, (n, _ : h) <- [break (== ':') w], (k, "") : _ <- [readHex h] ]
