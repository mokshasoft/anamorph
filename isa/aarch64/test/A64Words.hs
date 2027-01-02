-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The instructions of A64, as the test against the CPU makes them.
--
-- A table of its own, written from the manual's diagrams (Arm ARM, C4.1)
-- and not from the decoder's: a mistake in that one is not repeated here.
-- The CPU checks it: it refuses no word a row makes, but for the vectors'
-- ("CpuA64"). Each row but of those is one encoding of Arm's own list
-- (AARCHMRS 2026-12), and of the integer ones of ARMv8.0-A none is left
-- out but what calls the system or is the system's (SVC, HVC, SMC, BRK,
-- HLT, DCPS, DRPS, ERET, UDF, SYS, MSR of a constant).
--
-- A row is a diagram, the highest bit first: 0 and 1 are fixed, letters
-- are fields.
--
-- >  d n m a t u s   general registers, 31 is the zero register
-- >  D N             general registers, 31 is the stack pointer
-- >  F G H J         SIMD and floating point registers
-- >  others          constants: i k o c z q
module A64Words
  ( Row(Row, rName, rKind, rPattern, rOk, rAim)
  , Kind(Crc, Exclusive, Float, Int, System, Vector)
  , Aim(Base, Free, Near, Through)
  , rows
  , fieldsOf
  , field
  , setField
  , fixedOf
  , isReg
  , isVec
  ) where

import           Data.Bits ((.&.), (.|.), complement, shiftL, shiftR, testBit)
import           Data.List (group)
import           Data.Word (Word32)

data Row = Row
  { rName    :: String
  , rKind    :: Kind
  , rPattern :: String
  , rOk      :: Word32 -> Bool
      -- ^ neither unallocated nor CONSTRAINED UNPREDICTABLE, and it comes
      --   back (no jump to itself, no waiting for an interrupt)
  , rAim     :: Aim
  }

data Kind = Int | Exclusive | Crc | System | Float | Vector
  deriving (Eq, Show, Enum, Bounded)

-- | What the state has to hold for the instruction to come back.
data Aim
  = Free                                  -- ^ nothing
  | Base (Word32 -> Offset)               -- ^ an address in the data area: N, and this
  | Near                                  -- ^ a constant near the code (@i@ is imm19)
  | Through                               -- ^ a jump to n

-- | What is added to the base: a constant, or the register m, extended and
-- shifted.
type Offset = (Integer, Maybe (Integer -> Integer))

-- ---------------------------------------------------------------------------
-- Fields

-- | The fields, each its letter, lowest bit and length.
fieldsOf :: Row -> [(Char, Int, Int)]
fieldsOf r = go 32 (group (rPattern r))
  where
    go _ [] = []
    go top (g : gs) =
      let len = length g; lo = top - len
      in [ (c, lo, len) | c <- take 1 g, c `notElem` "01" ] ++ go lo gs

-- | A field's value (0 if there is none such).
field :: Row -> Char -> Word32 -> Integer
field r c w = case [ (lo, len) | (c', lo, len) <- fieldsOf r, c' == c ] of
  (lo, len) : _ -> toInteger ((w `shiftR` lo) .&. (1 `shiftL` len - 1))
  [] -> 0

setField :: (Char, Int, Int) -> Integer -> Word32 -> Word32
setField (_, lo, len) v w =
  let m = (1 `shiftL` len - 1) :: Word32
  in (w .&. complement (m `shiftL` lo)) .|. ((fromInteger v .&. m) `shiftL` lo)

-- | The fixed bits: where, and their value.
fixedOf :: Row -> (Word32, Word32)
fixedOf r = (foldl (\a c -> a * 2 + (if c `elem` "01" then 1 else 0)) 0 (rPattern r), foldl (\a c -> a * 2 + (if c == '1' then 1 else 0)) 0 (rPattern r))

isReg, isVec :: Char -> Bool
isReg = (`elem` "dnmatusDN")
isVec = (`elem` "FGHJ")

-- ---------------------------------------------------------------------------
-- The table

rows :: [Row]
rows = concat [immediates, branches, hints, registers, accesses, exclusives, system, floats, floatAccesses, vectors]

-- | A row whose every word is an instruction.
plain :: Kind -> String -> String -> Row
plain k n p = Row n k p (const True) Free

-- | One whose words are instructions if this holds of the fields.
when' :: ((Char -> Integer) -> Bool) -> Row -> Row
when' f r = r { rOk = \w -> rOk r w && f (\c -> field r c w) }

-- | The two widths: the bit sf, and the letter in the name.
widths :: [(String, String)]
widths = [("0", " w"), ("1", " x")]

-- | For a 32-bit operation, a count below 32.
count :: String -> Char -> Row -> Row
count sf c r = if sf == "0" then when' (\f -> f c < 32) r else r

immediates :: [Row]
immediates =
  [ plain Int "adr" ("0kk10000" ++ i 19 ++ "ddddd"), plain Int "adrp" ("1kk10000" ++ i 19 ++ "ddddd") ] ++
  [ plain Int (n ++ " imm" ++ x) (sf ++ op ++ "100010k" ++ i 12 ++ "NNNNN" ++ d)
  | (sf, x) <- widths, (n, op, d) <- [("add", "00", "DDDDD"), ("adds", "01", "ddddd"), ("sub", "10", "DDDDD"), ("subs", "11", "ddddd")] ] ++
  [ when' (\f -> bitmask (f 'k') (f 'i')) (plain Int (n ++ " imm" ++ x) (sf ++ op ++ "100100" ++ (if sf == "1" then "k" else "0") ++ "zzzzzziiiiii" ++ "nnnnn" ++ d))
  | (sf, x) <- widths, (n, op, d) <- [("and", "00", "DDDDD"), ("orr", "01", "DDDDD"), ("eor", "10", "DDDDD"), ("ands", "11", "ddddd")] ] ++
  [ plain Int (n ++ x) (sf ++ op ++ "100101" ++ (if sf == "1" then "kk" else "0k") ++ i 16 ++ "ddddd")
  | (sf, x) <- widths, (n, op) <- [("movn", "00"), ("movz", "10"), ("movk", "11")] ] ++
  [ count sf 'k' (count sf 'i' (plain Int (n ++ x) (sf ++ op ++ "100110" ++ sf ++ "kkkkkkiiiiii" ++ "nnnnnddddd")))
  | (sf, x) <- widths, (n, op) <- [("sbfm", "00"), ("bfm", "01"), ("ubfm", "10")] ] ++
  [ count sf 'i' (plain Int ("extr" ++ x) (sf ++ "00100111" ++ sf ++ "0mmmmmiiiiiinnnnnddddd")) | (sf, x) <- widths ]

i :: Int -> String
i n = replicate n 'i'

-- | A bitmask constant (DecodeBitMasks): elements of 2 to 64 bits, each a
-- run of ones that is not the whole element.
bitmask :: Integer -> Integer -> Bool
bitmask n imms = case [ b | b <- [6, 5 .. 1 :: Int], testBit (n * 64 + (63 - imms)) b ] of
  b : _ -> imms `mod` (2 ^ b) /= 2 ^ b - 1
  [] -> False

branches :: [Row]
branches = map (when' ((/= 0) . ($ 'i')))
  ([ plain Int "b" ("000101" ++ i 26), plain Int "bl" ("100101" ++ i 26), plain Int "b.cond" ("01010100" ++ i 19 ++ "0cccc") ] ++
   [ plain Int (n ++ x) (sf ++ "011010" ++ op ++ i 19 ++ "ttttt") | (sf, x) <- widths, (n, op) <- [("cbz", "0"), ("cbnz", "1")] ] ++
   [ plain Int n ("k011011" ++ op ++ "zzzzz" ++ i 14 ++ "ttttt") | (n, op) <- [("tbz", "0"), ("tbnz", "1")] ]) ++
  [ (plain Int n ("1101011" ++ op ++ "11111000000nnnnn00000")) { rAim = Through }
  | (n, op) <- [("br", "0000"), ("blr", "0001"), ("ret", "0010")] ]

hints :: [Row]
hints =
    -- (WFE and WFI wait)
  [ when' (\f -> f 'k' /= 0 || f 'o' `notElem` [2, 3]) (plain Int "hint" "11010101000000110010kkkkooo11111") ] ++
  [ plain Int n ("11010101000000110011kkkk" ++ op ++ "11111") | (n, op) <- [("clrex", "010"), ("dsb", "100"), ("dmb", "101"), ("isb", "110")] ]

registers :: [Row]
registers =
  [ plain Int (n ++ x) (sf ++ "0011010110mmmmm" ++ op ++ "nnnnnddddd")
  | (sf, x) <- widths, (n, op) <- [("udiv", "000010"), ("sdiv", "000011"), ("lslv", "001000"), ("lsrv", "001001"), ("asrv", "001010"), ("rorv", "001011")] ] ++
  [ plain Crc n (sf ++ "0011010110mmmmm010" ++ c ++ sz ++ "nnnnnddddd")
  | (c, n0) <- [("0", "crc32"), ("1", "crc32c")], (sf, sz, l) <- [("0", "00", "b"), ("0", "01", "h"), ("0", "10", "w"), ("1", "11", "x")], let n = n0 ++ l ] ++
  [ plain Int (n ++ x) (sf ++ "101101011000000" ++ op ++ "nnnnnddddd")
  | (sf, x) <- widths, (n, op) <- [("rbit", "000000"), ("rev16", "000001"), ("rev32", "000010"), ("clz", "000100"), ("cls", "000101")] ] ++
  [ plain Int "rev x" "1101101011000000000011nnnnnddddd" ] ++
  [ count sf 'i' (plain Int (n ++ x) (sf ++ op ++ "01010kk" ++ neg ++ "mmmmmiiiiiinnnnnddddd"))
  | (sf, x) <- widths, (n, op, neg) <- [ ("and", "00", "0"), ("bic", "00", "1"), ("orr", "01", "0"), ("orn", "01", "1")
                                       , ("eor", "10", "0"), ("eon", "10", "1"), ("ands", "11", "0"), ("bics", "11", "1")] ] ++
  [ when' (\f -> f 'k' < 3) (count sf 'i' (plain Int (n ++ x) (sf ++ op ++ "01011kk0mmmmmiiiiiinnnnnddddd")))
  | (sf, x) <- widths, (n, op) <- addSub ] ++
  [ when' (\f -> f 'i' < 5) (plain Int (n ++ " ext" ++ x) (sf ++ op ++ "01011001mmmmmoooiiiNNNNN" ++ (if take 1 (drop 1 op) == "1" then "ddddd" else "DDDDD")))
  | (sf, x) <- widths, (n, op) <- addSub ] ++
  [ plain Int (n ++ x) (sf ++ op ++ "11010000mmmmm000000nnnnnddddd")
  | (sf, x) <- widths, (n, op) <- [("adc", "00"), ("adcs", "01"), ("sbc", "10"), ("sbcs", "11")] ] ++
  [ plain Int (n ++ r ++ x) (sf ++ op ++ "111010010" ++ m ++ "cccc" ++ b ++ "0nnnnn0kkkk")
  | (sf, x) <- widths, (n, op) <- [("ccmn", "0"), ("ccmp", "1")], (r, m, b) <- [("", "mmmmm", "0"), (" imm", "iiiii", "1")] ] ++
  [ plain Int (n ++ x) (sf ++ op ++ "011010100mmmmmcccc0" ++ op2 ++ "nnnnnddddd")
  | (sf, x) <- widths, (n, op, op2) <- [("csel", "0", "0"), ("csinc", "0", "1"), ("csinv", "1", "0"), ("csneg", "1", "1")] ] ++
  [ plain Int (n ++ x) (sf ++ "0011011000mmmmm" ++ o ++ "aaaaannnnnddddd") | (sf, x) <- widths, (n, o) <- [("madd", "0"), ("msub", "1")] ] ++
  [ plain Int n ("10011011" ++ op ++ "mmmmm" ++ o ++ a ++ "nnnnnddddd")
  | (n, op, o, a) <- [ ("smaddl", "001", "0", "aaaaa"), ("smsubl", "001", "1", "aaaaa"), ("umaddl", "101", "0", "aaaaa"), ("umsubl", "101", "1", "aaaaa")
                     , ("smulh", "010", "0", "11111"), ("umulh", "110", "0", "11111")] ]
  where addSub = [("add", "00"), ("adds", "01"), ("sub", "10"), ("subs", "11")]

-- ---------------------------------------------------------------------------
-- Loads and stores

-- | The name; size, V and opc; the bytes of the access.
type Access = (String, String, String, String, Integer)

general :: [Access]
general =
  [ ("strb", "00", "0", "00", 1), ("ldrb", "00", "0", "01", 1), ("ldrsb x", "00", "0", "10", 1), ("ldrsb w", "00", "0", "11", 1)
  , ("strh", "01", "0", "00", 2), ("ldrh", "01", "0", "01", 2), ("ldrsh x", "01", "0", "10", 2), ("ldrsh w", "01", "0", "11", 2)
  , ("str w", "10", "0", "00", 4), ("ldr w", "10", "0", "01", 4), ("ldrsw", "10", "0", "10", 4)
  , ("str x", "11", "0", "00", 8), ("ldr x", "11", "0", "01", 8) ]

vectorRegs :: [Access]
vectorRegs =
  [ (n ++ l, sz, "1", op ++ o, b) | (l, sz, op, b) <- [("b", "00", "0", 1), ("h", "01", "0", 2), ("s", "10", "0", 4), ("d", "11", "0", 8), ("q", "00", "1", 16)]
                                               , (n, o) <- [("str ", "0"), ("ldr ", "1")] ]

accesses, floatAccesses :: [Row]
accesses = concatMap (single Int "ttttt" True) general ++ concatMap (single Int "kkkkk" False) [("prfm", "11", "0", "10", 8)]
  ++ [ (plain Int n (op ++ "011000" ++ i 19 ++ t)) { rAim = Near }
     | (n, op, t) <- [("ldr literal w", "00", "ttttt"), ("ldr literal x", "01", "ttttt"), ("ldrsw literal", "10", "ttttt"), ("prfm literal", "11", "kkkkk")] ]
  ++ pairs Int "0" "ttttt" "uuuuu" [("stp w", "ldp w", "00", 4), ("stp x", "ldp x", "10", 8)]
  ++ concatMap (pair Int "0" "ttttt" "uuuuu" "ldpsw" "01" "1" 4) [("post", "001"), ("offset", "010"), ("pre", "011")]
floatAccesses = concatMap (single Float "FFFFF" False) vectorRegs
  ++ [ (plain Float n (op ++ "011100" ++ i 19 ++ "FFFFF")) { rAim = Near } | (n, op) <- [("ldr literal s", "00"), ("ldr literal d", "01"), ("ldr literal q", "10")] ]
  ++ pairs Float "1" "FFFFF" "GGGGG" [("stp s", "ldp s", "00", 4), ("stp d", "ldp d", "01", 8), ("stp q", "ldp q", "10", 16)]

-- | One register, each way of giving the address. (@gen@: it has the forms
-- for a program's rights.)
single :: Kind -> String -> Bool -> Access -> [Row]
single k t gen (n, sz, v, opc, b) =
  [ row " unscaled" (sz ++ "111" ++ v ++ "00" ++ opc ++ "0" ++ i 9 ++ "00NNNNN" ++ t) (\f -> (signed 9 (f 'i'), Nothing))
  , row "" (sz ++ "111" ++ v ++ "01" ++ opc ++ i 12 ++ "NNNNN" ++ t) (\f -> (f 'i' * b, Nothing))
  , when' (\f -> f 'o' `elem` [2, 3, 6, 7]) $
      row " register" (sz ++ "111" ++ v ++ "00" ++ opc ++ "1mmmmmoook10NNNNN" ++ t) (\f -> (0, Just (\m -> extend (f 'o') m * (if f 'k' == 1 then b else 1)))) ] ++
  [ row " unprivileged" (sz ++ "111" ++ v ++ "00" ++ opc ++ "0" ++ i 9 ++ "10NNNNN" ++ t) (\f -> (signed 9 (f 'i'), Nothing)) | gen ] ++
  (if k == Int && not gen then [] else
  [ apart (row " post" (sz ++ "111" ++ v ++ "00" ++ opc ++ "0" ++ i 9 ++ "01NNNNN" ++ t) (const (0, Nothing)))
  , apart (row " pre" (sz ++ "111" ++ v ++ "00" ++ opc ++ "0" ++ i 9 ++ "11NNNNN" ++ t) (\f -> (signed 9 (f 'i'), Nothing))) ])
  where row how p off = based (plain k (n ++ how) p) off

-- | A base written back is none of the registers loaded or stored
-- (CONSTRAINED UNPREDICTABLE), but for the stack pointer.
apart :: Row -> Row
apart r = when' (\f -> f 'N' == 31 || and [ f c /= f 'N' | (c, _, _) <- fieldsOf r, c `elem` "tu" ]) r

based :: Row -> ((Char -> Integer) -> Offset) -> Row
based r off = r { rAim = Base (\w -> off (\c -> field r c w)) }

pairs :: Kind -> String -> String -> String -> [(String, String, String, Integer)] -> [Row]
pairs k v t u sizes =
  [ r | (st, ld, opc, b) <- sizes, (n, l) <- [(st, "0"), (ld, "1")]
      , mode <- [("nontemporal", "000"), ("post", "001"), ("offset", "010"), ("pre", "011")], r <- pair k v t u n opc l b mode ]

pair :: Kind -> String -> String -> String -> String -> String -> String -> Integer -> (String, String) -> [Row]
pair k v t u n opc l b (how, mode) =
  [ (if how `elem` ["post", "pre"] then apart else id) $ when' (\f -> l == "0" || f (c t) /= f (c u)) $
      based (plain k (n ++ " " ++ how) (opc ++ "101" ++ v ++ mode ++ l ++ i 7 ++ u ++ "NNNNN" ++ t))
            (\f -> (if how == "post" then 0 else signed 7 (f 'i') * b, Nothing)) ]
  where c = foldr const ' '

signed :: Int -> Integer -> Integer
signed n x = if x >= 2 ^ (n - 1) then x - 2 ^ n else x

-- | An index register's value, extended (ExtendReg; what is added is taken
-- modulo 2^64).
extend :: Integer -> Integer -> Integer
extend o x = case o of
  2 -> x `mod` 2 ^ (32 :: Int)
  6 -> signed 32 (x `mod` 2 ^ (32 :: Int))
  _ -> x

exclusives :: [Row]
exclusives =
  [ alone (row n (sz ++ "0010000" ++ l ++ "0" ++ s ++ o ++ "11111NNNNNttttt"))
  | (sz, x) <- sizes, (n0, l, s, o) <- [("stxr", "0", "sssss", "0"), ("stlxr", "0", "sssss", "1"), ("ldxr", "1", "11111", "0"), ("ldaxr", "1", "11111", "1")], let n = n0 ++ x ] ++
  [ alone (when' (\f -> l == "0" || f 't' /= f 'u') (row (n ++ x) (sz ++ "0010000" ++ l ++ "1" ++ s ++ o ++ "uuuuuNNNNNttttt")))
  | (sz, x) <- drop 2 sizes, (n, l, s, o) <- [("stxp", "0", "sssss", "0"), ("stlxp", "0", "sssss", "1"), ("ldxp", "1", "11111", "0"), ("ldaxp", "1", "11111", "1")] ] ++
  [ row (n ++ x) (sz ++ "0010001" ++ l ++ "0111111" ++ "11111NNNNNttttt") | (sz, x) <- sizes, (n, l) <- [("stlr", "0"), ("ldar", "1")] ]
  where
    sizes = [("00", " b"), ("01", " h"), ("10", " w"), ("11", " x")]
    row n p = based (plain Exclusive n p) (const (0, Nothing))
    -- the status is no other register of the instruction
    alone r = if 's' `notElem` rPattern r then r
              else when' (\f -> and [ f 's' /= f c | (c, _, _) <- fieldsOf r, c `elem` "tu" || c == 'N' && f 'N' /= 31 ]) r

system :: [Row]
system = [ plain System n (p ++ "ttttt") | (n, p) <-
  [ ("mrs nzcv", "110101010011101101000010000"), ("msr nzcv", "110101010001101101000010000")
  , ("mrs fpcr", "110101010011101101000100000"), ("mrs fpsr", "110101010011101101000100001") ] ]

-- ---------------------------------------------------------------------------
-- Floating point and SIMD

-- | Single and double: ftype, and the letter in the name.
precisions :: [(String, String)]
precisions = [("00", " s"), ("01", " d")]

floats :: [Row]
floats =
  [ fp (n ++ x) ("00011110" ++ ty ++ "1HHHHH" ++ op ++ "10GGGGGFFFFF")
  | (ty, x) <- precisions, (n, op) <- [ ("fmul", "0000"), ("fdiv", "0001"), ("fadd", "0010"), ("fsub", "0011"), ("fmax", "0100"), ("fmin", "0101")
                                      , ("fmaxnm", "0110"), ("fminnm", "0111"), ("fnmul", "1000")] ] ++
  [ fp (n ++ x) ("00011110" ++ ty ++ "1" ++ op ++ "10000GGGGGFFFFF")
  | (ty, x) <- precisions, (n, op) <- [ ("fmov", "000000"), ("fabs", "000001"), ("fneg", "000010"), ("fsqrt", "000011"), ("frintn", "001000"), ("frintp", "001001")
                                      , ("frintm", "001010"), ("frintz", "001011"), ("frinta", "001100"), ("frintx", "001110"), ("frinti", "001111")] ] ++
  [ fp n ("00011110" ++ ty ++ "1" ++ op ++ "10000GGGGGFFFFF")
  | (n, ty, op) <- [("fcvt d s", "00", "000101"), ("fcvt h s", "00", "000111"), ("fcvt s d", "01", "000100"), ("fcvt h d", "01", "000111"), ("fcvt s h", "11", "000100"), ("fcvt d h", "11", "000101")] ] ++
  [ fp (n ++ x) ("00011110" ++ ty ++ "1" ++ h ++ "001000GGGGG" ++ op ++ "000")
  | (ty, x) <- precisions, (n, h, op) <- [("fcmp", "HHHHH", "00"), ("fcmp zero", "00000", "01"), ("fcmpe", "HHHHH", "10"), ("fcmpe zero", "00000", "11")] ] ++
  [ fp ("fmov imm" ++ x) ("00011110" ++ ty ++ "1iiiiiiii10000000FFFFF") | (ty, x) <- precisions ] ++
  [ fp (n ++ x) ("00011110" ++ ty ++ "1HHHHHcccc01GGGGG" ++ e ++ "kkkk") | (ty, x) <- precisions, (n, e) <- [("fccmp", "0"), ("fccmpe", "1")] ] ++
  [ fp ("fcsel" ++ x) ("00011110" ++ ty ++ "1HHHHHcccc11GGGGGFFFFF") | (ty, x) <- precisions ] ++
  [ fp (n ++ x) ("00011111" ++ ty ++ o1 ++ "HHHHH" ++ o0 ++ "JJJJJGGGGGFFFFF")
  | (ty, x) <- precisions, (n, o1, o0) <- [("fmadd", "0", "0"), ("fmsub", "0", "1"), ("fnmadd", "1", "0"), ("fnmsub", "1", "1")] ] ++
  [ fp (n ++ r ++ x) (sf ++ "0011110" ++ ty ++ "1" ++ op ++ "000000GGGGGddddd")
  | (sf, r) <- widths, (ty, x) <- precisions, (n, op) <- [ ("fcvtns", "00000"), ("fcvtnu", "00001"), ("fcvtps", "01000"), ("fcvtpu", "01001"), ("fcvtms", "10000")
                                                         , ("fcvtmu", "10001"), ("fcvtzs", "11000"), ("fcvtzu", "11001"), ("fcvtas", "00100"), ("fcvtau", "00101")] ] ++
  [ fp (n ++ x ++ r) (sf ++ "0011110" ++ ty ++ "1" ++ op ++ "000000nnnnnFFFFF")
  | (sf, r) <- widths, (ty, x) <- precisions, (n, op) <- [("scvtf", "00010"), ("ucvtf", "00011")] ] ++
  [ fp "fmov w s" "0001111000100110000000GGGGGddddd", fp "fmov s w" "0001111000100111000000nnnnnFFFFF"
  , fp "fmov x d" "1001111001100110000000GGGGGddddd", fp "fmov d x" "1001111001100111000000nnnnnFFFFF"
  , fp "fmov x v.d[1]" "1001111010101110000000GGGGGddddd", fp "fmov v.d[1] x" "1001111010101111000000nnnnnFFFFF" ] ++
  [ fixed sf (fp (n ++ " fixed" ++ r ++ x) (sf ++ "0011110" ++ ty ++ "0" ++ op ++ "iiiiii" ++ regs))
  | (sf, r) <- widths, (ty, x) <- precisions, (n, op, regs) <- [ ("scvtf", "00010", "nnnnnFFFFF"), ("ucvtf", "00011", "nnnnnFFFFF")
                                                              , ("fcvtzs", "11000", "GGGGGddddd"), ("fcvtzu", "11001", "GGGGGddddd")] ]
  where
    fp = plain Float
    fixed sf r = if sf == "0" then when' (\f -> f 'i' >= 32) r else r

-- | Vectors, by class, the operation a field: some of their words are
-- unallocated, and the CPU says which.
vectors :: [Row]
vectors =
  [ v "three same" "0qk01110zz1HHHHHooooo1GGGGGFFFFF", v "three different" "0qk01110zz1HHHHHoooo00GGGGGFFFFF"
  , v "two misc" "0qk01110zz10000ooooo10GGGGGFFFFF", v "across" "0qk01110zz11000ooooo10GGGGGFFFFF"
  , v "permute" "0q001110zz0HHHHH0ooo10GGGGGFFFFF", v "extract" "0q101110000HHHHH0iiii0GGGGGFFFFF"
  , v "table" "0q001110000HHHHH0iio00GGGGGFFFFF", v "constant" "0qk0111100000iiioooo01zzzzzFFFFF"
  , v "shift" "0qk011110iiiiiiiooooo1GGGGGFFFFF", v "by element" "0qk01111zzkHHHHHooook0GGGGGFFFFF"
  , v "dup element" "0q001110000iiiii000001GGGGGFFFFF", v "dup general" "0q001110000iiiii000011nnnnnFFFFF"
  , v "ins general" "01001110000iiiii000111nnnnnFFFFF", v "ins element" "01101110000iiiii0zzzz1GGGGGFFFFF"
  , v "smov" "0q001110000iiiii001011GGGGGddddd", v "umov" "0q001110000iiiii001111GGGGGddddd"
  , v "scalar three same" "01k11110zz1HHHHHooooo1GGGGGFFFFF", v "scalar three different" "01k11110zz1HHHHHoooo00GGGGGFFFFF"
  , v "scalar two misc" "01k11110zz10000ooooo10GGGGGFFFFF", v "scalar pairwise" "01k11110zz11000ooooo10GGGGGFFFFF"
  , v "scalar shift" "01k111110iiiiiiiooooo1GGGGGFFFFF", v "scalar by element" "01k11111zzkHHHHHooook0GGGGGFFFFF"
  , at (v "ld1 multiple" "0q00110001000000oooozzNNNNNFFFFF"), at (v "st1 multiple" "0q00110000000000oooozzNNNNNFFFFF")
  , at (v "ld1 multiple post" "0q001100110mmmmm0111zzNNNNNFFFFF"), at (v "st1 multiple post" "0q001100100mmmmm0111zzNNNNNFFFFF") ]
  where
    v = plain Vector
    at r = based r (const (0, Nothing))
