-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A small, CPU-agnostic intermediate representation that instructions
-- are lifted into. Shared by every ISA's semantics plugin, by the
-- (coming) control-flow and structuring passes, and by the C emitter.
--
-- Registers are kept as plain names (e.g. "ACC", "DP", "XAR2") so the IR
-- does not hard-code any one CPU's register file. Memory is an address
-- expression (in the ISA's address units) plus an access size in bits.
module Disasm.IR
  ( Expr(..)
  , BinOp(..)
  , UnOp(..)
  , Stmt(..)
  , Reads(..)
  , RegModel(..)
  , Views
  , views
  , viewRows
  , viewMach
  , unitsIn
  , atDevice
  , callChanges
  , callClobbers
  , keptNames
  , callPushes
  , linked
  , byLink
  , Control(..)
  , rmIO
  , isPair
  , pairSecond
  , usualArgs
  , rmOverlaps
  , rmParts
  , rmSplit
  , flatModel
  , MemSym(..)
  , Handler(..)
  , Device(..)
  , simplifyE
  , bitsOf
  , sext
  ) where

import qualified Anamorph.Flow.Model as AM
import           Data.Bits ((.&.), (.|.), shiftL, shiftR, xor)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust)
import           Data.Word (Word64)
import           Disasm.IR.Float (FpFun, FpOp, FpRel)
import           Disasm.IR.Typed
  ( Conv(Own, Std)
  , Reg(Reg)
  , Res
  , SomeReg(SomeReg)
  , SW(SW32)
  , resVar
  , someBits
  , someName
  )

data BinOp
  = Add | Sub | And | Or | Xor | Shl | Shr | Mul
  | Sar16 | Sar32                     -- arithmetic shift right of a 16/32-bit value
  | SDiv | UDiv                       -- signed / unsigned division (32-bit)
  | Sar64 | SDiv64 | SMod64           -- 64-bit signed shift / division / remainder
  | UMulHi64 | SMulHi64               -- high 64 bits of a 64x64-bit product
  | UMod | SMod                       -- unsigned / signed (C, truncating) remainder
  | LAnd | LOr                        -- short-circuit && / || (built by the decompiler)
  | Eq | Ne                           -- equality
  | Lt | Gt | Le | Ge                 -- signed comparison
  | ULt | UGt | ULe | UGe             -- unsigned comparison
  | Fp !Int !FpOp | FpIs !Int !FpRel  -- on floats of 32 or 64 bits
  deriving (Eq, Show)

data UnOp
  = Neg | Not                         -- arithmetic negate, logical not
  | Inv                               -- bitwise complement
  | SExt8                             -- sign-extend the low 8 bits
  | SExt16                            -- sign-extend the low 16 bits
  | SExt32                            -- reinterpret as signed 32-bit
  | SExt64                            -- reinterpret as signed 64-bit
  | Popcnt                            -- number of set bits (of all 64)
  | Ctz64 | Clz64                     -- trailing / leading zero bits of the
                                      -- 64-bit value; 64 for zero
  | Sat32                             -- the nearest signed 32-bit number
  | FpTo !FpFun                       -- float conversions
  deriving (Eq, Show)

data Expr
  = Const !Integer
  | RegE  !String                 -- ^ named register value
  | MemE  !Expr !Int              -- ^ memory load: address expr, size in bits
  | Bin   !BinOp !Expr !Expr
  | Un    !UnOp !Expr
  | Sel   !Expr !Expr !Expr       -- ^ @c ? a : b@ (mode-dependent results, e.g. SXM)
  | Unk   !String                 -- ^ something not yet modelled (honest hole)
  deriving (Eq, Show)

data Stmt
  = Set    !String !Expr          -- ^ register := expr
  | Store  !Expr !Int !Expr       -- ^ mem[addr]:bits := expr
  | Ret
  | Call   !Expr ![String] ![(String, Expr)] ![(String, String)]
                                  -- ^ call target; caller-save regs this call
                                  --   is known to preserve; args and the
                                  --   results that are used: callee's
                                  --   register, caller's variable (both
                                  --   filled in by the decompiler)
  | Goto   !Word64
  | IfGoto !Expr !Word64          -- ^ conditional branch
  | Switch !Expr ![Word64]        -- ^ jump table: index expr, target per index
  | Intrinsic !String             -- ^ CPU-control op with no data effect (EALLOW, DINT, ...)
  | Comment !String               -- ^ carry the original asm / a note
  | Todo   !String !Reads         -- ^ instruction not yet lifted (honest hole),
                                  --   and what it may read: the passes treat it
                                  --   as reading exactly that (no default)
  deriving (Eq, Show)

-- | The registers an unlifted instruction may read. A plugin that knows the
-- operands says which; 'ReadsAny' is the deliberate "could be anything".
-- (It may write anything and access memory: the passes assume both.)
data Reads = ReadsRegs ![String] | ReadsAny
  deriving (Eq, Show)

-- | What the CPU-agnostic passes need to know about a register file.
-- Supplied by each ISA's semantics plugin.
data RegModel = RegModel
  { rmViews      :: !Views
                                        -- ^ registers with named parts: the whole and
                                        --   its parts from the low bits up (C28x ACC
                                        --   is AL, AH; XAR4 is AR4 and upper bits with
                                        --   no name). A register is in one row only.
                                        --   What overlaps what is derived from this
                                        --   ('rmOverlaps', 'rmParts', 'rmSplit')
  , rmVirtual    :: String -> Bool      -- ^ flag/addressing plumbing, never emitted
  , rmUnlifted   :: String -> Maybe [String]
                                        -- ^ the registers an instruction that is not
                                        --   lifted writes, by its text, where the CPU
                                        --   says: else it may write any
  , rmModes      :: [String]            -- ^ mode regs (page, SXM, ...) whose constant
                                        --   values are carried across blocks
  , rmModesAtCalls :: [(String, Integer)]
                                         -- ^ mode regs the calling convention fixes: their
                                         --   value on entry to a function and after a call
  , rmArgRegs    :: [String]            -- ^ argument registers, in display order
  , rmRareArgs   :: [String]            -- ^ of these, the ones only some signatures use
                                        --   (a value of two registers, the address for a
                                        --   struct result): an argument where the callee
                                        --   is seen to read it, not assumed of a callee
                                        --   nobody knows
  , rmCallerSave :: [String]            -- ^ regs a call may clobber
  , rmRetRegs    :: [String]            -- ^ possible return-value regs, in order
  , rmRareRets   :: [String]            -- ^ more of them, of a few functions with a
                                        --   convention of their own: a result only
                                        --   where a caller is seen to read it
  , rmPair       :: Maybe (String, String)
                                        -- ^ the result registers that together hold an
                                        --   integer twice as wide as a register: the low
                                        --   half and the high one
  , rmFloatReg   :: String -> Bool      -- ^ a register in which the calling convention
                                        --   passes and returns floats, and nothing else
  , rmArgOrder   :: [[[String]]]        -- ^ registers that arguments of a kind fill in
                                        --   order (AAPCS: r0 to r3; System V: integers
                                        --   in some, floats in others), so that using
                                        --   the k-th implies those before it; each by
                                        --   the names it is used by, the widest first.
                                        --   Not here: those whose order says nothing
  , rmRegs       :: M.Map String SomeReg
                                        -- ^ the machine registers by name, each at
                                        --   its width ('Disasm.IR.Typed.regFile'):
                                        --   every register the fields here name
  , rmSP         :: Maybe String        -- ^ stack pointer, for the frame pass
  , rmStackDown  :: Bool                -- ^ stack grows to lower addresses
  , rmLinkReg    :: Maybe String        -- ^ return-address reg saved by prologues
  , rmControl    :: String -> Maybe Control
                                        -- ^ a control register: writing it is an observable
                                        --   effect (interrupt masks): never dead
  , rmCodePtr    :: Integer -> Maybe Word64
                                        -- ^ a constant that is a code pointer, as the
                                        --   entry it points to (Thumb: odd address)
  , rmCallPush   :: Integer             -- ^ units a call by the calling convention pushes
                                        --   (the return address; see 'callPushes')
  , rmCodeBits   :: Integer             -- ^ bits a code pointer has set that are not in the
                                        --   address it leads to (Thumb: 1), else 0: the
                                        --   IR calls the address, C calls the pointer
  , rmMemSym     :: Integer -> Int -> Maybe MemSym
                                        -- ^ name for an access to a fixed address
                                        --   of the given size in bits. Of any size:
                                        --   Nothing where there is no such access
  , rmPtrSym     :: Integer -> Maybe MemSym
                                        -- ^ name for a constant used as a pointer
                                        --   (MemIO: a pointer, as a peripheral base;
                                        --   MemVar: the variable it is the address of)
  , rmAddrBits   :: Int                 -- ^ width of a data address (bits that
                                        --   matter in an address expression)
  , rmIntBits    :: Int                 -- ^ width of C's int there, 16 or 32
  , rmPointerArgs :: [String]           -- ^ registers the C compiler passes only
                                        --   pointers in (C28x XAR4, XAR5)
  , rmDeclares   :: (String -> Bool) -> [String]
                                        -- ^ the C declarations of what the names
                                        --   here mean (devices, CPU instructions),
                                        --   given which names are used
  , rmDevice     :: Integer -> Maybe Device
                                        -- ^ the device that starts at an address
  , rmHandler    :: Maybe Handler
  }

-- | How C gets at a control register of the CPU, which is no variable of
-- the function's ('rmControl').
data Control
  = Declared String          -- ^ as a variable the compiler has, declared so
  | Accessors String String  -- ^ by these functions: one returns it, one sets it
  deriving (Eq, Show)

rmIO :: RegModel -> String -> Bool
rmIO rm = isJust . rmControl rm

-- | The struct that a device is in C, as the chip's declarations have it.
data Device = Device
  { dvStruct :: String
  , dvSize   :: Integer                   -- ^ in address units
  , dvFields :: [(Integer, Int, String)]  -- ^ offset, bits, member
  }

-- | How an ISA's interrupt handlers are known, where a C function has to be
-- declared as one: no parameters, no result, and the compiler saves and
-- restores what is needed.
data Handler = Handler
  { hdReturn   :: String      -- ^ the intrinsic its returns begin with
  , hdCompiler :: [String]    -- ^ intrinsics the compiler puts into each handler
  , hdKeyword  :: String
  , hdVector   :: Integer -> Bool  -- ^ is the address of a handler kept at this address?
  }

-- | What a fixed address is, for the emitter.
data MemSym
  = MemIO String       -- ^ in a device: an expression for exactly the bits
                       --   accessed, or the pointer ("Disasm.Chip")
  | MemVar String      -- ^ ordinary global variable (RAM/ROM): plain name
  deriving (Eq, Show)

-- | x * c, also written as a shift.
multiple :: Expr -> Maybe (Expr, Integer)
multiple e = case e of
  Bin Mul x (Const c) -> Just (x, c)
  Bin Shl x (Const k) | k >= 0, k < 16 -> Just (x, 2 ^ k)
  _ -> Nothing

-- | Fold constant sub-expressions (enough for DP/address resolution).
simplifyE :: Expr -> Expr
simplifyE (Bin op a b) =
  case (op, zero (simplifyE a), zero (simplifyE b)) of
    --   (SDiv is 32-bit: the identity holds modulo 2^32, so only under a 32-bit mask)
    (And, Bin Sub x (Bin Mul (Const k) (Bin SDiv x' (Const k'))), Const 0xFFFFFFFF) | x == x', k == k' -> Bin And (Bin SMod x (Const k)) (Const 0xFFFFFFFF)
    (And, Bin Sub x (Bin Mul (Bin SDiv x' (Const k')) (Const k)), Const 0xFFFFFFFF) | x == x', k == k' -> Bin And (Bin SMod x (Const k)) (Const 0xFFFFFFFF)
    (And, Bin Sub x (Bin Shl (Bin Sar32 (Bin Add x' (Bin Shr x'' (Const 31))) (Const 1)) (Const 1)), Const 0xFFFFFFFF)
      | x == x', x == x'', bitsOf x <= 32 -> Bin And (Bin SMod x (Const 2)) (Const 0xFFFFFFFF)
    (Add, Const x, Const y) -> Const (x + y)
    (Sub, Const x, Const y) -> Const (x - y)
    (And, Const x, Const y) -> Const (x .&. y)
    (Or,  Const x, Const y) -> Const (x .|. y)
    (Xor, Const x, Const y) -> Const (x `xor` y)
    (Shl, Const x, Const y) | y >= 0, y < 64 -> Const (x `shiftL` fromInteger y)
    (Shr, Const x, Const y) | y >= 0, y < 64 -> Const (w64 x `shiftR` fromInteger y)
    (Mul, Const x, Const y) -> Const (x * y)
    (Sar16, Const x, Const y) | y >= 0, y < 64 -> Const (sext 16 x `shiftR` fromInteger y)
    (Sar32, Const x, Const y) | y >= 0, y < 64 -> Const (sext 32 x `shiftR` fromInteger y)
    (Sar64, Const x, Const y) | y >= 0, y < 64 -> Const (sext 64 x `shiftR` fromInteger y)
    (And, Bin And x (Const p), Const q) -> simplifyE (Bin And x (Const (p .&. q)))
    -- a load, or a value already masked, needs no wider mask
    (And, MemE a n, Const q) | q + 1 >= 2 ^ n, isMask q -> MemE a n
    (And, x@(Bin And _ (Const p)), Const q) | p .&. q == p -> x
    (And, x@(Bin Shr (MemE _ n) (Const k)), Const q) | k >= 0, q + 1 >= 2 ^ max 0 (toInteger n - k), isMask q -> x
    (And, x@(Bin Eq _ _), Const q) | q > 0, odd q -> x
    (And, x@(Bin Ne _ _), Const q) | q > 0, odd q -> x
    -- pure expressions: x == x
    (Eq, x, y) | x == y, stable x -> Const 1
    (Ne, x, y) | x == y, stable x -> Const 0
    -- (64-bit division of sign-extended 32-bit values is NOT the 32-bit one:
    -- INT32_MIN / -1 is defined in 64 bits and undefined in 32.)
    -- a constant goes last, so that chains of them meet
    (Add, Const p, y) | p /= 0 -> simplifyE (Bin Add y (Const p))
    (Add, Bin Add x (Const p), Const q) -> simplifyE (Bin Add x (Const (p + q)))
    (Add, Bin Sub x (Const p), Const q) -> simplifyE (Bin Add x (Const (q - p)))
    (Sub, Bin Add x (Const p), Const q) -> simplifyE (Bin Add x (Const (p - q)))
    (Sub, Bin Sub x (Const p), Const q) -> simplifyE (Bin Sub x (Const (p + q)))
    (UDiv, Const x, Const y) | w64 y > 0 -> Const (w64 x `div` w64 y)
    (UMod, Const x, Const y) | w64 y > 0 -> Const (w64 x `mod` w64 y)
    -- compiler idioms, exact identities:
    --   x - (x / k) * k  ==  x % k        (signed and unsigned division)
    (Sub, x, Bin Mul (Const k) (Bin UDiv x' (Const k'))) | x == x', k == k' -> Bin UMod x (Const k)
    --   x - (((x + (x >>> 31)) >> 1) << 1)  ==  x % 2   (signed, 32-bit)

    --   shift-and-add multiplication
    (Add, x, Bin Shl x' (Const k)) | x == x', k > 0, k < 16 -> simplifyE (Bin Mul x (Const (2 ^ k + 1)))
    (Add, x, y) | Just (z, c) <- multiple x, Just (z', c') <- multiple y, z == z' -> simplifyE (Bin Mul z (Const (c + c')))
    (Sub, Bin Shl x (Const k), x') | x == x', k > 0, k < 16 -> simplifyE (Bin Mul x (Const (2 ^ k - 1)))
    (Shl, Bin Mul x (Const c), Const k) | k >= 0, k < 16 -> Bin Mul x (Const (c * 2 ^ k))
    (Mul, Bin Mul x (Const c), Const k) -> Bin Mul x (Const (c * k))
    (Mul, Const k, Bin Mul x (Const c)) -> Bin Mul x (Const (c * k))
    -- && and || yield 0 or 1, so an operand that survives becomes a truth value
    (LAnd, Const 0, _) -> Const 0
    (LAnd, Const _, b') -> truth b'
    (LOr,  Const 0, b') -> truth b'
    (LOr,  Const _, _) -> Const 1
    (LAnd, a', Const k) | k /= 0 -> truth a'
    -- x < y || x == y  is  x <= y   (and the strict forms)
    (LOr,  Bin ULt x y, Bin Eq x' y') | x == x', y == y' -> Bin ULe x y
    (LAnd, Bin UGe x y, Bin Ne x' y') | x == x', y == y' -> Bin UGt x y
    (Sub, x, y) | x == y, stable x -> Const 0
    (LOr,  a', Const 0) -> truth a'
    (Eq,  Const x, Const y) -> Const (if w64 x == w64 y then 1 else 0)
    (Ne,  Const x, Const y) -> Const (if w64 x /= w64 y then 1 else 0)
    (Add, a', Const y) | y < 0 -> Bin Sub a' (Const (negate y))
    (Sub, a', Const y) | y < 0 -> Bin Add a' (Const (negate y))
    (o, a', Const 0) | o `elem` [Add, Sub, Or, Xor, Shl, Shr] -> a'
    (Sar16, a', Const 0) -> simplifyE (Un SExt16 a')   -- shifting by 0 still sign-extends
    (Sar32, a', Const 0) -> simplifyE (Un SExt32 a')
    (Sar64, a', Const 0) -> a'
    (o, Const 0, b') | o `elem` [Add, Or, Xor] -> b'
    (_,   a',      b')      -> Bin op a' b'
simplifyE (Un op a) =
  case (op, zero (simplifyE a)) of
    (Neg, Const x)    -> Const (negate x)
    -- logical not of a relation is the opposite relation (exact: both are 0/1)
    (Not, Const x)    -> Const (if x == 0 then 1 else 0)
    (Not, Bin o x y) | Just o' <- lookup o opposite -> Bin o' x y
    (Not, Bin LAnd x y) | rel x, rel y -> simplifyE (Bin LOr (Un Not x) (Un Not y))
    (Not, Bin LOr x y)  | rel x, rel y -> simplifyE (Bin LAnd (Un Not x) (Un Not y))
    (Not, Un Not x) | rel x -> x
    (SExt8,  Const x) -> Const (sext 8 x)
    (SExt16, Const x) -> Const (sext 16 x)
    (SExt32, Const x) -> Const (sext 32 x)
    (SExt64, Const x) -> Const (sext 64 x)
    -- edx:eax built by cdq from eax is eax sign-extended
    (SExt64, Bin Or (Bin Shl (Bin And (Bin Sar32 x (Const 31)) (Const 0xFFFFFFFF)) (Const 32)) (Bin And x' (Const 0xFFFFFFFF)))
      | x == x' -> Un SExt32 x
    (SExt64, Bin Or (Bin Shl (Bin Sar32 x (Const 31)) (Const 32)) (Bin And x' (Const 0xFFFFFFFF)))
      | x == x' -> Un SExt32 x
    (SExt32, Bin And x (Const 0xFFFFFFFF)) -> simplifyE (Un SExt32 x)
    (SExt32, Un SExt16 x) -> Un SExt16 x       -- already a sign-extended narrower value
    (SExt32, Un SExt8 x)  -> Un SExt8 x
    (SExt32, Un Sat32 x)  -> Un Sat32 x
    (SExt16, Un SExt8 x)  -> Un SExt8 x
    (SExt16, Bin And x (Const 0xFFFF)) -> simplifyE (Un SExt16 x)   -- only the low bits matter
    (SExt8,  Bin And x (Const k)) | k == 0xFF || k == 0xFFFF -> simplifyE (Un SExt8 x)
    (_,   a')         -> Un op a'
simplifyE (Sel c a b) =
  case (zero (simplifyE c), simplifyE a, simplifyE b) of
    (Const 0, _, b') -> b'
    (Const _, a', _) -> a'
    (Bin Eq (Const x) (Const y), a', b') -> if w64 x == w64 y then a' else b'
    (c', a', b') | a' == b'  -> a'
                 | otherwise -> Sel c' a' b'
simplifyE (MemE a n) = MemE (simplifyE a) n
simplifyE e = e

-- | Evaluates to the same value every time: no memory read, nothing unknown.
stable :: Expr -> Bool
stable e = case e of
  Const _   -> True
  RegE _    -> True
  Bin _ a b -> stable a && stable b
  Un _ a    -> stable a
  Sel c a b -> stable c && stable a && stable b
  _         -> False

-- | An upper bound on the width of e's value: it is below 2^(bitsOf e).
bitsOf :: Expr -> Int
bitsOf e = case e of
  Const k | k >= 0, k < 2 ^ (64 :: Int) -> length (takeWhile (> 0) (iterate (`div` 2) k))
  MemE _ n          -> n
  Bin And a b       -> min (bitsOf a) (bitsOf b)
  Bin Or a b        -> max (bitsOf a) (bitsOf b)
  Bin Xor a b       -> max (bitsOf a) (bitsOf b)
  Bin Shr a (Const k) | k >= 0 -> max 0 (bitsOf a - fromInteger (min 64 k))
  Bin UDiv a _      -> bitsOf a
  Bin UMod a b      -> min (bitsOf a) (bitsOf b)
  _ | rel e         -> 1
  _                 -> 64

-- | e as a truth value (0 or 1).
truth :: Expr -> Expr
truth e | rel e     = e
        | otherwise = Bin Ne e (Const 0)

-- | A relation (value 0 or 1).
rel :: Expr -> Bool
rel e = case e of
  Bin o _ _ -> o `elem` [Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe, LAnd, LOr]
  Un Not _  -> True
  Const k   -> k == 0 || k == 1
  _         -> False

opposite :: [(BinOp, BinOp)]
opposite = [ (Eq, Ne), (Ne, Eq), (Lt, Ge), (Ge, Lt), (Gt, Le), (Le, Gt)
           , (ULt, UGe), (UGe, ULt), (UGt, ULe), (ULe, UGt) ]

-- | 2^n - 1 for some n.
isMask :: Integer -> Bool
isMask q = q > 0 && (q .&. (q + 1)) == 0

-- | A constant that is 0 modulo 2^64 written as 0, so the rules that test
-- for zero see it.
zero :: Expr -> Expr
zero (Const k) | w64 k == 0 = Const 0
zero e = e

-- | A constant as the 64-bit pattern it stands for.
w64 :: Integer -> Integer
w64 x = x `mod` (2 ^ (64 :: Int))

-- | Interpret the low n bits of x as a signed n-bit value.
sext :: Int -> Integer -> Integer
sext n x = let m = 2 ^ n; v = x `mod` m in if v >= m `div` 2 then v - m else v

-- | How many address units, of so many bits, an access of n bits touches.
-- Never none: a byte on a machine that addresses words of 16 bits is in one.
-- (Where an access must be of whole units, that is another question:
-- @n >= unitBits@.)
unitsIn :: Int -> Int -> Integer
unitsIn unitBits n = max 1 (toInteger ((n + unitBits - 1) `div` unitBits))

-- | Is a device at this address, whatever part of it is accessed?
atDevice :: RegModel -> Integer -> Bool
atDevice rm a = or [ True | n <- [8, 16, 32], Just (MemIO _) <- [rmMemSym rm a n] ]

-- | Registers with named parts, looked up by any of the names.
data Views = Views
  { viewRows :: ![(String, [String])]   -- ^ the whole, and its parts from the low bits up
  , viewsOf  :: M.Map String ([String], [String])
                                        -- ^ what overlaps a register, and its parts
  , viewMach :: ![(String, [String])]   -- ^ the machine's rows: 'viewRows', but
                                        --   'flatModel' keeps them; what a call
                                        --   changes is of the machine, so the same
                                        --   with the rows and without
  }

views :: [(String, [String])] -> Views
views rows = Views rows (M.fromList (concat [ (w, (w : ps, ps)) : [ (p, ([p, w], [])) | p <- ps ] | (w, ps) <- rows ])) rows

viewParts :: RegModel -> String -> [String]
viewParts rm r = maybe [] snd (M.lookup r (viewsOf (rmViews rm)))

-- | The registers sharing any bits with r (r included).
rmOverlaps :: RegModel -> String -> [String]
rmOverlaps rm r = maybe [r] fst (M.lookup r (viewsOf (rmViews rm)))

-- | The registers wholly overwritten by writing r (r included).
rmParts :: RegModel -> String -> [String]
rmParts rm r = r : viewParts rm r

-- | The parts that exactly make up r (ACC: AL, AH), from the low bits up;
-- [] when r has none, or has bits no part names.
rmSplit :: RegModel -> String -> [String]
rmSplit rm r = case viewParts rm r of
  ps@(_ : _) | sum (map bits ps) == bits r -> ps
  _                                        -> []
  where bits n = maybe 0 someBits (M.lookup n (rmRegs rm))

-- | The same machine with every register name a variable of its own: what
-- holds after "Disasm.Decompile.Storage", and in C.
flatModel :: RegModel -> RegModel
flatModel rm = rm { rmViews = (views []) { viewMach = viewMach (rmViews rm) } }

-- | Are these result registers together one integer ('rmPair')?
isPair :: RegModel -> [String] -> Bool
isPair rm rs = case rmPair rm of
  Just (lo, hi) -> rs `elem` [[lo, hi], [hi, lo]]
  Nothing       -> False

-- | Of the two registers of such an integer, the one that holds no narrower
-- result: code that looks at it after a call was given the wide one.
pairSecond :: RegModel -> Maybe String
pairSecond rm = case rmPair rm of
  Just (lo, hi) -> Just (if take 1 (rmRetRegs rm) == [lo] then hi else lo)
  Nothing       -> Nothing

-- | The argument registers code nobody knows may read: all but the rare
-- ones ('rmRareArgs').
usualArgs :: RegModel -> [String]
usualArgs rm = [ r | r <- rmArgRegs rm, not (any (`elem` rmRareArgs rm) (rmOverlaps rm r)) ]

-- | The units a call pushes before its callee runs: the return address. A
-- helper with its own convention gets that in a register ('rmLinkReg'), and
-- so does one known to follow the usual convention otherwise ('linked').
callPushes :: RegModel -> Conv -> Integer
callPushes rm c = case c of { Std _ | not (linked c) -> rmCallPush rm; _ -> 0 }

-- | Does the callee get its return address in the link register, where
-- calls push it? Said by a name among those the call keeps that is no
-- register: nothing writes it, so that the call keeps it says nothing.
linked :: Conv -> Bool
linked c = case c of { Std ks -> any ((== someName byLink) . someName) ks; Own _ -> True }

byLink :: SomeReg
byLink = SomeReg (Reg "@link" SW32)

-- | The registers a call may change ('Disasm.IR.Typed.Conv'): the
-- caller-save registers, or with its own convention every machine
-- register; but those it keeps. Each is a register it may change all of:
-- of a whole that a callee changes one half of, only that half is here.
-- (So what may have changed is everything that overlaps one of these, and
-- what is certainly no longer needed is their parts.)
--
-- A call returns with the stack pointer and sp0 as they were: a
-- convention of its own changes no register that meets them (the
-- proved Anamorph.Flow.Model.clobbersOf, which this is; its law
-- 'keptOk', that no caller-save register meets them, asked of every model
-- in test/Regs.hs, gives framePass's spKept).
callClobbers :: RegModel -> Conv -> [String]
callClobbers rm c = case c of
  Std ks -> clobbersBy rm False (map someName ks)
  Own ks -> clobbersBy rm True (map someName ks)

-- | 'callClobbers' of a convention its own or not, and the names it keeps.
clobbersBy :: RegModel -> Bool -> [String] -> [String]
clobbersBy rm = AM.clobbersOf (viewMach (rmViews rm)) (keptNames rm) (rmCallerSave rm) (M.keys (rmRegs rm))

-- | What every call keeps: the stack pointer and sp0.
keptNames :: RegModel -> [String]
keptNames rm = maybe [] pure (rmSP rm) ++ ["sp0"]

-- | All a call may change: those registers, and the variables its results
-- are given to. What is known before a call does not hold of them after it.
callChanges :: RegModel -> Conv -> [Res] -> [String]
callChanges rm c res = callClobbers rm c ++ map (someName . resVar) res
