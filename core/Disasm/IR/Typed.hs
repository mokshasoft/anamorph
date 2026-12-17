-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, KindSignatures, RankNTypes, ScopedTypeVariables,
             TypeFamilies, TypeOperators, ConstraintKinds, TypeApplications #-}
-- | The width-typed IR.
--
-- Every expression has its width in its type: @Expr 'W16@ is a 16-bit
-- value, an integer in [0, 2^16). A width changes only through 'ZExt',
-- 'SExt' and 'Trunc', whose constraints say which way it goes, so a lifter
-- or a rewrite rule that mixes widths does not compile.
--
-- Registers carry their width too ('Reg'), and are declared once per ISA,
-- so reading a register gives an expression of the right width, and an
-- environment keyed by registers ('RegMap') hands back a value of the key's
-- width without a check.
--
-- Signedness is a property of the operator ('Lt' vs 'ULt', 'Sar', 'SDiv'),
-- never of a value. The meaning of every operator is fixed by
-- "Disasm.IR.Typed.Eval".
module Disasm.IR.Typed
  ( -- * Widths
    W(..)
  , SW(..)
  , KnownW(..)
  , bitsW
  , withKnown
  , SomeW(..)
  , someW
  , Lt
  , type (<:)
  , Narrower(..)
  , narrower
    -- * Registers
  , Reg(..)
  , reg
  , SomeReg(..)
  , someName
  , someBits
  , regFile
    -- * Expressions
  , Expr(..)
  , BinOp(..)
  , ShOp(..)
  , RelOp(..)
  , LogOp(..)
  , UnOp(..)
  , widthOf
  , eqE
  , cnst
  , zextTo
  , truncTo
  , sextTo
  , resize
  , sresize
  , widen64
  , bit0
  , mapExpr
  , regsOf
  , SomeExpr(..)
  , children
  , subExprs
  , substWith
  , substReg
  , hasMem
  , alwaysUnk
  , hasUnk
  , signedAt
    -- * Statements
  , Stmt(..)
  , Conv(..)
  , std
  , convKeeps
  , Arg(..)
  , Res(..)
  , resVar
  , Reads(..)
  , mapStmtExprs
  , stmtExprs
  , stmtReads
  , stmtRegs
    -- * Register maps
  , RegMap
  , emptyRM
  , insertRM
  , lookupRM
  , deleteRM
  , toListRM
  ) where

import qualified Data.Map.Strict as M
import           Data.Type.Equality (TestEquality(testEquality), (:~:)(Refl))
import           Data.Word (Word64)
import           Disasm.IR.Float (FpFun, FpOp, FpRel)
import           Numeric (showHex)

-- ---------------------------------------------------------------------------
-- Widths

-- | The widths a value can have. C28x's 22-bit program addresses are
-- 32-bit values.
data W = W1 | W8 | W16 | W32 | W64

-- | A width known at run time, tied to its type.
data SW (w :: W) where
  SW1  :: SW 'W1
  SW8  :: SW 'W8
  SW16 :: SW 'W16
  SW32 :: SW 'W32
  SW64 :: SW 'W64

instance Show (SW w) where
  show = ("W" ++) . show . bitsW

instance TestEquality SW where
  testEquality SW1 SW1 = Just Refl
  testEquality SW8 SW8 = Just Refl
  testEquality SW16 SW16 = Just Refl
  testEquality SW32 SW32 = Just Refl
  testEquality SW64 SW64 = Just Refl
  testEquality _ _ = Nothing

-- | Widths known at compile time.
class KnownW (w :: W) where
  sw :: SW w

instance KnownW 'W1  where sw = SW1
instance KnownW 'W8  where sw = SW8
instance KnownW 'W16 where sw = SW16
instance KnownW 'W32 where sw = SW32
instance KnownW 'W64 where sw = SW64

bitsW :: SW w -> Int
bitsW w = case w of
  SW1 -> 1
  SW8 -> 8
  SW16 -> 16
  SW32 -> 32
  SW64 -> 64

-- | Bring a run-time width into scope as a compile-time one.
withKnown :: SW w -> (KnownW w => r) -> r
withKnown w k = case w of
  SW1 -> k
  SW8 -> k
  SW16 -> k
  SW32 -> k
  SW64 -> k

data SomeW = forall w. SomeW (SW w)

-- | The width of n bits, if it is one of ours. Used where an ISA picks the
-- operand size at run time (x86).
someW :: Int -> Maybe SomeW
someW n = case n of
  1 -> Just (SomeW SW1)
  8 -> Just (SomeW SW8)
  16 -> Just (SomeW SW16)
  32 -> Just (SomeW SW32)
  64 -> Just (SomeW SW64)
  _ -> Nothing

-- | Strictly narrower.
type family Lt (a :: W) (b :: W) :: Bool where
  Lt 'W1  'W8  = 'True
  Lt 'W1  'W16 = 'True
  Lt 'W1  'W32 = 'True
  Lt 'W1  'W64 = 'True
  Lt 'W8  'W16 = 'True
  Lt 'W8  'W32 = 'True
  Lt 'W8  'W64 = 'True
  Lt 'W16 'W32 = 'True
  Lt 'W16 'W64 = 'True
  Lt 'W32 'W64 = 'True
  Lt a    b    = 'False

type a <: b = Lt a b ~ 'True

-- | Evidence that a is strictly narrower than b, found at run time.
data Narrower (a :: W) (b :: W) where
  Narrower :: (a <: b) => Narrower a b

narrower :: SW a -> SW b -> Maybe (Narrower a b)
narrower a b = case (a, b) of
  (SW1, SW8) -> Just Narrower
  (SW1, SW16) -> Just Narrower
  (SW1, SW32) -> Just Narrower
  (SW1, SW64) -> Just Narrower
  (SW8, SW16) -> Just Narrower
  (SW8, SW32) -> Just Narrower
  (SW8, SW64) -> Just Narrower
  (SW16, SW32) -> Just Narrower
  (SW16, SW64) -> Just Narrower
  (SW32, SW64) -> Just Narrower
  _ -> Nothing

-- ---------------------------------------------------------------------------
-- Registers

-- | A register: its name (the identity) and its width. Each ISA declares
-- its registers once, so a name always comes with the same width.
data Reg (w :: W) = Reg { regName :: !String, regW :: !(SW w) }

instance Show (Reg w) where
  show = regName

instance Eq (Reg w) where
  a == b = regName a == regName b

reg :: forall w. KnownW w => String -> Reg w
reg n = Reg n (sw @w)

data SomeReg = forall w. SomeReg !(Reg w)

someName :: SomeReg -> String
someName (SomeReg r) = regName r

-- | A register's width in bits.
someBits :: SomeReg -> Int
someBits (SomeReg r) = bitsW (regW r)

-- | An architecture's register file: its registers by name, each at the
-- one width the lifter uses for it ('Disasm.IR.rmRegs').
regFile :: [SomeReg] -> M.Map String SomeReg
regFile rs = M.fromList [ (someName r, r) | r <- rs ]

instance Eq SomeReg where
  a == b = someName a == someName b

instance Ord SomeReg where
  compare a b = compare (someName a) (someName b)

instance Show SomeReg where
  show = someName

-- ---------------------------------------------------------------------------
-- Expressions

-- | Operators whose operands and result have one width.
data BinOp
  = Add | Sub | Mul                 -- ^ modulo 2^w
  | And | Or | Xor
  | UDiv | UMod                     -- ^ unsigned; by zero: no value
  | SDiv | SMod                     -- ^ signed, truncating (C); by zero or
                                    --   MIN / -1: no value
  | UMulHi | SMulHi                 -- ^ the high w bits of the 2w-bit product
  | Fp !FpOp                        -- ^ of floats (32 or 64 bits)
  deriving (Eq, Show)

-- | Shifts: the count may have any width. A count of w or more gives 0
-- (Shl, Shr) or the sign in every bit (Sar).
data ShOp = Shl | Shr | Sar
  deriving (Eq, Show)

-- | Comparisons of two values of one width; the result is 1 bit.
data RelOp
  = Eq | Ne
  | Lt | Gt | Le | Ge               -- ^ signed
  | ULt | UGt | ULe | UGe           -- ^ unsigned
  | FpIs !FpRel                     -- ^ of floats (32 or 64 bits)
  deriving (Eq, Show)

-- | Short-circuit && and || on truth values.
data LogOp = LAnd | LOr
  deriving (Eq, Show)

data UnOp
  = Neg | Inv                       -- ^ modulo 2^w
  | Popcnt                          -- ^ number of set bits
  | Ctz | Clz                       -- ^ trailing / leading zero bits; w for 0
  | Sat32                           -- ^ the nearest signed 32-bit number
  | FpTo !FpFun                     -- ^ float conversions (64 bits)
  deriving (Eq, Show)

data Expr (w :: W) where
  -- | A constant, in [0, 2^w) (build it with 'cnst').
  Const :: KnownW w => !Integer -> Expr w
  RegE  :: !(Reg w) -> Expr w
  -- | A w-bit load from an address (of the ISA's address width).
  MemE  :: KnownW w => !(Expr a) -> Expr w
  Bin   :: !BinOp -> !(Expr w) -> !(Expr w) -> Expr w
  Shift :: !ShOp -> !(Expr w) -> !(Expr c) -> Expr w
  Rel   :: !RelOp -> !(Expr w) -> !(Expr w) -> Expr 'W1
  Logic :: !LogOp -> !(Expr 'W1) -> !(Expr 'W1) -> Expr 'W1
  Not   :: !(Expr 'W1) -> Expr 'W1
  Un    :: !UnOp -> !(Expr w) -> Expr w
  ZExt  :: (KnownW w, v <: w) => !(Expr v) -> Expr w
  SExt  :: (KnownW w, v <: w) => !(Expr v) -> Expr w
  Trunc :: (KnownW w, w <: v) => !(Expr v) -> Expr w
  -- | @c ? a : b@
  Sel   :: !(Expr 'W1) -> !(Expr w) -> !(Expr w) -> Expr w
  -- | Something not modelled (an honest hole): no value.
  Unk   :: KnownW w => !String -> Expr w

widthOf :: Expr w -> SW w
widthOf e = case e of
  Const _ -> sw
  RegE r -> regW r
  MemE _ -> sw
  Bin _ a _ -> widthOf a
  Shift _ a _ -> widthOf a
  Rel {} -> SW1
  Logic {} -> SW1
  Not _ -> SW1
  Un _ a -> widthOf a
  ZExt _ -> sw
  SExt _ -> sw
  Trunc _ -> sw
  Sel _ a _ -> widthOf a
  Unk _ -> sw

-- | A constant, reduced modulo 2^w.
cnst :: forall w. KnownW w => Integer -> Expr w
cnst k = Const (k `mod` (2 ^ bitsW (sw @w)))

-- | Structural equality across widths.
eqE :: Expr a -> Expr b -> Bool
eqE x y = case (x, y) of
  (Const a, Const b) -> a == b && sameW
  (RegE a, RegE b) -> regName a == regName b && sameW
  (MemE a, MemE b) -> eqE a b && sameW
  (Bin o a b, Bin o' a' b') -> o == o' && eqE a a' && eqE b b'
  (Shift o a b, Shift o' a' b') -> o == o' && eqE a a' && eqE b b'
  (Rel o a b, Rel o' a' b') -> o == o' && eqE a a' && eqE b b'
  (Logic o a b, Logic o' a' b') -> o == o' && eqE a a' && eqE b b'
  (Not a, Not b) -> eqE a b
  (Un o a, Un o' b) -> o == o' && eqE a b
  (ZExt a, ZExt b) -> eqE a b && sameW
  (SExt a, SExt b) -> eqE a b && sameW
  (Trunc a, Trunc b) -> eqE a b && sameW
  (Sel c a b, Sel c' a' b') -> eqE c c' && eqE a a' && eqE b b'
  (Unk a, Unk b) -> a == b && sameW
  _ -> False
  where sameW = bitsW (widthOf x) == bitsW (widthOf y)

instance Eq (Expr w) where
  (==) = eqE

instance Show (Expr w) where
  showsPrec d e = case e of
    Const k -> showString ("0x" ++ showHex k "") . wsuf
    RegE r -> showString (regName r)
    MemE a -> showString "[" . showsPrec 0 a . showString "]" . wsuf
    Bin o a b -> app (show o) [sh a, sh b]
    Shift o a b -> app (show o) [sh a, sh b]
    Rel o a b -> app (show o) [sh a, sh b]
    Logic o a b -> app (show o) [sh a, sh b]
    Not a -> app "Not" [sh a]
    Un o a -> app (show o) [sh a]
    ZExt a -> app ("ZExt" ++ w) [sh a]
    SExt a -> app ("SExt" ++ w) [sh a]
    Trunc a -> app ("Trunc" ++ w) [sh a]
    Sel c a b -> app "Sel" [sh c, sh a, sh b]
    Unk s -> showString ("?" ++ s) . wsuf
    where
      w = show (bitsW (widthOf e))
      wsuf = showString (":" ++ w)
      sh :: Expr v -> ShowS
      sh = showsPrec 11
      app f args = showParen (d > 10) (showString f . foldr (\a k -> showString " " . a . k) id args)

-- | Zero-extend (or keep) to a width at least as wide; Nothing if narrower.
zextTo :: SW v -> Expr w -> Maybe (Expr v)
zextTo v e = case testEquality (widthOf e) v of
  Just Refl -> Just e
  Nothing -> case narrower (widthOf e) v of
    Just Narrower -> Just (withKnown v (ZExt e))
    Nothing -> Nothing

sextTo :: SW v -> Expr w -> Maybe (Expr v)
sextTo v e = case testEquality (widthOf e) v of
  Just Refl -> Just e
  Nothing -> case narrower (widthOf e) v of
    Just Narrower -> Just (withKnown v (SExt e))
    Nothing -> Nothing

-- | Truncate (or keep) to a width at most as wide; Nothing if wider.
truncTo :: SW v -> Expr w -> Maybe (Expr v)
truncTo v e = case testEquality (widthOf e) v of
  Just Refl -> Just e
  Nothing -> case narrower v (widthOf e) of
    Just Narrower -> Just (withKnown v (Trunc e))
    Nothing -> Nothing

-- | To any width: truncate, keep, or zero-extend.
resize :: SW v -> Expr w -> Expr v
resize v e = case zextTo v e of
  Just e' -> e'
  Nothing -> case truncTo v e of
    Just e' -> e'
    Nothing -> error "resize: widths are totally ordered"

-- | To any width: truncate, keep, or sign-extend.
sresize :: SW v -> Expr w -> Expr v
sresize v e = case sextTo v e of
  Just e' -> e'
  Nothing -> case truncTo v e of
    Just e' -> e'
    Nothing -> error "sresize: widths are totally ordered"

-- | Zero-extend to 64 bits (every width fits).
widen64 :: Expr w -> Expr 'W64
widen64 e = case widthOf e of
  SW64 -> e
  SW32 -> ZExt e
  SW16 -> ZExt e
  SW8 -> ZExt e
  SW1 -> ZExt e

-- | The lowest bit.
bit0 :: Expr w -> Expr 'W1
bit0 e = case widthOf e of
  SW1 -> e
  SW8 -> Trunc e
  SW16 -> Trunc e
  SW32 -> Trunc e
  SW64 -> Trunc e

-- | Rewrite bottom-up: children first, then the node itself. The function
-- keeps the width, so the result has the same type.
mapExpr :: (forall v. Expr v -> Expr v) -> Expr w -> Expr w
mapExpr f = go
  where
    go :: Expr v -> Expr v
    go e = f $ case e of
      MemE a -> MemE (go a)
      Bin o a b -> Bin o (go a) (go b)
      Shift o a b -> Shift o (go a) (go b)
      Rel o a b -> Rel o (go a) (go b)
      Logic o a b -> Logic o (go a) (go b)
      Not a -> Not (go a)
      Un o a -> Un o (go a)
      ZExt a -> ZExt (go a)
      SExt a -> SExt (go a)
      Trunc a -> Trunc (go a)
      Sel c a b -> Sel (go c) (go a) (go b)
      _ -> e

regsOf :: Expr w -> [SomeReg]
regsOf e = case e of
  RegE r -> [SomeReg r]
  MemE a -> regsOf a
  Bin _ a b -> regsOf a ++ regsOf b
  Shift _ a b -> regsOf a ++ regsOf b
  Rel _ a b -> regsOf a ++ regsOf b
  Logic _ a b -> regsOf a ++ regsOf b
  Not a -> regsOf a
  Un _ a -> regsOf a
  ZExt a -> regsOf a
  SExt a -> regsOf a
  Trunc a -> regsOf a
  Sel c a b -> regsOf c ++ regsOf a ++ regsOf b
  _ -> []

-- | An expression of some width.
data SomeExpr = forall w. SomeExpr !(Expr w)

instance Show SomeExpr where
  show (SomeExpr e) = show e

-- | The direct operands of a node.
children :: Expr w -> [SomeExpr]
children e = case e of
  MemE a -> [SomeExpr a]
  Bin _ a b -> [SomeExpr a, SomeExpr b]
  Shift _ a b -> [SomeExpr a, SomeExpr b]
  Rel _ a b -> [SomeExpr a, SomeExpr b]
  Logic _ a b -> [SomeExpr a, SomeExpr b]
  Not a -> [SomeExpr a]
  Un _ a -> [SomeExpr a]
  ZExt a -> [SomeExpr a]
  SExt a -> [SomeExpr a]
  Trunc a -> [SomeExpr a]
  Sel c a b -> [SomeExpr c, SomeExpr a, SomeExpr b]
  _ -> []

-- | Every node, the expression itself first.
subExprs :: Expr w -> [SomeExpr]
subExprs e0 = go (SomeExpr e0) []
  where go s@(SomeExpr e) rest = s : foldr go rest (children e)

-- | Replace registers: each by the value the function gives at its width,
-- or kept. One level (a value put in is not rewritten again).
substWith :: (forall v. Reg v -> Maybe (Expr v)) -> Expr w -> Expr w
substWith f = go
  where
    go :: Expr v -> Expr v
    go e = case e of
      RegE r -> maybe e id (f r)
      MemE a -> MemE (go a)
      Bin o a b -> Bin o (go a) (go b)
      Shift o a b -> Shift o (go a) (go b)
      Rel o a b -> Rel o (go a) (go b)
      Logic o a b -> Logic o (go a) (go b)
      Not a -> Not (go a)
      Un o a -> Un o (go a)
      ZExt a -> ZExt (go a)
      SExt a -> SExt (go a)
      Trunc a -> Trunc (go a)
      Sel c a b -> Sel (go c) (go a) (go b)
      _ -> e

-- | Replace one register by a value of its width.
substReg :: Reg u -> Expr u -> Expr w -> Expr w
substReg r v = substWith (\x -> case testEquality (regW x) (regW r) of
  Just Refl | regName x == regName r -> Just v
  _ -> Nothing)

-- | Reads memory somewhere inside.
hasMem :: Expr w -> Bool
hasMem e = or [ True | SomeExpr (MemE _) <- subExprs e ]

-- | Contains an unknown value (an honest hole): never copied around.
hasUnk :: Expr w -> Bool
hasUnk e = or [ True | SomeExpr (Unk _) <- subExprs e ]

-- | Unknown whichever way its conditions go. What is unknown in one case
-- only is a value in the others.
alwaysUnk :: Expr w -> Bool
alwaysUnk e = case e of
  Unk _     -> True
  Sel c a b -> alwaysUnk c || (alwaysUnk a && alwaysUnk b)
  Logic _ a _ -> alwaysUnk a
  _         -> or [ alwaysUnk x | SomeExpr x <- children e ]

-- | A value of an expression's width read as signed (two's complement).
signedAt :: Expr w -> Integer -> Integer
signedAt e k = let n = bitsW (widthOf e); m = k `mod` 2 ^ n
               in if m >= 2 ^ (n - 1) then m - 2 ^ n else m

-- ---------------------------------------------------------------------------
-- Statements

data Stmt where
  -- | register := value (of the register's width)
  Set :: !(Reg w) -> !(Expr w) -> Stmt
  -- | mem[address] := value; the access is the value's width
  Store :: !(Expr a) -> !(Expr w) -> Stmt
  Ret :: Stmt
  -- | Call target; what it may change ('Conv'); arguments and the results
  -- that are used (both filled in by the decompiler; lifters give []).
  Call :: !(Expr a) -> !Conv -> ![Arg] -> ![Res] -> Stmt
  Goto :: !Word64 -> Stmt
  IfGoto :: !(Expr 'W1) -> !Word64 -> Stmt
  -- | Jump table: index, target per index.
  Switch :: !(Expr w) -> ![Word64] -> Stmt
  -- | CPU-control op with no data effect (EALLOW, DINT, ...).
  Intrinsic :: !String -> Stmt
  Comment :: !String -> Stmt
  -- | An instruction not lifted (an honest hole), and what it may read.
  Todo :: !String -> !Reads -> Stmt

-- | The callee's register, and the caller's value for it.
data Arg = forall w. Arg !(Reg w) !(Expr w)

-- | The callee's register, and the caller's variable it is assigned to.
-- (Two things also where they have the same name: a caller may rename its
-- variables.)
data Res = forall w. Res !(Reg w) !(Reg w)

resVar :: Res -> SomeReg
resVar (Res _ v) = SomeReg v

-- | What a call may change, as its caller sees it. The statement says it,
-- so every pass reads the same answer.
data Conv
  = Std ![SomeReg]  -- ^ the calling convention: the caller-save registers,
                    --   but these (a callee known to leave them alone)
  | Own ![SomeReg]  -- ^ a helper with its own convention (C28x FFC): any
                    --   machine register, but these
  deriving Show

-- | The calling convention, nothing more known.
std :: Conv
std = Std []

-- | The registers a call keeps, whichever convention.
convKeeps :: Conv -> [SomeReg]
convKeeps c = case c of { Std ks -> ks; Own ks -> ks }

instance Show Arg where
  show (Arg r e) = regName r ++ "=" ++ show e

instance Show Res where
  show (Res r v) = regName v ++ "=" ++ regName r

instance Show Stmt where
  show s = case s of
    Set r e -> regName r ++ " := " ++ show e
    Store a e -> "[" ++ show a ++ "]:" ++ show (bitsW (widthOf e)) ++ " := " ++ show e
    Ret -> "ret"
    Call t c as rs -> "call " ++ show t ++ " " ++ show c ++ " args " ++ show as ++ " res " ++ show rs
    Goto a -> "goto 0x" ++ showHex a ""
    IfGoto c a -> "if " ++ show c ++ " goto 0x" ++ showHex a ""
    Switch e ts -> "switch " ++ show e ++ " " ++ show ts
    Intrinsic t -> t
    Comment t -> "/* " ++ t ++ " */"
    Todo t r -> "TODO " ++ t ++ " " ++ show r

-- | Apply a width-keeping function to every expression a statement holds.
mapStmtExprs :: (forall v. Expr v -> Expr v) -> Stmt -> Stmt
mapStmtExprs f s = case s of
  Set r e -> Set r (f e)
  Store a e -> Store (f a) (f e)
  Call t ks args res -> Call (f t) ks [ Arg r (f e) | Arg r e <- args ] res
  IfGoto c t -> IfGoto (f c) t
  Switch e ts -> Switch (f e) ts
  _ -> s

-- | The expressions a statement holds.
stmtExprs :: Stmt -> [SomeExpr]
stmtExprs s = case s of
  Set _ e -> [SomeExpr e]
  Store a e -> [SomeExpr a, SomeExpr e]
  Call t _ args _ -> SomeExpr t : [ SomeExpr e | Arg _ e <- args ]
  IfGoto c _ -> [SomeExpr c]
  Switch e _ -> [SomeExpr e]
  _ -> []

-- | The registers a statement reads (a call: its target and arguments).
stmtReads :: Stmt -> [SomeReg]
stmtReads s = concat [ regsOf e | SomeExpr e <- stmtExprs s ]

-- | Every register a statement names: what it reads, writes, passes,
-- keeps or returns.
stmtRegs :: Stmt -> [SomeReg]
stmtRegs s = stmtReads s ++ case s of
  Set r _ -> [SomeReg r]
  Call _ c args rs -> convKeeps c ++ [ SomeReg r | Arg r _ <- args ] ++ concat [ [SomeReg r, SomeReg v] | Res r v <- rs ]
  Todo _ (ReadsRegs rs) -> rs
  _ -> []

-- | The registers an unlifted instruction may read.
data Reads = ReadsRegs ![SomeReg] | ReadsAny
  deriving Show

-- ---------------------------------------------------------------------------
-- Register maps

-- | A map from registers to values of the register's width.
newtype RegMap f = RegMap (M.Map String (Entry f))

data Entry f = forall w. Entry !(SW w) !(f w)

emptyRM :: RegMap f
emptyRM = RegMap M.empty

insertRM :: Reg w -> f w -> RegMap f -> RegMap f
insertRM r x (RegMap m) = RegMap (M.insert (regName r) (Entry (regW r) x) m)

-- | The value bound to a register. (A name bound at another width is not
-- this register: the answer is Nothing, which every pass reads as
-- "unknown".)
lookupRM :: Reg w -> RegMap f -> Maybe (f w)
lookupRM r (RegMap m) = case M.lookup (regName r) m of
  Just (Entry w x) | Just Refl <- testEquality w (regW r) -> Just x
  _ -> Nothing

deleteRM :: String -> RegMap f -> RegMap f
deleteRM n (RegMap m) = RegMap (M.delete n m)

toListRM :: (forall w. Reg w -> f w -> a) -> RegMap f -> [a]
toListRM k (RegMap m) = [ k (Reg n w) x | (n, Entry w x) <- M.toList m ]
