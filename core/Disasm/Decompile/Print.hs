-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs, RankNTypes #-}
-- | The C printer. It reads the structurer's typed C tree lowered into its
-- own form ('PC': every expression a 64-bit pattern, as "Disasm.IR"
-- defines them), and prints each expression in C types chosen from the
-- bits the context reads.
module Disasm.Decompile.Print
  ( Ctx(..)
  , PC(..)
  , PLoopKind(..)
  , TExpr(..)
  , TStmt(..)
  , Typed(..)
  , lowerC
  , render
  , Globals(gFloatAt, gFloats, gPointers, gSizes, gVotes)
  , pointerFacts
  , pointerType
  , layoutDecl
  , passed
  , called
  , placeOf
  , loadedPointers
  , pointedVars
  , globalsOf
  , recordsOf
  , Known(knRecords)
  , knownFrom
  , intoStructs
  , Record(Record)
  , recordsIn
  , recordDecls
  , usedRegs
  , cExprs
  , viaPointers
  , arraysOf
  , arrayDecls
  , frameExtent
  , frameStorage
  , cWidth
  , ctype
  , stype
  , passedKind
  , signVotes
  , FloatVotes(fvNamed)
  , floatVotes
  , hexA
  , fltFor
  , printAccesses
  ) where

import           Anamorph.C.PrintE
  ( Flt(MkFlt)
  , Ix(MkIx)
  , IxB(MkIxB)
  , PCfg(MkPCfg)
  , asSigned
  , cBits
  , exactP
  , pe
  , pneg
  , prE
  , prMem
  , pt
  , pw
  , wB
  )
import           Anamorph.C.PrintS (isPlace, prSet, prSetP, prSetter, prStore, setVal)
import           Anamorph.C.Stmt (CS(SSet, SSetP, SSetT, SSetter, SStore, SStoreT, SText))
import           Anamorph.C.Syntax (AtS(ADeref, AFld, AIdx), CE(EGlob, EIx, EPAt, EPIx), CTy(Ty))
import qualified Anamorph.IR.Expr as FE
import           Control.Monad (guard)
import           Data.Char (isAlphaNum)
import           Data.List (intercalate, isInfixOf, isPrefixOf, isSuffixOf, stripPrefix)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.Access
  ( addrSum
  , arrayAccess
  , elementIndex
  , indexedAccess
  , loadedBase
  , pointerBase
  , stridedAccess
  , universeE
  )
import           Disasm.Decompile.CFG (Cases, Label(Default, Is), labelled)
import           Disasm.Decompile.CText (ceText, csText, peText, renameVars)
import           Disasm.Decompile.Cond (Cond(After, Both, OneOf, Test), condParts, mapCond)
import           Disasm.Decompile.Declared (Declared, declaredAs, noneDeclared)
import           Disasm.Decompile.Expr (regsOf)
import           Disasm.Decompile.Flow (lowerStmtS)
import           Disasm.Decompile.Frame (isStackArg)
import           Disasm.Decompile.Pointers
  ( Facts(Facts)
  , Kind(Floating, Signed, Unsigned)
  , Layout(loChip, loFields, loName, loOnly, loSize, loStep)
  , Place(Field, Global, Result, Var)
  , scalarKind
  )
import           Disasm.Decompile.Structure
  ( C
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CRetVal,
          CStmt, CSwitch, CSwitchS )
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Fp, FpIs, Ge, Gt, Le, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64, SDiv, SDiv64,
          Shl, Shr, SMod, SMod64, Sub, Xor )
  , Control(Accessors, Declared)
  , Device(dvStruct)
  , Expr(Bin, Const, MemE, RegE, Sel, Un, Unk)
  , MemSym(MemIO, MemVar)
  , RegModel
        ( rmAddrBits, rmArgOrder, rmCodeBits, rmControl, rmDevice, rmFloatReg, rmIntBits, rmMemSym,
          rmPair, rmPointerArgs, rmPtrSym, rmSP )
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(FpTo, Inv, Neg, SExt16, SExt32, SExt64, SExt8)
  , isPair
  , pairSecond
  , simplifyE
  , unitsIn
  , usualArgs
  )
import           Disasm.IR.Float (FpFun(F32ToF64, F64ToF32, S64ToF32, S64ToF64), fpLiteral)
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Simplify (toU)
import           Disasm.Notes
  ( Field(fdName, fdOffset, fdType)
  , GlobalNote(gnType)
  , Notes(nGlobals, nStructs)
  , Struct(stFields, stSize)
  , Type(Array, Structs)
  , Valid
  , scalarBits
  , validNotes
  )
import           Numeric (readHex, showHex)

-- | Storage for a stack frame kept as memory: a buffer covering every
-- offset from sp0 that is accessed, and every offset the stack pointer
-- takes (the frame the function allocates, which it may also reach
-- through a pointer: @lea rax, [rbp-0x66]@ then @[rax-0xa]@ in a loop),
-- and sp0 pointing into it.
--
-- sp0 is declared with the width the typed IR gives it (the first
-- argument: the stack pointer's, the address's on all but the C28x), which
-- is the width the printer reads it with: as
-- @uintptr_t@ it had the compiling host's, and where that is 32 bits and
-- the printer took 64, @(sp0 - k) << 32@ lost its high word.
frameStorage :: Int -> Int -> Bool -> (Integer, Integer) -> [Expr] -> [String]
frameStorage addrBits unitBits down (spLo, spHi) es
  | null offs = []
  | otherwise =
      [ elemT ++ " frame[0x" ++ showHex size "" ++ "];  /* the stack frame; sp0 = stack pointer on entry */"
      , spT ++ " sp0 = (" ++ spT ++ ")(uintptr_t)&frame[0x" ++ showHex (negate lo) "" ++ "];" ]
  where
    spT = ctype addrBits
    elemT = if unitBits == 8 then "uint8_t" else "uint" ++ show unitBits ++ "_t"
    offs  = [ (k, n) | e <- es, x <- universeE e, Just (k, n) <- [access x] ]
    access x = case x of
      MemE a n | Just k <- off a -> Just (k, unitsIn unitBits n)
      _ | Just k <- off x -> Just (k, 1)
      _ -> Nothing
    -- offsets are 64-bit patterns (constant folding wraps): read as signed
    off a = case a of
      RegE "sp0" -> Just 0
      Bin Add (RegE "sp0") (Const k) -> Just (signed64 k)
      Bin Sub (RegE "sp0") (Const k) -> Just (negate (signed64 k))
      _ -> Nothing
    signed64 k = let m = k `mod` 2 ^ (64 :: Int) in if m >= 2 ^ (63 :: Int) then m - 2 ^ (64 :: Int) else m
    (lo0, hi0) = frameExtent unitBits (spLo, spHi) es
    lo   = if down then lo0 - (lo0 `mod` 16) else lo0
    size = (hi0 - lo + 15) `div` 16 * 16

-- | The frame's extent from the stack pointer on entry: the lowest and
-- highest offset the stack pointer takes or an access through @sp0@ reaches.
frameExtent :: Int -> (Integer, Integer) -> [Expr] -> (Integer, Integer)
frameExtent unitBits (spLo, spHi) es =
  (minimum (0 : spLo : [ k | (k, _) <- offs ]), maximum (0 : spHi : [ k + n | (k, n) <- offs ]))
  where
    offs  = [ (k, n) | e <- es, x <- universeE e, Just (k, n) <- [access x] ]
    access x = case x of
      MemE a n | Just k <- off a -> Just (k, unitsIn unitBits n)
      _ | Just k <- off x -> Just (k, 1)
      _ -> Nothing
    off a = case a of
      RegE "sp0" -> Just 0
      Bin Add (RegE "sp0") (Const k) -> Just (signed64 k)
      Bin Sub (RegE "sp0") (Const k) -> Just (negate (signed64 k))
      _ -> Nothing
    signed64 k = let m = k `mod` 2 ^ (64 :: Int) in if m >= 2 ^ (63 :: Int) then m - 2 ^ (64 :: Int) else m

-- | What the functions printed together say about memory, so that they all
-- declare it the same way: the widest access to each global, and the
-- strided accesses (stride, address, width).
data Globals = Globals
  { gSizes   :: M.Map String Int
  , gStrided :: S.Set (Integer, Integer, Int)
  , gFloats  :: M.Map String Int       -- ^ and for being declared as floats
  , gFloatAt :: M.Map (Integer, Integer, Int) Int  -- ^ the same of what is in arrays (stride or 0, address, width)
  , gVotes   :: M.Map String Int       -- ^ for being declared signed
  , gPointers :: Facts                 -- ^ what their pointers point at
  }

instance Semigroup Globals where
  Globals a b f e v p <> Globals c d g h w q =
    Globals (M.unionWith max a c) (S.union b d) (M.unionWith (+) f g) (M.unionWith (+) e h) (M.unionWith (+) v w) (p <> q)

instance Monoid Globals where
  mempty = Globals M.empty S.empty M.empty M.empty M.empty mempty

globalsOf :: RegModel -> (String -> Int) -> Int -> Known -> FloatVotes -> [PC] -> Globals
globalsOf rm bits unitBits known floats cs =
  Globals sizes (stridedIn rm unitBits (concatMap cExprs cs)) (M.intersectionWith const (fvNamed floats) sizes) (fvInArrays floats)
          (M.intersectionWith const (fst (signVotes rm bits cs)) sizes) mempty
  where sizes = globalSizes rm unitBits known cs

stridedIn :: RegModel -> Int -> [Expr] -> S.Set (Integer, Integer, Int)
stridedIn rm unitBits es = S.fromList
  [ (s, k, n) | e <- es, MemE a n <- universeE e, Just (k, s, _) <- [stridedAccess rm unitBits a n] ]

-- | An array of records: its address, the stride, and the fields (offset
-- in address units, width in bits).
data Record = Record
  { recName :: !String, recBase :: !Integer, recStride :: !Integer, recFields :: ![(Integer, Int)]
  , recKnown :: !(M.Map Integer (String, Kind))  -- ^ from the notes: a field's name and kind
  }

-- | What the notes say is at fixed addresses: the arrays of structs, with
-- how many structs each has, and the arrays of numbers.
data Known = Known { knRecords :: ![(Record, Integer)], knArrays :: ![KnownArray] }

data KnownArray = KnownArray { kaBase :: !Integer, kaCount :: !Integer, kaBits :: !Int, kaKind :: !Kind }

knownFrom :: Valid -> Known
knownFrom valid = Known (structRecords valid)
  [ KnownArray a count (scalarBits t) (scalarKind t) | (a, g) <- M.toList (nGlobals (validNotes valid)), Just (Array t count) <- [gnType g] ]

-- | The array of numbers that an address is in: its start, and the index of
-- the element that starts there.
inKnown :: Int -> Known -> Integer -> Maybe (KnownArray, Integer)
inKnown unitBits known k = listToMaybe
  [ (a, i) | a <- knArrays known, (i, 0) <- [(k - kaBase a) `divMod` unitsIn unitBits (kaBits a)], i >= 0, i < kaCount a ]

structRecords :: Valid -> [(Record, Integer)]
structRecords valid =
  [ ( Record (showHex a "") a (stSize s) [ (fdOffset f, scalarBits (fdType f)) | f <- stFields s ]
        (M.fromList [ (fdOffset f, (fdName f, scalarKind (fdType f))) | f <- stFields s ])
    , count )
  | (a, g) <- M.toList (nGlobals notes), Just (Structs n count) <- [gnType g], Just s <- [M.lookup n (nStructs notes)] ]
  where notes = validNotes valid

-- | The address of an n-bit access, as 'intoStructs' has it.
--
-- In an array of numbers the part of the address that does not vary is an
-- index too, also where it is 0: then no other struct can be seen in it.
structAddr :: RegModel -> Int -> Known -> Int -> Expr -> Expr
structAddr rm unitBits known n e = case e of
  Const a | (r, i, o) : _ <- [ (r, i, o) | (r, count) <- knRecords known, a >= recBase r
                                         , let (i, o) = (a - recBase r) `divMod` recStride r
                                         , i < count, (o, n) `elem` recFields r, recStride r > unitsIn unitBits n ]
    -> Bin Add (Bin Mul (Const i) (Const (recStride r))) (Const (recBase r + o))
  _ | (ts, k) <- addrSum rm e, Just (a, i) <- inKnown unitBits known k, kaBits a == n, "sp0" `notElem` regsOf e
    , let size = unitsIn unitBits n
    , all (isJust . elementIndex size) ts
    -> Bin Add (foldl1 (Bin Add) (ts ++ [Bin Mul (Const i) (Const size)])) (Const (kaBase a))
  _ -> e

-- | An access to a field of a known struct at a fixed address, as the
-- access to an array of structs it is: @base + i * size + offset@. From
-- here on it is an access like any other to that array (declared, and its
-- sign counted, as one), not to a variable of its own.
intoStructs :: RegModel -> Int -> Known -> PC -> PC
intoStructs rm unitBits known = mapExprs go
  where
    go e = case e of
      MemE a n | Just (w, o) <- partOf n a -> Bin And (if o == 0 then go w else Bin Shr (go w) (Const o)) (Const (2 ^ n - 1))
      MemE a n  -> MemE (place n (go a)) n
      Bin o a b -> Bin o (go a) (go b)
      Un o a    -> Un o (go a)
      Sel c a b -> Sel (go c) (go a) (go b)
      _         -> e
    place = structAddr rm unitBits known
    -- a read of a part of an element of an array of numbers: the element,
    -- and where in it
    partOf n a = listToMaybe
      [ (MemE (foldr (Bin Add) (Const (k - o)) ts) (kaBits arr), o * toInteger unitBits)
      | let (ts, k) = addrSum rm a, "sp0" `notElem` regsOf a, n >= unitBits
      , arr <- knArrays known, kaBits arr > n
      , let size = unitsIn unitBits (kaBits arr)
            (i, o) = (k - kaBase arr) `divMod` size
      , i >= 0, i < kaCount arr, all (isJust . elementIndex size) ts, o * toInteger unitBits + toInteger n <= toInteger (kaBits arr) ]
    mapExprs f c = case c of
      PStmt s       -> PStmt (ts f s)
      PIf e a b     -> PIf (cond f e) (map (mapExprs f) a) (map (mapExprs f) b)
      PLoop k b     -> PLoop (loop f k) (map (mapExprs f) b)
      PIfGoto e l   -> PIfGoto (cond f e) l
      PIfBreak e    -> PIfBreak (cond f e)
      PRet rs fe    -> PRet [ (r, f e) | (r, e) <- rs ] fe
      PSwitch e ts  -> PSwitch (te f e) ts
      PRetCall s    -> PRetCall (ts f s)
      PSwitchS e as -> PSwitchS (te f e) [ (is, map (mapExprs f) b) | (is, b) <- as ]
      _             -> c
    te f (TExpr x t) = TExpr (f x) t
    ts f (TStmt s t) = TStmt (stmt f s) t
    cond f = mapCond (ts f) (te f)
    loop f k = case k of
      PDoWhile e -> PDoWhile (cond f e)
      PWhile e   -> PWhile (cond f e)
      PFor a e b -> PFor (ts f a) (cond f e) (ts f b)
      PForever   -> PForever
    stmt f s = case s of
      Set r e           -> Set r (f e)
      Store a n e       -> Store (place n (f a)) n (f e)
      Call t c args res -> Call (f t) c [ (r, f e) | (r, e) <- args ] res
      _                 -> s

-- | Addresses accessed with the same stride and less than a stride apart
-- are fields of the same records. The lowest one is taken for the start (a
-- field below it that nothing accesses would move it; the accesses mean
-- the same either way). A C struct must be able to have the layout: a field
-- that overlaps another or is not aligned is left out, and prints as an
-- array of its own.
recordsOf :: Int -> [(Record, Integer)] -> Globals -> [Record]
recordsOf unitBits known g0 =
  map fst known ++ [ r { recName = showHex (recBase r) (if shared r then "_" ++ showHex (recStride r) "" else "") } | r <- found ]
  where
    -- named by the address, and by the stride too when two layouts start there
    found = [ r | r <- layouts unitBits g, (recBase r, recStride r) `notElem` [ (recBase k, recStride k) | (k, _) <- known ] ]
    -- what the notes give a layout for is not guessed at
    g = g0 { gStrided = S.filter (\(s, k, n) -> null [ () | (r, _) <- known, recStride r == s, (k - recBase r, n) `elem` recFields r ]) (gStrided g0) }
    shared r = length (filter ((== recBase r) . recBase) (map fst known ++ found)) > 1

layouts :: Int -> Globals -> [Record]
layouts unitBits g =
  [ Record "" b s fs M.empty
  | (s, kns) <- M.toList (M.fromListWith (++) [ (s, [(k, n)]) | (s, k, n) <- S.toList (gStrided g) ])
  , (b, grp) <- groups s (S.toList (S.fromList kns))
  , let fs = clean [ (k - b, n) | (k, n) <- grp, n >= unitBits, (k - b) `mod` units n == 0, s `mod` units n == 0, k - b + units n <= s ]
  , length fs > 1 ]
  where
    units = unitsIn unitBits
    groups _ [] = []
    -- (the start is aligned for every field, so that the struct is)
    groups s kns@((k, _) : _) =
      let b = k - k `mod` maximum (map (units . snd) (takeWhile ((< k + s) . fst) kns))
          (here, rest) = span ((< b + s) . fst) kns
      in (b, here) : groups s rest
    clean fs = [ f | f <- fs, not (any (clash f) fs) ]
    clash (o, n) (o', n') = (o, n) /= (o', n') && o < o' + units n' && o' < o + units n

-- | The field an access reads: record array, index, field.
fieldAccess :: RegModel -> Int -> [Record] -> Expr -> Int -> Maybe (Record, Expr, Integer)
fieldAccess rm unitBits rs a n = case stridedAccess rm unitBits a n of
  Just (k, s, x) -> case [ r | r <- rs, recStride r == s, (k - recBase r, n) `elem` recFields r ] of
    r : _ -> Just (r, x, k - recBase r)
    []    -> Nothing
  Nothing -> Nothing

-- | The records the code accesses, and those its text names: the formal
-- printer sees an index where 'stridedAccess' does not (one it makes of
-- the address on the way), and what is named has to be declared.
recordsIn :: RegModel -> Int -> [Record] -> [Expr] -> [String] -> [Record]
recordsIn rm unitBits rs es text = M.elems (M.fromList $
  [ ((recBase r, recStride r), r) | r <- rs, recordName r `S.member` named ] ++
  [ ((recBase r, recStride r), r) | e <- es, MemE a n <- universeE e, Just (r, _, _) <- [fieldAccess rm unitBits rs a n] ])
  where
    named = S.fromList (concatMap names text)
    names s = case dropWhile (not . part) s of
      "" -> []
      s' -> let (w, more) = span part s' in w : names more
    part c = c == '_' || isAlphaNum c

-- | The address as a pointer to a struct with the fields at their offsets.
-- The struct has no tag: each function prints its declarations, and C allows
-- a macro to be repeated in a file, but not the definition of a tag.
recordDecls :: Int -> S.Set (Integer, Integer, Int) -> [Record] -> [String]
recordDecls unitBits floats rs = concat
  [ [ "#define " ++ recordName r ++ " ((volatile struct { " ++ unwords (fields 0 (S.toList (S.fromList (recFields r)))) ++ " } *)0x" ++ showHex (recBase r) ")" ]
  | r <- rs, let
      fields at [] = pad at (recStride r)
      fields at ((o, n) : more) = pad at o ++ [stype (fieldKind floats r o n) n ++ " " ++ fieldName r o ++ ";"] ++ fields (o + unitsIn unitBits n) more ]
  where
    pad at o | o > at    = ["uint" ++ show unitBits ++ "_t pad" ++ showHex at "" ++ "[" ++ show (o - at) ++ "];"]
             | otherwise = []

recordName :: Record -> String
recordName r = "rec_" ++ recName r

fieldName :: Record -> Integer -> String
fieldName r o = maybe ('f' : showHex o "") fst (M.lookup o (recKnown r))

fieldKind :: S.Set (Integer, Integer, Int) -> Record -> Integer -> Int -> Kind
fieldKind floats r o n = case M.lookup o (recKnown r) of
  Just (_, k) -> k
  Nothing | (recStride r, recBase r + o, n) `S.member` floats -> Floating
          | otherwise -> Unsigned

-- | The arrays the code accesses (but not as a record's field): address,
-- and the element widths used.
--
-- (And those from the notes whose address it uses.)
arraysOf :: RegModel -> Int -> Known -> [Record] -> [Expr] -> M.Map Integer [Int]
arraysOf rm unitBits known rs es = M.map (S.toList . S.fromList) (M.fromListWith (++) (
  [ (k, [n]) | e <- es, MemE a n <- universeE e, isNothing (fieldAccess rm unitBits rs a n)
             , Just (k, _) <- [arrayAccess rm unitBits a n] ]
  ++ [ (kaBase a, [kaBits a]) | Const k <- es, Just (MemVar _) <- [pointedSym rm unitBits k], Just (a, _) <- [inKnown unitBits known k] ]))

-- | The macros 'arrayAccess' relies on, one per array and element width.
arrayDecls :: Known -> S.Set (Integer, Integer, Int) -> M.Map Integer [Int] -> [String]
arrayDecls known floats arrs =
  [ "#define " ++ arrayName arrs k n ++ " ((volatile " ++ stype (elementKind known floats k n) n ++ " *)0x" ++ showHex k ")" | (k, ns) <- M.toList arrs, n <- ns ]

elementKind :: Known -> S.Set (Integer, Integer, Int) -> Integer -> Int -> Kind
elementKind known floats k n
  | a : _ <- [ a | a <- knArrays known, kaBase a == k, kaBits a == n ] = kaKind a
  | (0, k, n) `S.member` floats = Floating
  | otherwise = Unsigned

arrayName :: M.Map Integer [Int] -> Integer -> Int -> String
arrayName arrs k n = "arr_" ++ showHex k (case M.lookup k arrs of
  Just (_ : _ : _) -> "_u" ++ show n     -- accessed at several widths
  _                -> "")

-- ---------------------------------------------------------------------------
-- Rendering to C text
-- ---------------------------------------------------------------------------

data Ctx = Ctx
  { cxRm      :: RegModel
  , cxGlobals :: Declared              -- ^ the globals it may say by name: those it declares
  , cxUnit    :: Int                   -- ^ bits per address unit
  , cxArrays  :: M.Map Integer [Int]   -- ^ arrays at fixed addresses ('arraysOf')
  , cxRecords :: [Record]              -- ^ arrays of records ('recordsOf')
  , cxKinds   :: M.Map String Kind     -- ^ how variables are declared ('signVotes', 'floatVotes'); unsigned if not here
  , cxFloatAt :: S.Set (Integer, Integer, Int)  -- ^ arrays and fields of records that are floats ('gFloatAt')
  , cxUsed    :: M.Map Word64 Int      -- ^ labels jumped to
  , cxBits    :: String -> Int         -- ^ width of a variable or register
  , cxRets    :: Word64 -> [String]    -- ^ a function's return registers
  , cxPointers :: M.Map String Layout  -- ^ variables declared as pointers
  , cxLoaded  :: Expr -> Maybe Layout   -- ^ what a pointer read from memory points at
  , cxParam   :: Word64 -> String -> Maybe Layout -- ^ and other functions' parameters
  , cxCode    :: Word64 -> Bool        -- ^ is there a function at this address?
  , cxKnown   :: Known                 -- ^ what the notes say is at fixed addresses
  , cxArgT    :: [FE.Expr]             -- ^ the arguments of the call printed, typed (or none)
  , cxTgtT    :: Maybe FE.Expr         -- ^ and what it calls, typed
  }

-- | The structured C in the lowered IR (64-bit patterns), which the
-- printer reads: the structurer's typed tree with every expression
-- lowered and simplified ('lowerStmtS').
data PC
  = PStmt    !TStmt
  | PIf      !PCond ![PC] ![PC]
  | PLoop    !PLoopKind ![PC]
  | PGoto    !Word64
  | PIfGoto  !PCond !Word64
  | PBreak
  | PIfBreak !PCond
  | PContinue
  | PLabel   !Word64
  | PRet     ![(String, Expr)] ![FE.Expr]  -- ^ and the results' values, typed (or none)
  | PSwitch  !TExpr !Cases
  | PRetCall !TStmt
  | PSwitchS !TExpr ![([Label], [PC])]

type PCond = Cond TStmt TExpr

-- | A statement, lowered, and its values as they were typed (for the formal
-- printer): an assignment's or a store's, or a call's arguments.
data TStmt = TStmt { tsS :: !Stmt, tsT :: !Typed }

data Typed = TNone | TVal !FE.Expr | TStore !FE.Expr !FE.Expr | TArgs !FE.Expr ![FE.Expr]

typedOf :: T.Stmt -> Typed
typedOf s = case s of
  T.Set _ e        -> TVal (toU e)
  T.Store a e      -> TStore (toU a) (toU e)
  T.Call t _ as _  -> TArgs (toU t) [ toU e | T.Arg _ e <- as ]
  _                -> TNone

-- | A statement, by the formal printer where it has its typed values.
emitT :: Ctx -> TStmt -> [String]
emitT ctx (TStmt s t) = case t of
  TVal fe      -> emitSet ctx s Nothing fe
  TStore fa fe -> emitSet ctx s (Just fa) fe
  _            -> emitStmt (withT t ctx) s

-- | The context for printing this statement: with its call's arguments.
withT :: Typed -> Ctx -> Ctx
withT t ctx = ctx { cxArgT = case t of { TArgs _ as -> as; _ -> [] }, cxTgtT = case t of { TArgs ft _ -> Just ft; _ -> Nothing } }

-- | A test, lowered, and as it was typed (for the formal printer).
data TExpr = TExpr !Expr !FE.Expr

data PLoopKind = PDoWhile !PCond | PForever | PWhile !PCond | PFor !TStmt !PCond !TStmt

lowerC :: C -> PC
lowerC c = case c of
  CStmt s      -> PStmt (tl s)
  CIf e a b    -> PIf (cond e) (map go a) (map go b)
  CLoop k b    -> PLoop (loop k) (map go b)
  CGoto t      -> PGoto t
  CIfGoto e t  -> PIfGoto (cond e) t
  CBreak       -> PBreak
  CIfBreak e   -> PIfBreak (cond e)
  CContinue    -> PContinue
  CLabel a     -> PLabel a
  CRet rs      -> PRet [ (T.regName r, v) | T.Arg r e <- rs, Set _ v <- [ls (T.Set r e)] ] [ toU e | T.Arg _ e <- rs ]
  CSwitch (T.SomeExpr e) ts -> PSwitch (TExpr (lx e) (toU e)) ts
  CRetCall s   -> PRetCall (tl s)
  CRetVal r _ e -> lowerC (CRet [T.Arg r e])
  CSwitchS (T.SomeExpr e) arms -> PSwitchS (TExpr (lx e) (toU e)) [ (is, map go b) | (is, b) <- arms ]
  where
    go = lowerC
    cond = mapCond tl (\e -> TExpr (lx e) (toU e))
    ls = lowerStmtS
    tl s = TStmt (ls s) (typedOf s)
    lx :: T.Expr w -> Expr
    lx = simplifyE . Lo.exact
    loop k = case k of
      DoWhile e -> PDoWhile (cond e)
      Forever   -> PForever
      While e   -> PWhile (cond e)
      For a e b -> PFor (tl a) (cond e) (tl b)

-- | Global variables used, each declared with its widest access (one whose
-- address is all that is used, as a byte).
globalSizes :: RegModel -> Int -> Known -> [PC] -> M.Map String Int
globalSizes rm unitBits known cs = M.fromListWith max
  [ (g, n) | e <- concatMap cExprs cs, MemE (Const k) n <- universeE e
           , Just (MemVar g) <- [rmMemSym rm k n] ]
  `M.union` M.fromList [ (g, 8) | Const k <- concatMap cExprs cs, isNothing (inKnown unitBits known k), Just (MemVar g) <- [rmPtrSym rm k] ]

-- | Registers mentioned anywhere (to declare only locals still used).
usedRegs :: [PC] -> S.Set String
usedRegs cs = S.fromList (concatMap regsOf (concatMap cExprs cs) ++ concatMap setBy (concatMap stmtsOf cs)
                          ++ [ n | fe <- concatMap typedIn cs, FE.MkReg n _ <- feRegs fe ])

-- | The typed values, which the formal printer prints. One can read a
-- variable the lowered one does not: @c ? sext(r) : r@, where only the low
-- bits are kept, is @r@ lowered.
typedIn :: PC -> [FE.Expr]
typedIn c = case c of
  PStmt s         -> ofS s
  PRetCall s      -> ofS s
  PIf e a b       -> ofC e ++ concatMap typedIn a ++ concatMap typedIn b
  PIfGoto e _     -> ofC e
  PIfBreak e      -> ofC e
  PSwitch e _     -> ofE e
  PSwitchS e arms -> ofE e ++ concatMap (concatMap typedIn . snd) arms
  PLoop k b       -> ofK k ++ concatMap typedIn b
  PRet _ fes      -> fes
  _               -> []
  where
    ofS (TStmt _ t) = case t of { TNone -> []; TVal e -> [e]; TStore a e -> [a, e]; TArgs f as -> f : as }
    ofE (TExpr _ e) = [e]
    ofC = concatMap (either ofS ofE) . condParts
    ofK k = case k of
      PFor a e b -> ofS a ++ ofC e ++ ofS b
      PDoWhile e -> ofC e
      PWhile e   -> ofC e
      PForever   -> []

-- | The variables a statement sets.
setBy :: Stmt -> [String]
setBy s = case s of
  Set r _       -> [r]
  Call _ _ _ rs -> map snd rs
  _             -> []

-- | Every statement, also those in conditions and loop heads.
stmtsOf :: PC -> [Stmt]
stmtsOf = map tsS . typedStmts

typedStmts :: PC -> [TStmt]
typedStmts c = case c of
  PStmt s         -> [s]
  PRetCall s      -> [s]
  PIf e a b       -> inCond e ++ concatMap typedStmts a ++ concatMap typedStmts b
  PIfGoto e _     -> inCond e
  PIfBreak e      -> inCond e
  PSwitchS _ arms -> concatMap (concatMap typedStmts . snd) arms
  PLoop k b       -> loopHead k ++ concatMap typedStmts b
  _               -> []
  where
    inCond e = [ s | Left s <- condParts e ]
    loopHead k = case k of
      PFor a e b -> a : inCond e ++ [b]
      PDoWhile e -> inCond e
      PWhile e   -> inCond e
      PForever   -> []

-- | The functions called directly.
called :: PC -> [Word64]
called c = [ fromInteger g | Call (Const g) _ _ _ <- stmtsOf c ]

-- | The parameters direct calls pass: function and register.
passed :: PC -> [(Word64, String)]
passed c = [ (fromInteger g, paramName r) | Call (Const g) _ as _ <- stmtsOf c, (r, _) <- as ]

-- | A call's argument as the callee calls it (stack arguments have a dot).
paramName :: String -> String
paramName = map (\c -> if c == '.' then '_' else c)

-- | What each call through a pointer passes: the names of its arguments, and
-- the widths they are given (0: not known).
viaPointers :: [PC] -> [[(String, Int)]]
viaPointers cs = [ zip (map (paramName . fst) as) (widths typed ++ repeat 0) | c <- cs, TStmt (Call t _ as _) typed <- typedStmts c, notConst t ]
  where
    notConst t = case t of { Const _ -> False; _ -> True }
    widths typed = case typed of { TArgs _ es -> map (fromInteger . wB) es; _ -> [] }

-- | What a function says about its pointers: where each is accessed, and
-- what it is the same as. A variable is taken for a pointer when the code
-- reads or writes memory at it, a parameter also when it is only handed on.
pointerFacts :: RegModel -> Int -> (String -> Int) -> Word64 -> [String] -> S.Set String -> S.Set String -> FloatVotes -> [PC] -> Facts
pointerFacts rm unitBits bits entry params noted may floats cs = Facts access (votesAt (fvOthers floats)) (votesAt (snd (signVotes rm bits cs))) (S.fromList same) moves consts (S.map (Var entry) pointers `S.union` S.fromList (map fst throughLoaded))
  where
    exprs = concatMap cExprs cs
    stmts = concatMap stmtsOf cs
    accesses = [ (r, (o, n)) | e <- exprs, MemE a n <- universeE e, Just (r, o) <- [pointerBase a], ok r, n >= unitBits ]
    -- accesses at a pointer that is read from memory for it
    throughLoaded = [ (p, (o, n)) | e <- exprs, MemE a n <- universeE e, n >= unitBits, Just (b, o) <- [loadedBase (rmAddrBits rm) a], Just p <- [place b] ]
    votesAt votes = M.fromListWith (M.unionWith (+))
      [ (p, M.singleton (o, n) v)
      | (MemE a n, v) <- votes
      , Just (p, o) <- [ case (pointerBase a, indexedAccess rm unitBits a n, loadedBase (rmAddrBits rm) a) of
                           (Just (r, o), _, _) | ok r -> Just (Var entry r, o)
                           (_, Just (r, _, k), _) | ok r -> Just (Var entry r, k * unitsIn unitBits n)
                           (_, _, Just (b, o)) -> (\p -> (p, o)) <$> place b
                           _ -> Nothing ] ]
    place = placeOf rm entry isPtr
    ok r = r `S.member` may && r /= "sp0" && Just r /= rmSP rm && bits r == rmAddrBits rm
    assigned = S.fromList (concatMap setBy stmts)
    pointers = copied (S.fromList (map fst accesses ++ [ r | (r, _, _) <- indexed ] ++ [ r | r <- params, constant r, handedOn r ] ++ filter ok (S.toList (S.intersection noted (S.union (S.fromList params) (usedRegs cs))))))
    constant r = ok r && r `S.notMember` assigned
    -- a parameter kept in a variable that is a pointer
    copied ps
      | null new  = ps
      | otherwise = copied (S.union ps (S.fromList new))
      where new = [ x | Set r (RegE x) <- stmts, r `S.member` ps, x `S.notMember` ps, x `elem` params, constant x ]
    handedOn r = or [ True | Call (Const _) _ as _ <- stmts, (_, RegE x) <- as, x == r ]
    access = M.fromListWith S.union ([ (p, S.singleton a) | (p, a) <- throughLoaded ] ++ [ (Var entry r, S.singleton a) | (r, a) <- accesses ++ [ (r, (k * unitsIn unitBits n, n)) | (r, k, n) <- indexed ] ])
    indexed = [ (r, k, n) | e <- exprs, MemE a n <- universeE e, isNothing (arrayAccess rm unitBits a n), Just (r, _, k) <- [indexedAccess rm unitBits a n], ok r ]
    moves = M.fromListWith S.union ([ (Var entry r, S.singleton Nothing) | (r, _, _) <- indexed ]
                                 ++ [ (Var entry r, S.singleton (Just o)) | Set r e <- stmts, Just (x, o) <- [pointerBase e], x == r, o /= 0 ])
    same = concat [ sameAs (Var entry r) e | Set r e <- stmts, isPtr r ]
        ++ [ (p, Var entry r) | Store a n (RegE r) <- stmts, isPtr r, Just p <- [place (MemE a n)] ]
        ++ concat [ sameAs (Var (fromInteger g) (paramName p)) e | Call (Const g) _ as _ <- stmts, (p, e) <- as, handable e ]
        ++ [ (Result (fromInteger g), Var entry r) | Call (Const g) _ _ [(_, r)] <- stmts, isPtr r ]
        ++ [ (Result entry, Var entry r) | PRet [(_, RegE r)] _ <- concatMap flat cs, isPtr r ]
    consts = M.fromListWith S.union $
      [ (Var entry r, S.singleton k) | Set r (Const k) <- stmts, isPtr r ]
      ++ [ (Var (fromInteger g) (paramName p), S.singleton k) | Call (Const g) _ as _ <- stmts, (p, Const k) <- as ]
    handable e = case e of { RegE _ -> True; MemE _ _ -> True; _ -> False }
    isPtr r = r `S.member` pointers
    sameAs p e = [ (p, q) | Just q <- [place e] ]
    flat c = c : case c of
      PIf _ a b       -> concatMap flat (a ++ b)
      PLoop _ b       -> concatMap flat b
      PSwitchS _ arms -> concatMap (concatMap flat . snd) arms
      _               -> []

-- | The pointers that are read from memory for an access.
loadedPointers :: RegModel -> [PC] -> [Expr]
loadedPointers rm cs = [ b | e <- concatMap cExprs cs, MemE a _ <- universeE e, Just (b, _) <- [loadedBase (rmAddrBits rm) a] ]

-- | What holds the pointer that an expression is the value of.
placeOf :: RegModel -> Word64 -> (String -> Bool) -> Expr -> Maybe Place
placeOf rm entry isPtr = go
  where
    go e = case e of
      RegE w | isPtr w -> Just (Var entry w)
      MemE _ n | n /= rmAddrBits rm -> Nothing
      MemE (Const a) n | Just (MemVar _) <- rmMemSym rm a n -> Just (Global a)
      MemE a _ | Just (w, o) <- pointerBase a, isPtr w -> Just (Field (Var entry w) o)
               | Just (b, o) <- loadedBase (rmAddrBits rm) a -> (`Field` o) <$> go b
      _ -> Nothing

-- | The type of a pointer, as it stands before the variable's name.
pointerType :: Layout -> String
pointerType l = "volatile " ++ maybe ("struct " ++ loName l) (\(n, k) -> stype k n) (loOnly l) ++ " *"

-- | The struct's definition. Each function prints those it uses, and a file
-- may have several functions: only the first definition counts.
layoutDecl :: Int -> Layout -> [String]
layoutDecl unitBits l
  | loChip l || isJust (loOnly l) = []
  | otherwise = [ "#ifndef HAVE_" ++ loName l, "#define HAVE_" ++ loName l
                , "struct " ++ loName l ++ " { " ++ unwords (go 0 (M.toList (loFields l))) ++ " };", "#endif" ]
  where
    go at [] = pad at (loSize l)
    go at ((o, (n, f, sg)) : more) = pad at o ++ [stype sg n ++ " " ++ f ++ ";"] ++ go (o + unitsIn unitBits n) more
    pad at o | o > at    = [ctype unitBits ++ " pad" ++ showHex at "" ++ "[" ++ show (o - at) ++ "];"]
             | otherwise = []

-- | An access through a variable that is declared as a pointer, and the
-- kind of what it reads.
throughPointer :: Ctx -> Expr -> Int -> Maybe (String, Kind)
throughPointer ctx a n = case pointerBase a of
  Just (r, o) | Just l <- M.lookup r (cxPointers ctx) -> case loOnly l of
    Just (m, kd) | m == n, (j, 0) <- o `divMod` size -> Just (if j == 0 then '*' : r else r ++ "[" ++ show j ++ "]", kd)
    Nothing | Just (n', f, sg) <- M.lookup o (loFields l), n' == n -> Just (r ++ "->" ++ f, sg)
    _ -> Nothing
  _ | Just (r, i, j) <- indexedAccess (cxRm ctx) (cxUnit ctx) a n, Just l <- M.lookup r (cxPointers ctx), Just (m, kd) <- loOnly l, m == n
    -> Just (refused, kd)
  _ | Just (b, o) <- loadedBase (rmAddrBits (cxRm ctx)) a, Just l <- cxLoaded ctx b, loOnly l == Nothing
    , Just (n', f, sg) <- M.lookup o (loFields l), n' == n ->
        Just (refused, sg)
  _ -> Nothing
  where size = unitsIn (cxUnit ctx) n

-- | What is at a constant that is known to be a pointer. (0 is no address.)
pointedSym :: RegModel -> Int -> Integer -> Maybe MemSym
pointedSym rm unitBits k = case rmPtrSym rm k of
  Nothing | k /= 0, Just v@(MemVar _) <- rmMemSym rm k unitBits -> Just v
  s -> s

-- | The variables whose addresses are given to pointers (which variables are
-- pointers, and which parameters of other functions).
pointedVars :: RegModel -> Int -> Known -> (String -> Bool) -> (Word64 -> String -> Bool) -> [PC] -> [String]
pointedVars rm unitBits known isPtr isParam cs = [ v | Const k <- given', isNothing (inKnown unitBits known k), Just (MemVar v) <- [pointedSym rm unitBits k] ]
  where
    given' = concat [ case s of
      Set r e | isPtr r -> [e]
      Call (Const g) _ as _ -> [ e | (p, e) <- as, isParam (fromInteger g) (paramName p) ]
      _ -> [] | s <- concatMap stmtsOf cs ]

-- | A value for a variable of this type.
asPointer :: Ctx -> Layout -> Expr -> String
asPointer ctx l e = asPointerT ctx l e Nothing

-- | As 'asPointer', and where a typed value is given, its number by the
-- formal printer: exactly, as the address it is converted to.
asPointerT :: Ctx -> Layout -> Expr -> Maybe FE.Expr -> String
asPointerT ctx l e mfe = case e of
  Const k | Just s <- pointedSym (cxRm ctx) (cxUnit ctx) k -> case s of
    MemIO p | Just d <- rmDevice (cxRm ctx) k, loChip l, dvStruct d == loName l -> p
            | otherwise -> "(" ++ pointerType l ++ ")" ++ p
    MemVar _ | Just (t, a) <- knownElement ctx k ->
                 if loOnly l == Just (kaBits a, kaKind a) then t else "(" ++ pointerType l ++ ")" ++ t
    MemVar v | Just (n, kd) <- loOnly l, declaredAs (cxGlobals ctx) v == Just n, kindOfVar ctx v == kd -> '&' : v
             | otherwise -> "(" ++ pointerType l ++ ")" ++ placeText ctx k (Just s)
  RegE r | Just l == M.lookup r (cxPointers ctx) -> r
  -- some elements on
  _ | Just (r, k) <- pointerBase e, Just l == M.lookup r (cxPointers ctx), Just size <- elementSize, (j, 0) <- k `divMod` size ->
        r ++ (if j < 0 then " - " else " + ") ++ show (abs j)
  _ -> toPointer l (fromMaybe (cValN ctx (rmAddrBits (cxRm ctx)) e) (mfe >>= number))
  where
    number fe = if wB fe <= toInteger (rmAddrBits (cxRm ctx)) then exactText ctx fe else Nothing
    elementSize = case loOnly l of
      Just (n, _) -> Just (unitsIn (cxUnit ctx) n)
      Nothing | loStep l -> Just (loSize l)
      _ -> Nothing

toPointer :: Layout -> String -> String
toPointer l t
  | all (\c -> isAlphaNum c || c == '_') t = "(" ++ pointerType l ++ ")" ++ t
  | otherwise        = "(" ++ pointerType l ++ ")(" ++ t ++ ")"

-- | A constant that is the address of a function, where nothing else tells
-- the two apart: as all of a value that is as wide as an address. (In the
-- middle of a sum it can be any number.)
codeConst :: Ctx -> Int -> Expr -> Maybe Word64
codeConst ctx n e = case e of
  Const c | n >= rmAddrBits (cxRm ctx), rmCodeBits (cxRm ctx) == 0, c > 0, cxCode ctx (fromInteger c) -> Just (fromInteger c)
  _ -> Nothing

-- | The address of a function, as a number.
codeAddress :: Ctx -> Word64 -> String
codeAddress ctx f = "(" ++ ctype (rmAddrBits (cxRm ctx)) ++ ")sub_" ++ showHex f ""

cExprs :: PC -> [Expr]
cExprs c = case c of
  PStmt s      -> stmtE (tsS s)
  PIf e a b    -> condE e ++ concatMap cExprs a ++ concatMap cExprs b
  PLoop k b    -> loopE k ++ concatMap cExprs b
  PIfGoto e _  -> condE e
  PIfBreak e   -> condE e
  PRet rs _    -> map snd rs
  PSwitch (TExpr e _) _  -> [e]
  PRetCall s   -> stmtE (tsS s)
  PSwitchS (TExpr e _) arms -> e : concatMap (concatMap cExprs . snd) arms
  _            -> []
  where
    stmtE s = case s of
      Set _ e         -> [e]
      Store a n e     -> [MemE a n, e]
      Call t _ args _ -> t : map snd args
      _               -> []
    condE = concatMap (either (stmtE . tsS) (\(TExpr x _) -> [x])) . condParts
    loopE k = case k of
      PDoWhile e -> condE e
      PWhile e   -> condE e
      PFor a e b -> condE e ++ stmtE (tsS a) ++ stmtE (tsS b)
      PForever   -> []

render :: Ctx -> Int -> PC -> [String]
render ctx ind c = case c of
  PStmt ts -> map pad (emitT ctx ts)
  PRetCall (TStmt s t@(TArgs _ _)) -> render (withT t ctx) ind (PRetCall (TStmt s TNone))
  PRet [] _   -> [pad "return;"]
  PRet [(r0, e)] fes ->
    [pad ("return " ++ fromMaybe (kindlyT ctx (resultKind ctx r0) (cxBits ctx r0) e (listToMaybe fes)) (listToMaybe fes >>= retText r0 e) ++ ";")]
  -- several return registers: a struct (fw_ret, include/fwdec.h)
  PRet rs fes
    | Just (lo, hi) <- rmPair (cxRm ctx), isPair (cxRm ctx) (map fst rs), Just l <- lookup lo rs, Just h <- lookup hi rs ->
        let n = cxBits ctx lo
            x = simplifyE (Bin Or (Bin Shl (low n h) (Const (toInteger n))) (low n l))
            -- (the two registers' values as one: by the formal printer where it can)
            typed = M.fromList (zip (map fst rs) fes)
            whole = do
              guard (length fes == length rs && n < 64)
              fl <- M.lookup lo typed
              fh <- M.lookup hi typed
              w <- feW n
              guard (FE.widthOf fl == w && FE.widthOf fh == w)
              exactText ctx (pairFE (toInteger n) fl fh)
        in [pad ("return " ++ fromMaybe (cValN ctx 64 x) whole ++ ";")]
    | otherwise -> [pad ("return (fw_ret){{" ++ intercalate ", " (zipWith field (if length fes == length rs then map Just fes else repeat Nothing) rs) ++ "}};")]
  PRetCall (TStmt s@(Call _ _ _ [(r, _)]) _) | Just m <- multiRet ctx s, Just v <- resultFrom ctx m (callText ctx s) r ->
    [pad ("return " ++ asKind (resultKind ctx r) (cxBits ctx r) v ++ ";")]
  PRetCall (TStmt s@(Call _ _ _ rs@(_ : _ : _)) _) | maybe True ((/= map fst rs) . inOrder) (multiRet ctx s) ->
    map pad (emitStmt ctx s) ++ render ctx ind (PRet [ (r, RegE v) | (r, v) <- rs ] [])
    where inOrder m = case m of { Several q -> q; Whole | isPair (cxRm ctx) (map fst rs) -> map fst rs; _ -> [] }
  PRetCall (TStmt s@(Call _ _ _ [(r, _)]) _) -> [pad ("return " ++ asKind (resultKind ctx r) (cxBits ctx r) (callValue ctx s) ++ ";")]
  PRetCall (TStmt s _) -> [pad ("return " ++ callText ctx s ++ ";")]
  PGoto t     -> [pad ("goto L_" ++ hexA t ++ ";")]
  PIfGoto e t -> [pad ("if (" ++ condText ctx e ++ ") goto L_" ++ hexA t ++ ";")]
  PLabel a
    | M.member a (cxUsed ctx) -> ["L_" ++ hexA a ++ ":;"]
    | otherwise               -> []
  PBreak      -> [pad "break;"]
  PContinue   -> [pad "continue;"]
  PIfBreak e  -> [pad ("if (" ++ condText ctx e ++ ") break;")]
  PSwitch (TExpr e t) ts ->
    [pad ("switch (" ++ fromMaybe (cCond ctx e) (exactText ctx t) ++ ") {")]
    ++ [ pad ("    " ++ unwords (map label ls) ++ " goto L_" ++ hexA t ++ ";") | (ls, t) <- labelled ts ]
    ++ [pad "}"]
  PSwitchS (TExpr e t) arms ->
    [pad ("switch (" ++ fromMaybe (cCond ctx e) (exactText ctx t) ++ ") {")]
    ++ concat [ pad (unwords (map label ls)) : concatMap (render ctx (ind + 1)) body
              | (ls, body) <- arms ]
    ++ [pad "}"]
  PLoop k body ->
    let inner = concatMap (render ctx (ind + 1)) body
    in case k of
         PDoWhile e -> [pad "do {"] ++ inner ++ [pad ("} while (" ++ condText ctx e ++ ");")]
         PForever   -> [pad "for (;;) {"] ++ inner ++ [pad "}"]
         PWhile e   -> [pad ("while (" ++ condText ctx e ++ ") {")] ++ inner ++ [pad "}"]
         PFor a e b -> [pad ("for (" ++ assign a ++ "; " ++ condText ctx e ++ "; " ++ assign b ++ ") {")] ++ inner ++ [pad "}"]
  PIf cnd th el ->
    [pad ("if (" ++ condText ctx cnd ++ ") {")]
    ++ concatMap (render ctx (ind + 1)) th
    ++ (if null el then [pad "}"]
        else [pad "} else {"] ++ concatMap (render ctx (ind + 1)) el ++ [pad "}"])
  where
    pad s = replicate (ind * 4) ' ' ++ s
    -- (a result converted to the function's type, of its width, as an
    -- assignment is: by the formal printer where it can)
    retText r0 e fe
      | resultKind ctx r0 == Unsigned, isNothing (codeConst ctx (cxBits ctx r0) e), noPtrSym e
      , wB fe <= toInteger (cWidth (cxBits ctx r0)), declared ctx fe
      = (strip . cText ctx . pe . (if wB fe < toInteger (cWidth (cxBits ctx r0)) then exactP ib (wB fe) else id) <$> prE (cfgOf ctx) fe) >>= units ctx
      | otherwise = Nothing
    noPtrSym e = case e of { Const c | Just _ <- rmPtrSym (cxRm ctx) c -> False; _ -> True }
    ib = toInteger (rmIntBits (cxRm ctx))
    -- (a field of fw_ret, of 64 bits: the value exactly, by the formal
    -- printer where it can)
    field fe (r, e) = fromMaybe (cValN ctx (cxBits ctx r) e) (fe >>= \f -> if resultKind ctx r /= Signed && noPtrSym e then exactText ctx f else Nothing)
    label l = case l of
      Is k | k > 0xFFFF -> "case 0x" ++ showHex k ":"      -- (hex: any unsigned type will do)
           | otherwise  -> "case " ++ show k ++ ":"
      Default -> "default:"
    assign ts = case emitT ctx ts of
      [l] -> init l
      ls  -> concat ls

-- | A condition, without parentheses around it. @(r = f()) == 1@, as C
-- programs say it, when the test starts with r and reads it only there.
condText :: Ctx -> PCond -> String
condText ctx = go
  where
    go c = case c of
      Test e    -> test e
      Both a b  -> paren a ++ " && " ++ paren b
      OneOf a b -> paren a ++ " || " ++ paren b
      After s (Test e@(TExpr x _)) | Just r <- written (tsS s), filter (== r) (regsOf x) == [r]
                       , Just rest <- stripPrefix (r ++ " ") (test e) -> "(" ++ inline s ++ ") " ++ rest
      After s d -> inline s ++ ", " ++ go d
    paren c = "(" ++ go c ++ ")"
    -- (by the formal printer, as before where it refuses)
    test (TExpr x t) = fromMaybe (cCond ctx x) (exactText ctx t)
    written s = case s of { Set r _ -> Just r; Call _ _ _ [(_, v)] -> Just v; _ -> Nothing }
    inline (TStmt s t) = let cx = withT t ctx in case s of
      Call _ _ _ [(r, v)] | Just m <- multiRet cx s, Just x <- resultFrom cx m (callText cx s) r -> v ++ " = " ++ given cx v x
      _ -> concatMap init (emitT ctx (TStmt s t))

emitStmt :: Ctx -> Stmt -> [String]
emitStmt ctx s = case s of
  Set _ (Unk t) | take 1 (reverse t) == "?" -> []   -- "unknown after the TODO above"
  Set r e | Just (Accessors _ set) <- rmControl (cxRm ctx) r -> [set ++ "(" ++ cValN ctx (cxBits ctx r) e ++ ");"]
  Set r e       -> [r ++ " = " ++ maybe (kindly ctx (kindOfVar ctx r) (cxBits ctx r) e) (\l -> asPointer ctx l e) (M.lookup r (cxPointers ctx)) ++ ";"]
  Store a n e   -> [cLval ctx a n ++ " = " ++ kindly ctx (kindAt ctx a n) n e ++ ";"]
  Ret           -> ["return;"]
  Call _ _ _ [(r, v)] | Just m <- multiRet ctx s, Just x <- resultFrom ctx m (callText ctx s) r -> [v ++ " = " ++ given ctx v x ++ ";"]
  Call _ _ _ res@(_ : _) | Just m <- multiRet ctx s ->
    ["{ " ++ (case m of { Whole -> ctype 64; Several _ -> "fw_ret" }) ++ " ret_ = " ++ callText ctx s ++ ";"
     ++ concat [ maybe (" /* TODO: " ++ v ++ " is the callee's " ++ r ++ " */") (\x -> " " ++ v ++ " = " ++ given ctx v x ++ ";") (resultFrom ctx m "ret_" r) | (r, v) <- res ] ++ " }"]
  Call _ _ _ ((_, v) : _) -> [v ++ " = " ++ given ctx v (callValue ctx s) ++ ";"]
  Call{}        -> [callText ctx s ++ ";"]
  Goto a        -> ["goto L_" ++ hexA a ++ ";"]
  IfGoto e a    -> ["if (" ++ cCond ctx e ++ ") goto L_" ++ hexA a ++ ";"]
  Switch e _    -> ["switch (" ++ cCond ctx e ++ ") /* ... */;"]
  Comment t     -> ["/* " ++ t ++ " */"]
  Intrinsic t   -> [t ++ ";"]
  Todo t _      -> ["/* TODO: " ++ t ++ " */"]

-- | An assignment or a store printed by the formal printer
-- ("Anamorph.C.PrintE"), from its typed value: a variable or memory through
-- 'prE', a pointer through 'prP'. A control register, a float, a code
-- address are printed as before ('emitStmt'), and so is what the formal
-- printer refuses.
emitSet :: Ctx -> Stmt -> Maybe FE.Expr -> FE.Expr -> [String]
emitSet ctx s ma fe = map (csText (strip . cText ctx) (peText (toInteger (rmIntBits (cxRm ctx))))) (setCS ctx s ma fe)

-- | As 'emitSet', the statements ("Anamorph.C.Stmt").
setCS :: Ctx -> Stmt -> Maybe FE.Expr -> FE.Expr -> [CS]
setCS ctx s ma fe = case s of
  -- (a constant pointer: a name where it has one, else its number by the
  -- formal printer, converted)
  Set r e@(Const _) | Just l <- M.lookup r (cxPointers ctx), Nothing <- rmControl (cxRm ctx) r ->
    [SSetT r (asPointerT ctx l e (Just fe))]
  -- (a float, by the float printer: to a variable, to an object by its
  -- name; to memory by no name, its bits)
  Set r _ | kindOfVar ctx r == Floating, Nothing <- rmControl (cxRm ctx) r, not (M.member r (cxPointers ctx)), declared ctx fe
          , Just k <- feW (cxBits ctx r) >>= fpW, Just t <- fltVal ctx k fe -> [SSetT r (strip t)]
  Store a n _ | kindAt ctx a n == Floating, declared ctx fe, Just fa <- ma, declared ctx fa, Just w <- feW n, Just k <- fpW w
              , Just pl <- fltPlaceE ctx w fa, Just t <- fltVal ctx k fe -> [SStoreT pl (strip t)]
  Store a n _ | kindAt ctx a n == Floating, declared ctx fe, Just t <- value (toInteger (cWidth n)) -> [store a n t]
  Set r e | declared ctx fe, general r e, Just c <- text r -> [c]
  -- (a control register: its value by the formal printer, as a variable's
  -- of its width; set as the CPU's model says, by name or by its setter)
  Set r e | Just ctl <- rmControl (cxRm ctx) r, declared ctx fe, known e, plain (kindOfVar ctx r) (cxBits ctx r) e
          , Just st <- setCtl ctl r -> [st]
  Store a n e | declared ctx fe, plain (kindAt ctx a n) n e, Just t <- value (toInteger (cWidth n)) -> [store a n t]
  Store a n e | Just fa <- ma, Just pl <- place n fa -> [SStoreT pl (kindlyT ctx (kindAt ctx a n) n e (Just fe))]
  _ -> map SText (emitStmt ctx s)
  where
    -- (a store: the formal statement printer's, to the place PrintE prints,
    -- proved (Anamorph.C.PrintS.Store); else to cLval's)
    store a n t = fromMaybe (SText (cLval ctx a n ++ " = " ++ strip (cText ctx t) ++ ";")) (ma >>= storeS n)
    storeS n fa
      | declared ctx fa, Just w <- feW n = prStore (cfgOf ctx) w fa fe >>= typedS
      | otherwise = Nothing
    -- (the place stored to: as a load from it reads, where that is a place)
    place n fa
      | declared ctx fa, Just w <- feW n, Just p <- prE (cfgOf ctx) (FE.MemE w fa), isPlace (pe p) = typed (pe p)
      | otherwise = Nothing
    -- (an expression whose text the target has the types of)
    typed ce = ce <$ units ctx (strip (cText ctx ce))
    ib = toInteger (rmIntBits (cxRm ctx))
    known e = case e of { Unk t -> take 1 (reverse t) /= "?"; _ -> True }
    general r e = case e of
      Unk t | take 1 (reverse t) == "?" -> False
      _ | Just _ <- rmControl (cxRm ctx) r -> False
      Const _ | M.member r (cxPointers ctx) -> False
      _ | M.member r (cxPointers ctx) -> True
        | otherwise -> plain (kindOfVar ctx r) (cxBits ctx r) e
    -- (as 'kindly' and 'cValN' print a value of this kind)
    plain k n e = case e of
      Const c | Just _ <- rmPtrSym (cxRm ctx) c -> False
      _ -> case k of
        Floating -> False
        Unsigned -> isNothing (codeConst ctx n e)
        _ -> True
    -- (into c bits: of that width, its low bits are all it keeps; narrower,
    -- the value exactly, as a variable or a place holds it; wider, refused:
    -- the formal statement printer's setVal, proved)
    value c = prE (cfgOf ctx) fe >>= setVal ib c (wB fe) >>= typed
    -- (a variable or a control register given a value: the formal statement
    -- printer's statement, proved (Anamorph.C.PrintS.Assign), where the
    -- target has the types of its text)
    text r
      | M.member r (cxPointers ctx) = prSetP (cfgOf ctx) r fe >>= typedS
      | otherwise = prSet (cfgOf ctx) (cw r) r fe >>= typedS
    setCtl (Declared _) r = prSet (cfgOf ctx) (cw r) r fe >>= typedS
    setCtl (Accessors _ set) r = prSetter (cfgOf ctx) (cw r) r set fe >>= typedS
    cw r = toInteger (cWidth (cxBits ctx r))
    typedS st = st <$ case st of
      SSet _ ce -> () <$ typed ce
      SSetter _ _ ce -> () <$ typed ce
      SSetP _ p -> () <$ units ctx (peText ib p)
      SStore pl ce -> () <$ (typed pl >> typed ce)
      _ -> Nothing

-- | Every variable a typed expression reads is declared as the formal
-- printer reads it: an integer, of the C type of its width. (A float's
-- bits are read as 'asFloat' says, not by C's conversion. That it is
-- declared at all: 'usedRegs'.)
declared :: Ctx -> FE.Expr -> Bool
declared ctx = all ok . feRegs
  where
    ok (FE.MkReg n w) = (kindOfVar ctx n /= Floating || isJust (fpW w)) && toInteger (cWidth (cxBits ctx n)) == cBits w

-- | A typed value printed by the formal printer as exactly its value (for a
-- test or a switch, which read all of it): the low bits right are not enough.
-- | One integer in two registers of n bits, the high one's value above the
-- low one's: hi << n | lo, its constants folded.
pairFE :: Integer -> FE.Expr -> FE.Expr -> FE.Expr
pairFE n fl fh = case (fl, fh) of
  (FE.Const _ l, FE.Const _ k) -> FE.Const FE.W64 (k * 2 ^ n + l)
  (FE.Const _ 0, _)            -> hiPart
  (_, FE.Const _ k)            -> FE.Bin FE.Or (FE.Const FE.W64 (k * 2 ^ n)) (FE.ZExt FE.W64 fl)
  _                            -> FE.Bin FE.Or hiPart (FE.ZExt FE.W64 fl)
  where hiPart = FE.Shift FE.Shl (FE.ZExt FE.W64 fh) (FE.Const FE.W8 n)

-- | The formal IR's width of n bits.
feW :: Int -> Maybe FE.W
feW n = case n of { 8 -> Just FE.W8; 16 -> Just FE.W16; 32 -> Just FE.W32; 64 -> Just FE.W64; _ -> Nothing }

exactText :: Ctx -> FE.Expr -> Maybe String
exactText ctx fe
  | declared ctx fe = ((\p -> strip (cText ctx (pe (exactP ib (wB fe) p)))) <$> prE (cfgOf ctx) fe) >>= units ctx
  | otherwise = Nothing
  where ib = toInteger (rmIntBits (cxRm ctx))

-- | The formal printer's text, its control registers read by their getters
-- where the CPU's model has them (trusted: the getter returns the register).
cText :: Ctx -> CE -> String
cText ctx = ceText (toInteger (rmIntBits (cxRm ctx))) . renameVars getter
  where
    getter v = case rmControl (cxRm ctx) v of { Just (Accessors get _) -> get; _ -> v }

-- | The formal printer's text where the target has its types: one whose
-- smallest unit is wider than 8 bits (C2000) has no 8-bit integer types,
-- which the formal printer's C has.
units :: Ctx -> String -> Maybe String
units ctx t
  | cxUnit ctx > 8, "int8_t" `isInfixOf` t = Nothing
  | otherwise = Just t

-- | The variables a typed expression reads.
feRegs :: FE.Expr -> [FE.Reg]
feRegs = regs
  where
    regs e = case e of
      FE.Const _ _  -> []
      FE.RegE r     -> [r]
      FE.MemE _ a   -> regs a
      FE.Bin _ a b  -> regs a ++ regs b
      FE.Shift _ a b -> regs a ++ regs b
      FE.Rel _ a b  -> regs a ++ regs b
      FE.Logic _ a b -> regs a ++ regs b
      FE.Not a      -> regs a
      FE.Un _ a     -> regs a
      FE.ZExt _ a   -> regs a
      FE.SExt _ a   -> regs a
      FE.Trunc _ a  -> regs a
      FE.Sel x a b  -> regs x ++ regs a ++ regs b
      FE.Unk _ _    -> []

-- | The formal printer's configuration, from this printer's own: the
-- variables' kinds, the globals' names, the pointers and what they point
-- to (as 'asPointer' and 'cLval' read them).
cfgOf :: Ctx -> PCfg
cfgOf = cfgWith False

-- | As 'cfgOf'; with floats, also the objects that hold floats by their
-- names ('fltPlace').
cfgWith :: Bool -> Ctx -> PCfg
cfgWith floats ctx = MkPCfg (toInteger (rmIntBits (cxRm ctx))) (\v -> kindOfVar ctx v == Signed) sym (`M.member` cxPointers ctx) at atSg ix ixSg same elm pty (fltOf ctx) ixb (toInteger . cxBits ctx)
  where
    notFloat kd = floats || kd /= Floating
    -- (a global by its name only as it is declared: of this width, an integer)
    sym k n = case rmMemSym (cxRm ctx) k (fromInteger n) of
      Just (MemVar v) | declaredAs (cxGlobals ctx) v == Just (fromInteger n), notFloat (kindOfVar ctx v) -> Just v
      Just (MemIO v)  -> Just v
      _               -> Nothing
    aw = rmAddrBits (cxRm ctx)
    signedOff o = if o >= 2 ^ (aw - 1) then o - 2 ^ aw else o
    pointee v o0 n = let o = signedOff o0 in M.lookup v (cxPointers ctx) >>= \l -> case loOnly l of
      Just (m, kd) | m == fromInteger n, notFloat kd, (j, 0) <- o `divMod` unitsIn (cxUnit ctx) (fromInteger n) -> Just (if j == 0 then ADeref else AIdx j, kd)
      Nothing | Just (n2, f, kd) <- M.lookup o (loFields l), n2 == fromInteger n, notFloat kd -> Just (AFld f, kd)
      _ -> Nothing
    at v o n = fst <$> pointee v o n
    atSg v o n = (snd <$> pointee v o n) == Just Signed
    rm = cxRm ctx
    -- (as cLval: a record's field, else an array's element)
    indexed k sc n0 = let n = fromInteger n0; size = unitsIn (cxUnit ctx) n in
      if k < 0x1000 || n < cxUnit ctx || not (isMemVar (rmMemSym rm k n)) then Nothing
      else case [ r | sc > size, sc < 0x10000, r <- cxRecords ctx, recStride r == sc, (k - recBase r, n) `elem` recFields r ] of
        r : _ -> Just (MkIx (recordName r) (k - recBase r) (AFld (fieldName r (k - recBase r))), fieldKind (cxFloatAt ctx) r (k - recBase r) n)
        -- (an array by its name only as it is declared: 'arrayDecls')
        [] | sc == size, maybe False (n `elem`) (M.lookup k (cxArrays ctx)) -> Just (MkIx (arrayName (cxArrays ctx) k n) 0 ADeref, elementKind (cxKnown ctx) (cxFloatAt ctx) k n)
        _ -> Nothing
    isMemVar m = case m of { Just (MemVar _) -> True; _ -> False }
    ix k sc n = indexed k sc n >>= \(i, kd) -> if notFloat kd then Just i else Nothing
    ixSg k sc n = (snd <$> indexed k sc n) == Just Signed
    same p q = isJust (M.lookup p (cxPointers ctx)) && M.lookup p (cxPointers ctx) == M.lookup q (cxPointers ctx)
    elm p = M.lookup p (cxPointers ctx) >>= \l -> case loOnly l of
      Just (n, _) -> Just (unitsIn (cxUnit ctx) n)
      Nothing | loStep l -> Just (loSize l)
      _ -> Nothing
    pty p = maybe "void *" pointerType (M.lookup p (cxPointers ctx))
    -- (where an address lies in an object: a field of a record of the
    -- notes, as 'structAddr' placed it; an element of an array of them. Not
    -- a field of records that only this code's steps suggest: nothing says
    -- how many there are, so any address after them would be one's)
    ixb k n0 = let n = fromInteger n0 in listToMaybe $
      [ MkIxB (recBase r + o) (recStride r) | (r, count) <- knRecords (cxKnown ctx), let (i, o) = (k - recBase r) `divMod` recStride r
                                            , i >= 0, i < count, (o, n) `elem` recFields r ]
      ++ [ MkIxB (kaBase a) (unitsIn (cxUnit ctx) n) | Just (a, _) <- [inKnown (cxUnit ctx) (cxKnown ctx) k], kaBits a == n ]

-- | The float printer: the bits of a float, or of a value computed of
-- floats, as C text of the expression's width ('pFlt' of the formal
-- printer, which reads the text as a variable holding that value: trusted,
-- formal/TRUSTED.md). Its parts that are integers it prints by the formal
-- printer. A float of 32 bits in 64 is in the low 32 ("Disasm.IR.Float").
fltOf :: Ctx -> FE.Expr -> Maybe Flt
fltOf ctx e = case e of
  FE.RegE (FE.MkReg r w) | kindOfVar ctx r == Floating, Just n <- fpW w -> Just (MkFlt (fpBits n ++ "(" ++ r ++ ")") False)
  FE.MemE w a | Just n <- fpW w, Just t <- fltPlace ctx w a -> Just (MkFlt (fpBits n ++ "(" ++ t ++ ")") False)
  FE.Bin (FE.Fp _) _ _ | Just n <- fpW (FE.widthOf e), Just t <- fltVal ctx n e -> Just (MkFlt (fpBits n ++ "(" ++ strip t ++ ")") False)
  FE.Rel (FE.FpIs o) a b | Just n <- fpW (FE.widthOf a), Just x <- fltVal ctx n a, Just y <- fltVal ctx n b ->
    Just (MkFlt ("(" ++ x ++ (case o of { FE.FEq -> " == "; FE.FLt -> " < "; FE.FLe -> " <= " }) ++ y ++ ")") False)
  FE.Un (FE.FpTo f) a | FE.widthOf a == FE.W64 -> case f of
    FE.F32ToF64 -> asU64 <$> fltVal ctx 64 e
    FE.S64ToF64 -> asU64 <$> fltVal ctx 64 e
    FE.F64Sqrt  -> asU64 <$> fltVal ctx 64 e
    FE.F64ToF32 -> asU32 <$> fltVal ctx 32 e
    FE.S64ToF32 -> asU32 <$> fltVal ctx 32 e
    FE.F32Sqrt  -> asU32 <$> fltVal ctx 32 e
    FE.F64ToS64 -> (\x -> MkFlt ("f64_to_s64(" ++ x ++ ")") True) <$> arg
    FE.F64ToS32 -> (\x -> MkFlt ("(int64_t)f64_to_s32(" ++ x ++ ")") True) <$> arg
    FE.F64SatS16 -> (\x -> MkFlt ("(int64_t)sat_s16(" ++ x ++ ")") True) <$> arg
    FE.F64SatS32 -> (\x -> MkFlt ("(int64_t)sat_s32(" ++ x ++ ")") True) <$> arg
    FE.F64SatU16 -> (\x -> MkFlt ("(uint64_t)sat_u16(" ++ x ++ ")") False) <$> arg
    FE.F64SatU32 -> (\x -> MkFlt ("(uint64_t)sat_u32(" ++ x ++ ")") False) <$> arg
    -- (a float as the argument becomes a double by itself)
    where arg = (\t -> let t' = strip t in maybe t' strip (stripPrefix "(double)" t' >>= \r -> if take 1 r == "(" && strip r /= r then Just r else Nothing)) <$> fltVal ctx 64 a
  -- (a single in the low half of 64, its 32 bits)
  FE.Trunc FE.W32 x@(FE.Un (FE.FpTo f) _) | f `elem` [FE.F64ToF32, FE.S64ToF32, FE.F32Sqrt] ->
    (\t -> MkFlt ("as_u32(" ++ strip t ++ ")") False) <$> fltVal ctx 32 x
  _ -> Nothing
  where
    asU64 t = MkFlt ("as_u64(" ++ strip t ++ ")") False
    -- (a single's bits, the high 32 of 64 nought)
    asU32 t = MkFlt ("(uint64_t)as_u32(" ++ strip t ++ ")") False

-- | Of a float of n bits (32 or 64) held in an expression of n bits (or a
-- single in the low half of 64): the float, as C text.
fltVal :: Ctx -> Int -> FE.Expr -> Maybe String
fltVal ctx n e = case e of
  FE.Bin (FE.Fp o) a b | wOf e == n -> case a of
    -- (-0.0 - b: b negated, of a NaN too)
    FE.Const _ k | o == FE.FSub, k == 2 ^ (n - 1) -> ("-" ++) . paren <$> fltVal ctx n b
    _ -> (\x y -> "(" ++ x ++ (case o of { FE.FAdd -> " + "; FE.FSub -> " - "; FE.FMul -> " * "; FE.FDiv -> " / " }) ++ y ++ ")")
           <$> fltVal ctx n a <*> fltVal ctx n b
  FE.Un (FE.FpTo f) a | wOf a == 64 -> case (n, f) of
    (64, FE.F32ToF64) -> ("(double)" ++) . paren <$> fltVal ctx 32 a
    (32, FE.F64ToF32) -> ("(float)" ++) . paren <$> fltVal ctx 64 a
    (64, FE.S64ToF64) -> ("(double)" ++) <$> int64 a
    (32, FE.S64ToF32) -> ("(float)" ++) <$> int64 a
    (64, FE.F64Sqrt)  -> (\x -> "sqrt(" ++ strip x ++ ")") <$> fltVal ctx 64 a
    (32, FE.F32Sqrt)  -> (\x -> "sqrtf(" ++ strip x ++ ")") <$> fltVal ctx 32 a
    _ -> bits
  FE.RegE (FE.MkReg r w) | kindOfVar ctx r == Floating, fpW w == Just n -> Just r
  FE.MemE w a | fpW w == Just n, Just t <- fltPlace ctx w a -> Just t
  FE.Const _ k | Just l <- fpLiteral n (k `mod` 2 ^ n) -> Just (if take 1 l == "-" then "(" ++ l ++ ")" else l)
  FE.ZExt _ x | wOf x == n -> fltVal ctx n x
  FE.Trunc _ x | n == 32, wOf x == 64, single x -> fltVal ctx 32 x
  _ -> bits
  where
    wOf = fromInteger . cBits' . FE.widthOf
    cBits' w = case w of { FE.W1 -> 1; FE.W8 -> 8; FE.W16 -> 16; FE.W32 -> 32; FE.W64 -> 64 :: Integer }
    -- (a single in the low half: what makes one)
    single x = case x of { FE.Un (FE.FpTo f) _ -> f `elem` [FE.F64ToF32, FE.S64ToF32, FE.F32Sqrt]; _ -> False }
    -- the bits, as the float they are
    bits = (\t -> "as_f" ++ show n ++ "(" ++ t ++ ")") <$> exactly n (if wOf e > n then FE.Trunc (fw n) e else e)
    fw k = if k == 32 then FE.W32 else FE.W64
    exactly k x = guard (wOf x == k) >> (strip . cText ctx . pe . exactP ib (toInteger k) <$> prE (cfgOf ctx) x)
    -- (as a signed number: as it is where its type is signed, or where it
    -- is below 2^63, of all its 64 bits right, so of that value)
    int64 x = guard (wOf x == 64) >> ((\p -> paren (cText ctx (pe (if signedTy (pt p) || not (pneg p) && pw p < 64 then p else asSigned ib 64 p)))) <$> prE (cfgOf ctx) x)
    signedTy t = case t of { Ty sg k -> sg && k <= 64 }
    ib = toInteger (rmIntBits (cxRm ctx))
    -- (a name, a number, a call need none)
    paren t = let t' = strip t in if closed t' then t' else "(" ++ t' ++ ")"
    closed t
      | '(' : t1 <- t, (ty, ')' : rest) <- span (\c -> isAlphaNum c || c == '_') t1, "_t" `isSuffixOf` ty = closed rest   -- a cast
      | take 1 t == "(", strip t /= t = True                                  -- one group
      | otherwise = case span (\c -> isAlphaNum c || c `elem` "_.") t of
          (w, rest) -> not (null w) && (null rest || take 1 rest == "(" && strip rest /= rest)

-- | A float's place by its name: where the formal printer names it only
-- if it may name objects that hold floats.
fltPlace :: Ctx -> FE.W -> FE.Expr -> Maybe String
fltPlace ctx w a = strip . cText ctx <$> fltPlaceE ctx w a

-- | As 'fltPlace', the place.
fltPlaceE :: Ctx -> FE.W -> FE.Expr -> Maybe CE
fltPlaceE ctx w a = do
  pa <- prMem (cfgWith True ctx) w a
  guard (named (pe pa))
  let t = strip (cText ctx (pe pa))
  case prMem (cfgOf ctx) w a of
    Just pn | strip (cText ctx (pe pn)) == t -> Nothing
    _ -> Just (pe pa)
  where
    ib = toInteger (rmIntBits (cxRm ctx))
    named x = case x of { EGlob{} -> True; EPAt{} -> True; EIx{} -> True; EPIx{} -> True; _ -> False }

-- | The width of a float: 32 or 64 bits.
fpW :: FE.W -> Maybe Int
fpW w = case w of { FE.W32 -> Just 32; FE.W64 -> Just 64; _ -> Nothing }

-- | The low n bits of a value.
low :: Int -> Expr -> Expr
low n e = Bin And e (Const (2 ^ n - 1))

-- | A number given to a variable, which may be a pointer.
given :: Ctx -> String -> P -> String
given ctx v t = maybe (asKind (kindOfVar ctx v) (cxBits ctx v) t) (`toPointer` pTxt t) (M.lookup v (cxPointers ctx))

-- | What a call returns. A function known to the program is declared, and
-- returns a float in a register for floats.
callValue :: Ctx -> Stmt -> P
callValue ctx s = case s of
  Call t _ _ ((r, _) : _) | [r'] <- (case t of { Const g -> cxRets ctx (fromInteger g); _ -> [r] }), resultKind ctx r' == Floating -> bitsOfFloat (cxBits ctx r) (callText ctx s)
  Call _ _ _ ((r, _) : _) -> varP (cxInt ctx) (callText ctx s) (cxBits ctx r)
  _ -> varP (cxInt ctx) (callText ctx s) 64

-- | A value for a variable, a place in memory or a result of this kind.
kindly :: Ctx -> Kind -> Int -> Expr -> String
kindly ctx k n e = case k of
  Unsigned | Just f <- codeConst ctx n e -> codeAddress ctx f
  Floating -> refused
  _ -> cValN ctx n e

-- | As 'kindly', a float by the float printer where it has the value typed.
kindlyT :: Ctx -> Kind -> Int -> Expr -> Maybe FE.Expr -> String
kindlyT ctx k n e mfe
  | Floating <- k, Just fe <- mfe, declared ctx fe, Just w <- feW n >>= fpW, Just t <- fltVal ctx w fe = strip t
  | otherwise = kindly ctx k n e

asKind :: Kind -> Int -> P -> String
asKind k n t = strip (if k == Floating then asFloat n t else pTxt t)

kindOfVar :: Ctx -> String -> Kind
kindOfVar ctx v = M.findWithDefault Unsigned v (cxKinds ctx)

-- | The kind of a result or an argument in this register.
resultKind :: Ctx -> String -> Kind
resultKind ctx = passedKind (cxRm ctx)

-- | What a function takes or returns in a register is of the kind the
-- calling convention says: the function and its callers are printed apart,
-- and this is what both know.
passedKind :: RegModel -> String -> Kind
passedKind rm r = if rmFloatReg rm r then Floating else Unsigned

-- | How a function returns more than one register.
data Returned
  = Whole               -- ^ one integer in two registers ('rmPair')
  | Several ![String]   -- ^ these registers, in a struct (@fw_ret@)

-- | A call to a function returning several registers. What a function known
-- returns is the same for all its callers; of one that is not, what this
-- caller reads says it.
multiRet :: Ctx -> Stmt -> Maybe Returned
multiRet ctx s = case s of
  Call (Const g) _ _ _ | rs@(_ : _ : _) <- cxRets ctx (fromInteger g) ->
    Just (if isPair (cxRm ctx) rs then Whole else Several rs)
                       | otherwise -> Nothing
  Call _ _ _ rs | any ((`elem` pairSecond (cxRm ctx)) . fst) rs -> Just Whole
  _ -> Nothing

-- | One result register of what such a call returned.
resultFrom :: Ctx -> Returned -> String -> String -> Maybe P
resultFrom ctx m t r = case m of
  Several rs -> (\i -> varP (cxInt ctx) (t ++ ".r[" ++ show i ++ "]") 64) <$> lookup r (zip rs [0 :: Int ..])
  Whole | Just (lo, hi) <- rmPair (cxRm ctx), r `elem` [lo, hi] ->
            let n = cxBits ctx lo
            in Just (if r == lo then P ("(" ++ ctype n ++ ")" ++ t) (promoted (cxInt ctx) n) False n
                                else P ("(" ++ t ++ " >> " ++ show n ++ ")") u64T False n)
        | otherwise -> Nothing

callText :: Ctx -> Stmt -> String
callText ctx (Call t _ args res) = callee t ++ "(" ++ intercalate ", " (zipWith arg typedArgs args) ++ ")"
  where
    callee (Const a) = "sub_" ++ showHex a ""
    callee e         = "(*(" ++ retT ++ " (*)(" ++ argTs ++ "))" ++ operand (fromMaybe (cExpr ctx (pointer e)) (cxTgtT ctx >>= exactText ctx . pointerT)) ++ ")"
    -- (what the cast applies to: a name, or the whole text in parentheses)
    operand t = let t' = strip t in if not (null t') && all (\c -> isAlphaNum c || c == '_') t' then t' else "(" ++ t' ++ ")"
    -- (as 'pointer', typed)
    pointerT fe = case (rmCodeBits (cxRm ctx), fe) of
      (0, _) -> fe
      (b, FE.Bin FE.And p (FE.Const _ m)) | m == 2 ^ rmAddrBits (cxRm ctx) - 1 - toInteger b -> p
      (b, _) -> FE.Bin FE.Or fe (FE.Const (FE.widthOf fe) (toInteger b))
    -- The parameters' types: without them C passes a float as a double, and
    -- a value by its own type, which says where it is passed (a pointer in
    -- a register for pointers only).
    argTs | null args = "void"
          | otherwise = intercalate ", " (zipWith (\fe (r, _) -> argType fe r) typedArgs args)
    argType fe r
      | inPointerReg r = "void *"
      | otherwise      = stype (resultKind ctx r) (argBits fe r)
    inPointerReg r = r `elem` rmPointerArgs (cxRm ctx)
    -- the pointer that leads to this address
    pointer e = case (rmCodeBits (cxRm ctx), e) of
      (0, _) -> e
      (b, Bin And p (Const m)) | m == 2 ^ rmAddrBits (cxRm ctx) - 1 - b -> p
      (b, _) -> Bin Or e (Const b)
    retT = case res of
      _ | Just Whole <- multiRet ctx (Call t [] args res) -> ctype 64
      ((r, _) : _) -> stype (resultKind ctx r) (cxBits ctx r)
      []           -> "void"
    -- (the arguments as they were typed, where the statement printed has them)
    typedArgs = if length (cxArgT ctx) == length args then map Just (cxArgT ctx) else repeat Nothing
    arg fe (r, e)
      -- (which register it is, where the place among the arguments does not say)
      | all (`elem` concat (concat (rmArgOrder (cxRm ctx)))) (usualArgs (cxRm ctx)) = passing fe r e
      | otherwise                   = "/*" ++ paramName r ++ "*/ " ++ passing fe r e
    passing fe r e
      | resultKind ctx r == Floating = kindlyT ctx Floating (argBits fe r) e fe
      | Nothing <- typed r, Just f <- codeConst ctx (argBits fe r) e = codeAddress ctx f
      | indirect, inPointerReg r = case e of
          RegE v | M.member v (cxPointers ctx) -> "(void *)" ++ v
          _ -> "(void *)(uintptr_t)(" ++ fromMaybe (cValN ctx (argBits fe r) e) (fe >>= exactText ctx) ++ ")"
      | otherwise = maybe (value fe (argBits fe r) e) (\l -> asPointerT ctx l e fe) (typed r)
    -- A function pointer has no parameter types to convert to: a 64-bit
    -- expression for a 32-bit register would be passed as 64 bits, on a
    -- 32-bit machine in other registers. (And an int where it has 16 bits
    -- would not be passed as 32.)
    typed r = case t of { Const g -> cxParam ctx (fromInteger g) (paramName r); _ -> Nothing }
    indirect = case t of { Const _ -> False; _ -> True }
    value fe n e = case t of
      Const _ -> fromMaybe (cValN ctx n e) (fe >>= formal n e)
      -- (through the cast to the function's type: converted to the parameter's)
      _ | Just v <- fe >>= formal n e -> v
        | otherwise -> cValN ctx n e
    -- (through a pointer a stack argument has its own width, which says
    -- where the next one is; a callee known by name converts it)
    argBits fe r
      | not (isStackArg r) = cxBits ctx r
      | indirect           = maybe 64 (fromInteger . wB) fe
      | otherwise          = 64
    -- (converted to the parameter's type, as an assignment is: by the formal
    -- printer where it can)
    formal n e fe
      | noPtrSym, wB fe <= c, declared ctx fe
      = (strip . cText ctx . pe . (if wB fe < c then exactP ib (wB fe) else id) <$> prE (cfgOf ctx) fe) >>= units ctx
      | otherwise = Nothing
      where c = toInteger (cWidth n)
            noPtrSym = case e of { Const k | Just _ <- rmPtrSym (cxRm ctx) k -> False; _ -> True }
    ib = toInteger (rmIntBits (cxRm ctx))
callText _ _ = ""

-- | The address of an element of an array from the notes, as a pointer.
knownElement :: Ctx -> Integer -> Maybe (String, KnownArray)
knownElement ctx k = case inKnown (cxUnit ctx) (cxKnown ctx) k of
  Just (a, i) -> Just (let name = arrayName (cxArrays ctx) (kaBase a) (kaBits a) in if i == 0 then name else "&" ++ name ++ "[" ++ show i ++ "]", a)
  Nothing     -> Nothing

-- | What is at an address, as a pointer to it.
addressText :: Ctx -> Integer -> MemSym -> String
addressText ctx k s = case s of
  MemIO p  -> p
  MemVar _ -> maybe (placeText ctx k (Just s)) fst (knownElement ctx k)

-- | The address of a global: by its name where the function declares it.
placeText :: Ctx -> Integer -> Maybe MemSym -> String
placeText ctx k s = case s of
  Just (MemVar v) | Just _ <- declaredAs (cxGlobals ctx) v -> '&' : v
  _ -> "0x" ++ showHex k ""

-- | A value of which only the low nd bits are kept (an assignment to an
-- nd-bit variable, an nd-bit store, an nd-bit argument).
cValN :: Ctx -> Int -> Expr -> String
-- (An address is a number here, so a pointer is converted.)
cValN ctx _ (Const k) | Just s <- rmPtrSym (cxRm ctx) k =
  "(uint" ++ show (cWidth (rmAddrBits (cxRm ctx))) ++ "_t)" ++ addressText ctx k s
cValN _ _ _ = refused

cLval :: Ctx -> Expr -> Int -> String
cLval ctx (Const a) n | a >= 0 = case rmMemSym (cxRm ctx) a n of
  Just (MemIO nm)  -> nm
  Just (MemVar nm)
    | declaredAs (cxGlobals ctx) nm == Just n -> nm
  s -> "*(volatile " ++ ctype n ++ " *)" ++ placeText ctx a s
cLval _ _ _ = refused

-- | What the formal printer refuses (its premises do not hold, or a form it
-- has no case for): no text, and C that does not compile, so that a round
-- trip finds it. (The corpus has none.)
refused :: String
refused = "FW_REFUSED"

-- | The kind that what 'cLval' prints has.
kindAt :: Ctx -> Expr -> Int -> Kind
kindAt ctx (Const a) n | a >= 0 = case rmMemSym (cxRm ctx) a n of
  Just (MemVar nm) | declaredAs (cxGlobals ctx) nm == Just n -> kindOfVar ctx nm
  _ -> Unsigned
kindAt ctx e n
  | Just (r, _, o) <- fieldAccess (cxRm ctx) (cxUnit ctx) (cxRecords ctx) e n = fieldKind (cxFloatAt ctx) r o n
  | Just (k, _) <- arrayAccess (cxRm ctx) (cxUnit ctx) e n = elementKind (cxKnown ctx) (cxFloatAt ctx) k n
  | Just (_, k) <- throughPointer ctx e n = k
  | otherwise = Unsigned

-- | The C type of a value of the given width: the narrowest of the C
-- fixed-width types that holds it (a 1-bit flag is a uint8_t).
stype :: Kind -> Int -> String
stype k bits = case k of
  Floating -> if bits == 32 then "float" else "double"
  Signed   -> "int" ++ show (cWidth bits) ++ "_t"
  Unsigned -> ctype bits

ctype :: Int -> String
ctype bits = "uint" ++ show (cWidth bits) ++ "_t"

-- | The width of 'ctype'.
cWidth :: Int -> Int
cWidth bits = head ([ n | n <- [8, 16, 32], bits <= n ] ++ [64])

-- ---------------------------------------------------------------------------
-- Expressions: C text with the IR's meaning
--
-- The IR's meaning ('Disasm.IR.Eval') is that every value is a 64-bit
-- pattern. C instead computes in the operands' promoted types (int,
-- unsigned, 64-bit) and may overflow, wrap at 32 bits, or shift past the
-- width (undefined). So every printed subexpression carries its C type and
-- a bound on its value, and the invariant
--
--     (uint64_t)(the C value) == the IR value,  with no undefined behaviour
--
-- is kept at each operator: an operation is printed in its natural C type
-- when the bound proves C computes the same value there (small firmware
-- arithmetic stays readable), and otherwise one operand is widened to
-- uint64_t first, which makes C compute modulo 2^64 like the IR. Checked
-- by property P3 (random expressions compiled with UBSan against Eval).
-- ---------------------------------------------------------------------------

-- | A C arithmetic type after integer promotion: signedness and width
-- (int, unsigned, int64_t, uint64_t).
data CT = CT { ctSigned :: !Bool, ctBits :: !Int }
  deriving Eq

u64T :: CT
u64T = CT False 64

-- | A printed subexpression. If not 'pNeg' its C value v satisfies
-- 0 <= v < 2^pW; if 'pNeg' it may be negative, in pW-bit signed range.
-- The bound is of the C value, also when only its low bits are right (under
-- a demand, see 'cP'): masks and casts are left out because of it.
data P = P { pTxt :: String, pTy :: !CT, pNeg :: !Bool, pW :: !Int }

-- | The type int, of the given width, and int32_t.
--
-- Where int has 16 bits ('rmIntBits'), what is printed has the same value
-- where it has 32: the round trips compile it there. A uint16_t is then
-- unsigned on the one and an int on the other, the type @CT False 16@. The
-- two agree on what such a value is added to and compared with as long as no
-- operand is negative and no result takes more than 16 bits ('cap'), and on
-- its low 16 bits in any case ('low16').
intT :: Int -> CT
intT = CT True

-- | The type of a variable or load of n bits, after promotion.
promoted :: Int -> Int -> CT
promoted ib n | n < ib    = intT ib
              | otherwise = CT False (cWidth n)

-- | A register, local or named global.
variable :: RegModel -> (String -> Int) -> Expr -> Maybe (String, Int)
variable rm bits e = case e of
  RegE r -> Just (r, bits r)
  MemE (Const a) n | a >= 0, Just (MemVar nm) <- rmMemSym rm a n -> Just (nm, n)
  _ -> Nothing

-- | How each variable is used: up for a read that takes it as signed, down
-- for one that needs its zero-extended value. (A read of no more than its
-- own bits, an assignment or a comparison with a constant for equality
-- prints the same either way.) Declaring by the majority only moves casts:
-- every read is printed for the type the variable has ('readP'). And the
-- same for other places in memory.
signVotes :: RegModel -> (String -> Int) -> [PC] -> (M.Map String Int, [(Expr, Int)])
signVotes rm bits cs = (M.fromListWith (+) [ (v, k) | (Left v, k) <- votes ], [ (e, k) | (Right e, k) <- votes ])
  where
    votes = concatMap piece cs
    piece c = case c of
      PStmt s      -> stmt (tsS s)
      PIf e a b    -> cond e ++ concatMap piece a ++ concatMap piece b
      PLoop k b    -> loop k ++ concatMap piece b
      PIfGoto e _  -> cond e
      PIfBreak e   -> cond e
      PRet rs _    -> concat [ at (if isStackArg r then 64 else bits r) e | (r, e) <- rs ]
      PSwitch (TExpr e _) _  -> at 64 e
      PRetCall s   -> stmt (tsS s)
      PSwitchS (TExpr e _) arms -> at 64 e ++ concatMap (concatMap piece . snd) arms
      _            -> []
    stmt s = case s of
      Set r e         -> at (bits r) e
      Store a n e     -> at (rmAddrBits rm) a ++ at n e
      Call t _ args _ -> at (rmAddrBits rm) t ++ concat [ at (if isStackArg r then 64 else bits r) e | (r, e) <- args ]
      _               -> []
    loop k = case k of
      PDoWhile e -> cond e
      PWhile e   -> cond e
      PFor a e b -> stmt (tsS a) ++ cond e ++ stmt (tsS b)
      PForever   -> []
    cond = concatMap (either (stmt . tsS) (\(TExpr x _) -> at 64 x)) . condParts
    address = at (rmAddrBits rm)
    at :: Int -> Expr -> [(Either String Expr, Int)]
    at nd e = case e of
      _ | Just (v, n) <- variable rm bits e -> [ (Left v, -1) | nd > n ]
      MemE a n -> [ (Right e, -1) | nd > n ] ++ address a
      Un op a
        | Just n <- lookup op [(SExt8, 8), (SExt16, 16), (SExt32, 32), (SExt64, 64)] -> signed n a
        | otherwise -> at (if op `elem` [Neg, Inv] then nd else 64) a
      Bin op a b
        | op `elem` [Eq, Ne], Const _ <- b, Just _ <- variable rm bits a -> []
        | op `elem` [Eq, Ne], Const _ <- b, MemE x _ <- a -> address x
        | op `elem` [Lt, Gt, Le, Ge] -> signed 64 a ++ signed 64 b
        | Just n <- lookup op [(Sar16, 16), (Sar32, 32), (Sar64, 64)] -> signed n a ++ at 64 b
        | op `elem` [SDiv, SMod] -> signed 32 a ++ signed 32 b
        | op `elem` [SDiv64, SMod64] -> signed 64 a ++ signed 64 b
        | And <- op, Const m <- b, m > 0 -> at (min nd (bitLen m)) a
        | op == Shl -> at nd a ++ at 64 b
        | modular op -> at nd a ++ at nd b
        | otherwise -> at (lowBits op) a ++ at 64 b
      Sel c a b -> at 64 c ++ at nd a ++ at nd b
      _ -> []
    signed n e = case variable rm bits e of
      Just (v, m) | m == n, m `elem` [8, 16, 32, 64] -> [(Left v, 1)]
      Nothing | MemE a m <- e, m == n, m `elem` [8, 16, 32, 64] -> (Right e, 1) : address a
      _ -> at n e

-- | What says that something is a float, or is not: up for an operand or a
-- result of a float operation, down for any other. Copies, loads and
-- stores say nothing, but what they are from or to does.
data FloatVotes = FloatVotes
  { fvNamed    :: M.Map String Int                     -- ^ variables, locals and globals
  , fvInArrays :: M.Map (Integer, Integer, Int) Int    -- ^ as 'gFloatAt'
  , fvOthers   :: [(Expr, Int)]                        -- ^ other places in memory
  }

-- | (Given the parameters, and each function's result registers.)
floatVotes :: RegModel -> (String -> Int) -> Int -> [String] -> [(Word64, [String])] -> Word64 -> [PC] -> FloatVotes
floatVotes rm bits unitBits params results entry cs = FloatVotes
  { fvNamed    = named
  , fvInArrays = M.fromListWith (+) [ (k, v) | (e, v) <- votes, Just k <- [inArray e] ]
  , fvOthers   = [ x | x@(e, _) <- votes, isNothing (var e), isNothing (inArray e) ] }
  where
    var e = case variable rm bits e of { Just (v, n) | float n -> Just v; _ -> Nothing }
    float n = n `elem` [32, 64]
    inArray e = case e of
      MemE a n | float n -> case stridedAccess rm unitBits a n of
        Just (k, s, _) -> Just (s, k, n)
        Nothing -> (\(k, _) -> (0, k, n)) <$> arrayAccess rm unitBits a n
      _ -> Nothing
    own = [ (RegE r, 1) | r <- params, rmFloatReg rm r ] ++ concat [ integer e | c <- cs, e <- loose c ] ++ concatMap given' (concatMap stmtsOf cs) ++ concatMap returned (concatMap flat cs)
    votes = own ++ concat [ [ (b, 1) | isFloat a ] ++ [ (a, 1) | isFloat b ] | (a, b) <- copies ]
      where isFloat e = maybe False (`S.member` floats) (var e)
    -- through the copies, until nothing more is one
    floats = grow (S.fromList [ v | (v, n) <- M.toList (count own), n > 0 ])
    grow fs = if fs' == fs then fs else grow fs'
      where fs' = S.union fs (S.fromList [ v | (v, n) <- M.toList (count (own ++ concat [ [ (b, 1) | in' a ] ++ [ (a, 1) | in' b ] | (a, b) <- copies ])), n > 0 ])
            in' e = maybe False (`S.member` fs) (var e)
    named = count votes
    count xs = M.fromListWith (+) [ (v, n) | (e, n) <- xs, Just v <- [var e] ]
    copies = [ (a, b) | s <- concatMap stmtsOf cs, (a, e) <- target s, b <- leaves e ]
    target s = case s of
      Set r e     -> [(RegE r, e)]
      Store a n e -> [(MemE a n, e)]
      _           -> []
    leaves e = case e of
      RegE _    -> [e]
      MemE _ _  -> [e]
      Sel _ a b -> leaves a ++ leaves b
      _         -> []
    given' s = case s of
      Call t _ args _ -> integer t ++ concat [ if rmFloatReg rm r then floating (bits r) e else neutral e | (r, e) <- args ] ++ result t s
      _ -> concat [ (case a of { MemE x _ -> integer x; _ -> [] }) ++ reads' a e | (a, e) <- target s ]
    result t s = case (t, s) of
      (Const g, Call _ _ _ [(_, v)]) | Just [r] <- lookup (fromInteger g) results, rmFloatReg rm r -> [(RegE v, 1)]
                                     | otherwise -> []
      (_, Call _ _ _ [(r, v)]) | rmFloatReg rm r -> [(RegE v, 1)]
      _ -> []
    returned c = case c of
      PRet [(r, e)] _ | Just [_] <- lookup entry results -> if rmFloatReg rm r then floating (bits r) e else neutral e
      PRet rs _ -> concatMap (neutral . snd) rs
      PSwitch (TExpr e _) _ -> integer e
      PSwitchS (TExpr e _) _ -> integer e
      _ -> []
    -- the expressions of conditions
    loose c = case c of
      PIf e a b       -> tests e ++ concatMap loose (a ++ b)
      PLoop k b       -> (case k of { PDoWhile e -> tests e; PWhile e -> tests e; PFor _ e _ -> tests e; PForever -> [] }) ++ concatMap loose b
      PIfGoto e _     -> tests e
      PIfBreak e      -> tests e
      PSwitchS _ arms -> concatMap (concatMap loose . snd) arms
      _               -> []
    tests e = [ x | Right (TExpr x _) <- condParts e ]
    flat c = c : case c of
      PIf _ a b       -> concatMap flat (a ++ b)
      PLoop _ b       -> concatMap flat b
      PSwitchS _ arms -> concatMap (concatMap flat . snd) arms
      _               -> []
    -- a value that goes to a place: what it is, the place is
    reads' to e = [ (to, v) | v <- made e ] ++ neutral e
    made e = case e of
      Bin (Fp _ _) _ _ -> [1]
      Un (FpTo f) _ | f `elem` [F32ToF64, F64ToF32, S64ToF32, S64ToF64] -> [1]
      Sel _ a b -> made a ++ made b
      RegE _ -> []
      MemE _ _ -> []
      Const _ -> []
      Unk _ -> []
      _ -> [-1]
    neutral e = case e of
      RegE _    -> []
      MemE a _  -> integer a
      Sel c a b -> integer c ++ neutral a ++ neutral b
      _         -> integer e
    integer e = case e of
      RegE _   -> [(e, -1)]
      MemE a _ -> (e, -1) : integer a
      Bin (Fp n _) a b   -> floating n a ++ floating n b
      Bin (FpIs n _) a b -> floating n a ++ floating n b
      Un (FpTo f) a -> case f of
        F32ToF64 -> floating 32 a
        S64ToF32 -> integer a
        S64ToF64 -> integer a
        _        -> floating 64 a
      Bin _ a b -> integer a ++ integer b
      Un _ a    -> integer a
      Sel c a b -> integer c ++ integer a ++ integer b
      _         -> []
    floating n e = case e of
      RegE r   | bits r == n -> [(e, 1)]
      MemE a m | m == n -> (e, 1) : integer a
      Sel c a b -> integer c ++ floating n a ++ floating n b
      _ -> integer e

varP :: Int -> String -> Int -> P
varP ib t n = P t (promoted ib n) False (min 64 n)

bitLen :: Integer -> Int
bitLen k = length (takeWhile (> 0) (iterate (`div` 2) k))

-- | How many low bits of its left operand a non-modular operator reads.
lowBits :: BinOp -> Int
lowBits op = case op of
  Sar16 -> 16
  Sar32 -> 32
  SDiv  -> 32
  SMod  -> 32
  Fp n _ -> n
  FpIs n _ -> n
  _     -> 64

modular :: BinOp -> Bool
modular op = op `elem` [Add, Sub, Mul, And, Or, Xor, Shl]

-- | The width of int on the machine.
cxInt :: Ctx -> Int
cxInt = rmIntBits . cxRm

cExpr :: Ctx -> Expr -> String
cExpr _ _ = refused

-- | A float is held as its bits: what computes one is wrapped in a function
-- that gives them, and where a float is needed that is taken off again.
bitsOfFloat :: Int -> String -> P
bitsOfFloat n t = P (fpBits n ++ "(" ++ strip t ++ ")") (if n == 32 then CT False 32 else u64T) False n

asFloat :: Int -> P -> String
asFloat n a
  | Just t <- stripPrefix (fpBits n) (pTxt a), inner@(_ : _) <- strip t, inner /= t = if closed inner then inner else "(" ++ inner ++ ")"
  | Just k <- litVal (plainLit (pTxt a)), Just l <- fpLiteral n k = if take 1 l == "-" then "(" ++ l ++ ")" else l
  | otherwise = "as_f" ++ show n ++ "(" ++ strip (pTxt a) ++ ")"
  where
    -- needs no parentheses beside an operator: a name, a number, a call, a
    -- field, or one of these converted
    closed t | Just t' <- cast t = closed t'
             | (w, rest) <- span (\c -> isAlphaNum c || c `elem` "_.") t = not (null w) && (null rest || "->" `isPrefixOf` rest && closed (drop 2 rest) || grouped rest)
    cast t = case [ t' | c <- ["(float)", "(double)", "(int32_t)", "(uint32_t)", "(int16_t)", "(uint16_t)", "(int64_t)", "(uint64_t)"], Just t' <- [stripPrefix c t] ] of { t' : _ -> Just t'; _ -> Nothing }
    grouped t = case t of { '(' : _ -> strip t /= t; '[' : _ -> take 1 (reverse t) == "]" && ']' `notElem` init t; _ -> False }

-- | A number without its C suffix.
plainLit :: String -> String
plainLit = takeWhile (`notElem` "uUL")

fpBits :: Int -> String
fpBits n = "as_u" ++ show n

litVal :: String -> Maybe Integer
litVal t = case t of
  ('0' : 'x' : h) | not (null h), all (`elem` "0123456789abcdef") h -> Just (fst (head (readHex h)))
  _ | not (null t), all (`elem` "0123456789") t -> Just (read t)
  _ -> Nothing

-- | Print one expression as C (for tests): variable widths from the
-- function given.
-- | The float printer for a context with these variables (for the test
-- suite): what the formal printer's 'pFlt' is.
fltFor :: RegModel -> (String -> Int) -> M.Map String Kind -> FE.Expr -> Maybe Flt
fltFor rm bits kinds = fltOf (Ctx rm noneDeclared 8 M.empty [] kinds S.empty M.empty bits (const []) M.empty (const Nothing) (\_ _ -> Nothing) (const False) (Known [] []) [] Nothing)

-- | Memory accesses (address, width) as lvalues, with the declarations they
-- need (for the test suite): the declarations from the lowered addresses,
-- the lvalues by the formal printer, of the addresses typed by @typed@.
printAccesses :: Valid -> RegModel -> (String -> Int) -> M.Map String Kind -> Int -> (Expr -> Maybe FE.Expr) -> [(Expr, Int)] -> ([String], [String])
printAccesses notes rm bits kinds unitBits typed as0 = (recordDecls unitBits S.empty (recordsIn rm unitBits recs es (map lval as)) ++ arrayDecls known S.empty arrs, map lval as)
  where
    lval (a, n) = fromMaybe refused (feW n >>= \w -> typed a >>= \fa -> prE (cfgOf ctx) (FE.MemE w fa) >>= units ctx . strip . cText ctx . pe)
    ib = toInteger (rmIntBits rm)
    as   = [ (structAddr rm unitBits known n a, n) | (a, n) <- as0 ]
    known = knownFrom notes
    es   = [ MemE a n | (a, n) <- as ]
    recs = recordsOf unitBits (knRecords known) mempty { gStrided = stridedIn rm unitBits es }
    arrs = arraysOf rm unitBits known recs es
    ctx  = Ctx rm noneDeclared unitBits arrs recs kinds S.empty M.empty bits (const []) M.empty (const Nothing) (\_ _ -> Nothing) (const False) known [] Nothing

cCond :: Ctx -> Expr -> String
cCond = cExpr

strip :: String -> String
strip str = case str of
  s@('(' : '{' : _) -> s                     -- a GNU statement expression
  s@('(' : _) | balanced (init (tail s)) -> init (tail s)
  s -> s
  where
    balanced = go (0 :: Int)
    go n [] = n == 0
    go n (c:cs) | c == '(' = go (n + 1) cs
                | c == ')' = n > 0 && go (n - 1) cs
                | otherwise = go n cs

hexA :: Word64 -> String
hexA = flip showHex ""
