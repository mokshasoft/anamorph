-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs, RankNTypes #-}
-- | The C printer. It reads the structurer's typed C tree lowered into its
-- own form ('PC': every expression a 64-bit pattern, as "Disasm.IR"
-- defines them), and prints each expression in C types chosen from the
-- bits the context reads.
module Disasm.Decompile.Print
  ( Ctx(..)
  , PC
  , lowerC
  , render
  , Globals(gSizes, gVotes)
  , globalsOf
  , recordsOf
  , structRecords
  , intoStructs
  , recordsIn
  , recordDecls
  , usedRegs
  , cExprs
  , arraysOf
  , arrayDecls
  , frameStorage
  , ioRead
  , cWidth
  , ctype
  , stype
  , signVotes
  , hexA
  , printExpr
  , printExprN
  , printAccesses
  ) where

import           Data.List (intercalate, stripPrefix)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG (Cases, Label(Default, Is), labelled)
import           Disasm.Decompile.Cond (Cond(After, Both, OneOf, Test), condParts, mapCond)
import           Disasm.Decompile.Expr (regsOf)
import           Disasm.Decompile.Flow (lowerStmtS)
import           Disasm.Decompile.Frame (isStackArg)
import           Disasm.Decompile.Structure
  ( C
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CStmt,
          CSwitch, CSwitchS )
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64, SDiv, SDiv64,
          Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod, UMulHi64, Xor )
  , Expr(Bin, Const, MemE, RegE, Sel, Un, Unk)
  , MemSym(MemIO, MemVar)
  , RegModel(rmAddrBits, rmArgsPositional, rmCodeBits, rmMemSym, rmPtrSym)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(Clz64, Ctz64, Inv, Neg, Not, Popcnt, SExt16, SExt32, SExt64, SExt8)
  , simplifyE
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T
import           Disasm.Notes
  ( Field(fdName, fdOffset, fdType)
  , GlobalNote(gnType)
  , Notes(nGlobals, nStructs)
  , Struct(stFields, stSize)
  , Type(Structs)
  , Valid
  , scalarBits
  , scalarSigned
  , validNotes
  )
import           Numeric (readHex, showHex)

-- | Storage for a stack frame kept as memory: a buffer covering every
-- offset from sp0 that is accessed, and every offset the stack pointer
-- takes (the frame the function allocates, which it may also reach
-- through a pointer: @lea rax, [rbp-0x66]@ then @[rax-0xa]@ in a loop),
-- and sp0 pointing into it.
frameStorage :: Int -> Bool -> (Integer, Integer) -> [Expr] -> [String]
frameStorage unitBits down (spLo, spHi) es
  | null offs = []
  | otherwise =
      [ elemT ++ " frame[0x" ++ showHex size "" ++ "];  /* the stack frame; sp0 = stack pointer on entry */"
      , "uintptr_t sp0 = (uintptr_t)&frame[0x" ++ showHex (negate lo) "" ++ "];" ]
  where
    elemT = if unitBits == 8 then "uint8_t" else "uint" ++ show unitBits ++ "_t"
    offs  = [ (k, n) | e <- es, x <- universeE e, Just (k, n) <- [access x] ]
    access x = case x of
      MemE a n | Just k <- off a -> Just (k, toInteger (max 1 (n `div` unitBits)))
      _ | Just k <- off x -> Just (k, 1)
      _ -> Nothing
    -- offsets are 64-bit patterns (constant folding wraps): read as signed
    off a = case a of
      RegE "sp0" -> Just 0
      Bin Add (RegE "sp0") (Const k) -> Just (signed64 k)
      Bin Sub (RegE "sp0") (Const k) -> Just (negate (signed64 k))
      _ -> Nothing
    signed64 k = let m = k `mod` 2 ^ (64 :: Int) in if m >= 2 ^ (63 :: Int) then m - 2 ^ (64 :: Int) else m
    lo0  = minimum (0 : spLo : [ k | (k, _) <- offs ])
    hi0  = maximum (0 : spHi : [ k + n | (k, n) <- offs ])
    lo   = if down then lo0 - (lo0 `mod` 16) else lo0
    size = (hi0 - lo + 15) `div` 16 * 16

-- | An address as a sum: its terms and its constant part, modulo the
-- CPU's address size (masks that keep every address bit drop out).
addrSum :: RegModel -> Expr -> ([Expr], Integer)
addrSum rm a0 = let (ts, k) = go a0 in (ts, k `mod` size)
  where
    size = 2 ^ rmAddrBits rm :: Integer
    go a = case a of
      Const k   -> ([], k)
      Bin Add x y -> let { (s, j) = go x; (t, k) = go y } in (s ++ t, j + k)
      Bin Sub x (Const k) -> let (s, j) = go x in (s, j - k)
      Bin And x (Const m) | m `mod` size == size - 1 -> go x
      _         -> ([a], 0)

-- | An access to an array at a fixed address: the address of element 0 and
-- the index, when the variable part of the address is a whole number of
-- elements. (A small constant is an offset from a pointer, not an array's
-- address: RAM starts at 0 on some chips.)
--
-- It prints as @arr_8000[i]@, where @arr_8000@ is a macro for the address
-- as a pointer. Declaring an @extern@ array instead would be wrong C: a
-- compiler takes it for an object apart from every other global, and the
-- same memory is also accessed under other names (@arr_8000[0x50]@ is
-- @g_8050@).
arrayAccess :: RegModel -> Int -> Expr -> Int -> Maybe (Integer, Expr)
arrayAccess rm unitBits a n
  | k >= 0x1000, not (null ts), "sp0" `notElem` regsOf a, n >= unitBits, r == 0, k `mod` size == 0
  , Just (MemVar _) <- rmMemSym rm k n
  , Just is <- mapM element ts = Just (k, foldl1 (Bin Add) is)
  | otherwise = Nothing
  where
    (ts, k) = addrSum rm a
    (size, r) = toInteger n `divMod` toInteger unitBits
    element t
      | size == 1 = Just t
      | otherwise = case t of
          Bin Shl x (Const c) | c >= 0, c < 32, Just j <- over (2 ^ c) -> Just (times x j)
          Bin Mul x (Const c) | Just j <- over c -> Just (times x j)
          Bin Mul (Const c) x | Just j <- over c -> Just (times x j)
          _ -> Nothing
    over c = case c `divMod` size of { (j, 0) | c > 0 -> Just j; _ -> Nothing }
    times x j = if j == 1 then x else Bin Mul (Const j) x

-- | An array access that steps over more than its own element, @x * stride@
-- from a fixed address: the address, the stride (in address units) and x.
stridedAccess :: RegModel -> Int -> Expr -> Int -> Maybe (Integer, Integer, Expr)
stridedAccess rm unitBits a n = case (arrayAccess rm unitBits a n, addrSum rm a) of
  (Just (k, _), ([t], _)) -> case t of
    Bin Mul x (Const c) | wide c -> Just (k, c, x)
    Bin Mul (Const c) x | wide c -> Just (k, c, x)
    Bin Shl x (Const c) | c < 32, wide (2 ^ c) -> Just (k, 2 ^ c, x)
    _ -> Nothing
  _ -> Nothing
  where wide c = c > toInteger (n `div` unitBits) && c < 0x10000

-- | What the functions printed together say about memory, so that they all
-- declare it the same way: the widest access to each global, and the
-- strided accesses (stride, address, width).
data Globals = Globals
  { gSizes   :: M.Map String Int
  , gStrided :: S.Set (Integer, Integer, Int)
  , gVotes   :: M.Map String Int       -- ^ for being declared signed
  }

instance Semigroup Globals where
  Globals a b v <> Globals c d w = Globals (M.unionWith max a c) (S.union b d) (M.unionWith (+) v w)

instance Monoid Globals where
  mempty = Globals M.empty S.empty M.empty

globalsOf :: RegModel -> (String -> Int) -> Int -> [PC] -> Globals
globalsOf rm bits unitBits cs = Globals sizes (stridedIn rm unitBits (concatMap cExprs cs)) (M.intersectionWith const (signVotes rm bits cs) sizes)
  where sizes = globalSizes rm cs

stridedIn :: RegModel -> Int -> [Expr] -> S.Set (Integer, Integer, Int)
stridedIn rm unitBits es = S.fromList
  [ (s, k, n) | e <- es, MemE a n <- universeE e, Just (k, s, _) <- [stridedAccess rm unitBits a n] ]

-- | An array of records: its address, the stride, and the fields (offset
-- in address units, width in bits).
data Record = Record
  { recName :: !String, recBase :: !Integer, recStride :: !Integer, recFields :: ![(Integer, Int)]
  , recKnown :: !(M.Map Integer (String, Bool))  -- ^ from the notes: a field's name, and whether it is signed
  }

-- | The arrays of structs the notes give, with how many structs each has.
structRecords :: Valid -> [(Record, Integer)]
structRecords valid =
  [ ( Record (showHex a "") a (stSize s) [ (fdOffset f, scalarBits (fdType f)) | f <- stFields s ]
        (M.fromList [ (fdOffset f, (fdName f, scalarSigned (fdType f))) | f <- stFields s ])
    , count )
  | (a, g) <- M.toList (nGlobals notes), Just (Structs n count) <- [gnType g], Just s <- [M.lookup n (nStructs notes)] ]
  where notes = validNotes valid

-- | The address of an n-bit access, as 'intoStructs' has it.
structAddr :: Int -> [(Record, Integer)] -> Int -> Expr -> Expr
structAddr unitBits known n e = case e of
  Const a | (r, i, o) : _ <- [ (r, i, o) | (r, count) <- known, a >= recBase r
                                         , let (i, o) = (a - recBase r) `divMod` recStride r
                                         , i < count, (o, n) `elem` recFields r, recStride r > toInteger (n `div` unitBits) ]
    -> Bin Add (Bin Mul (Const i) (Const (recStride r))) (Const (recBase r + o))
  _ -> e

-- | An access to a field of a known struct at a fixed address, as the
-- access to an array of structs it is: @base + i * size + offset@. From
-- here on it is an access like any other to that array (declared, and its
-- sign counted, as one), not to a variable of its own.
intoStructs :: Int -> [(Record, Integer)] -> PC -> PC
intoStructs unitBits known = mapExprs go
  where
    go e = case e of
      MemE a n  -> MemE (place n (go a)) n
      Bin o a b -> Bin o (go a) (go b)
      Un o a    -> Un o (go a)
      Sel c a b -> Sel (go c) (go a) (go b)
      _         -> e
    place = structAddr unitBits known
    mapExprs f c = case c of
      PStmt s       -> PStmt (stmt f s)
      PIf e a b     -> PIf (cond f e) (map (mapExprs f) a) (map (mapExprs f) b)
      PLoop k b     -> PLoop (loop f k) (map (mapExprs f) b)
      PIfGoto e l   -> PIfGoto (cond f e) l
      PIfBreak e    -> PIfBreak (cond f e)
      PRet rs       -> PRet [ (r, f e) | (r, e) <- rs ]
      PSwitch e ts  -> PSwitch (f e) ts
      PRetCall s    -> PRetCall (stmt f s)
      PSwitchS e as -> PSwitchS (f e) [ (is, map (mapExprs f) b) | (is, b) <- as ]
      _             -> c
    cond f = mapCond (stmt f) f
    loop f k = case k of
      PDoWhile e -> PDoWhile (cond f e)
      PWhile e   -> PWhile (cond f e)
      PFor a e b -> PFor (stmt f a) (cond f e) (stmt f b)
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
  , let fs = clean [ (k - b, n) | (k, n) <- grp, units n > 0, (k - b) `mod` units n == 0, s `mod` units n == 0, k - b + units n <= s ]
  , length fs > 1 ]
  where
    units n = toInteger (n `div` unitBits)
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

-- | The records the code accesses.
recordsIn :: RegModel -> Int -> [Record] -> [Expr] -> [Record]
recordsIn rm unitBits rs es = M.elems (M.fromList
  [ ((recBase r, recStride r), r) | e <- es, MemE a n <- universeE e, Just (r, _, _) <- [fieldAccess rm unitBits rs a n] ])

-- | The address as a pointer to a struct with the fields at their offsets.
-- The struct has no tag: each function prints its declarations, and C allows
-- a macro to be repeated in a file, but not the definition of a tag.
recordDecls :: Int -> [Record] -> [String]
recordDecls unitBits rs = concat
  [ [ "#define " ++ recordName r ++ " ((struct { " ++ unwords (fields 0 (S.toList (S.fromList (recFields r)))) ++ " } *)0x" ++ showHex (recBase r) ")" ]
  | r <- rs, let
      fields at [] = pad at (recStride r)
      fields at ((o, n) : more) = pad at o ++ [stype (fieldSigned r o) n ++ " " ++ fieldName r o ++ ";"] ++ fields (o + toInteger (n `div` unitBits)) more ]
  where
    pad at o | o > at    = ["uint" ++ show unitBits ++ "_t pad" ++ showHex at "" ++ "[" ++ show (o - at) ++ "];"]
             | otherwise = []

recordName :: Record -> String
recordName r = "rec_" ++ recName r

fieldName :: Record -> Integer -> String
fieldName r o = maybe ('f' : showHex o "") fst (M.lookup o (recKnown r))

fieldSigned :: Record -> Integer -> Bool
fieldSigned r o = maybe False snd (M.lookup o (recKnown r))

-- | The arrays the code accesses (but not as a record's field): address,
-- and the element widths used.
arraysOf :: RegModel -> Int -> [Record] -> [Expr] -> M.Map Integer [Int]
arraysOf rm unitBits rs es = M.map (S.toList . S.fromList) (M.fromListWith (++)
  [ (k, [n]) | e <- es, MemE a n <- universeE e, isNothing (fieldAccess rm unitBits rs a n)
             , Just (k, _) <- [arrayAccess rm unitBits a n] ])

-- | The macros 'arrayAccess' relies on, one per array and element width.
arrayDecls :: M.Map Integer [Int] -> [String]
arrayDecls arrs =
  [ "#define " ++ arrayName arrs k n ++ " ((" ++ ctype n ++ " *)0x" ++ showHex k ")" | (k, ns) <- M.toList arrs, n <- ns ]

arrayName :: M.Map Integer [Int] -> Integer -> Int -> String
arrayName arrs k n = "arr_" ++ showHex k (case M.lookup k arrs of
  Just (_ : _ : _) -> "_u" ++ show n     -- accessed at several widths
  _                -> "")

universeE :: Expr -> [Expr]
universeE x = x : case x of
  MemE a _  -> universeE a
  Bin _ a b -> universeE a ++ universeE b
  Un _ a    -> universeE a
  Sel c a b -> universeE c ++ universeE a ++ universeE b
  _         -> []

-- | A read from a device register (or an unknown address) must stay even
-- when its value is unused: reading can have side effects.
ioRead :: RegModel -> Int -> Expr -> Bool
ioRead rm unitBits e = any volatileLoad (universeE e)
  where
    volatileLoad (MemE (Const k) n) = case rmMemSym rm k n of
      Just (MemVar _) -> False
      _               -> True
    volatileLoad (MemE a n) = not (frameAddr a) && isNothing (arrayAccess rm unitBits a n)
    volatileLoad _ = False
    frameAddr a = "sp0" `elem` regsOf a

-- ---------------------------------------------------------------------------
-- Rendering to C text
-- ---------------------------------------------------------------------------

data Ctx = Ctx
  { cxRm      :: RegModel
  , cxGlobals :: M.Map String Int      -- ^ global variables: declared size
  , cxUnit    :: Int                   -- ^ bits per address unit
  , cxArrays  :: M.Map Integer [Int]   -- ^ arrays at fixed addresses ('arraysOf')
  , cxRecords :: [Record]              -- ^ arrays of records ('recordsOf')
  , cxSigned  :: S.Set String          -- ^ variables declared signed ('signVotes')
  , cxUsed    :: M.Map Word64 Int      -- ^ labels jumped to
  , cxBits    :: String -> Int         -- ^ width of a variable or register
  , cxRets    :: Word64 -> [String]    -- ^ a function's return registers
  }

-- | The structured C in the lowered IR (64-bit patterns), which the
-- printer reads: the structurer's typed tree with every expression
-- lowered and simplified ('lowerStmtS').
data PC
  = PStmt    !Stmt
  | PIf      !PCond ![PC] ![PC]
  | PLoop    !PLoopKind ![PC]
  | PGoto    !Word64
  | PIfGoto  !PCond !Word64
  | PBreak
  | PIfBreak !PCond
  | PContinue
  | PLabel   !Word64
  | PRet     ![(String, Expr)]
  | PSwitch  !Expr !Cases
  | PRetCall !Stmt
  | PSwitchS !Expr ![([Label], [PC])]

type PCond = Cond Stmt Expr

data PLoopKind = PDoWhile !PCond | PForever | PWhile !PCond | PFor !Stmt !PCond !Stmt

lowerC :: C -> PC
lowerC c = case c of
  CStmt s      -> PStmt (ls s)
  CIf e a b    -> PIf (cond e) (map go a) (map go b)
  CLoop k b    -> PLoop (loop k) (map go b)
  CGoto t      -> PGoto t
  CIfGoto e t  -> PIfGoto (cond e) t
  CBreak       -> PBreak
  CIfBreak e   -> PIfBreak (cond e)
  CContinue    -> PContinue
  CLabel a     -> PLabel a
  CRet rs      -> PRet [ (T.regName r, v) | T.Arg r e <- rs, Set _ v <- [ls (T.Set r e)] ]
  CSwitch (T.SomeExpr e) ts -> PSwitch (lx e) ts
  CRetCall s   -> PRetCall (ls s)
  CSwitchS (T.SomeExpr e) arms -> PSwitchS (lx e) [ (is, map go b) | (is, b) <- arms ]
  where
    go = lowerC
    cond = mapCond ls lx
    ls = lowerStmtS
    lx :: T.Expr w -> Expr
    lx = simplifyE . Lo.exact
    loop k = case k of
      DoWhile e -> PDoWhile (cond e)
      Forever   -> PForever
      While e   -> PWhile (cond e)
      For a e b -> PFor (ls a) (cond e) (ls b)

-- | Global variables used, each declared with its widest access (one whose
-- address is all that is used, as a byte).
globalSizes :: RegModel -> [PC] -> M.Map String Int
globalSizes rm cs = M.fromListWith max
  [ (g, n) | e <- concatMap cExprs cs, MemE (Const k) n <- universeE e
           , Just (MemVar g) <- [rmMemSym rm k n] ]
  `M.union` M.fromList [ (g, 8) | Const k <- concatMap cExprs cs, Just (MemVar g) <- [rmPtrSym rm k] ]

-- | Registers mentioned anywhere (to declare only locals still used).
usedRegs :: [PC] -> S.Set String
usedRegs cs = S.fromList (concatMap regsOf (concatMap cExprs cs) ++ concatMap setRegs cs)
  where
    setRegs c = case c of
      PStmt s -> sets s
      PIf e a b -> condSets e ++ concatMap setRegs a ++ concatMap setRegs b
      PIfGoto e _ -> condSets e
      PIfBreak e -> condSets e
      PSwitchS _ arms -> concatMap (concatMap setRegs . snd) arms
      PLoop k b -> loopSets k ++ concatMap setRegs b
      _ -> []
    loopSets k = case k of
      PFor a e b -> sets a ++ condSets e ++ sets b
      PDoWhile e -> condSets e
      PWhile e   -> condSets e
      PForever   -> []
    condSets e = concat [ sets s | Left s <- condParts e ]
    sets s = case s of
      Set r _       -> [r]
      Call _ _ _ rs -> rs
      _             -> []

cExprs :: PC -> [Expr]
cExprs c = case c of
  PStmt s      -> stmtE s
  PIf e a b    -> condE e ++ concatMap cExprs a ++ concatMap cExprs b
  PLoop k b    -> loopE k ++ concatMap cExprs b
  PIfGoto e _  -> condE e
  PIfBreak e   -> condE e
  PRet rs      -> map snd rs
  PSwitch e _  -> [e]
  PRetCall s   -> stmtE s
  PSwitchS e arms -> e : concatMap (concatMap cExprs . snd) arms
  _            -> []
  where
    stmtE s = case s of
      Set _ e         -> [e]
      Store a n e     -> [MemE a n, e]
      Call t _ args _ -> t : map snd args
      _               -> []
    condE = concatMap (either stmtE pure) . condParts
    loopE k = case k of
      PDoWhile e -> condE e
      PWhile e   -> condE e
      PFor a e b -> condE e ++ stmtE a ++ stmtE b
      PForever   -> []

render :: Ctx -> Int -> PC -> [String]
render ctx ind c = case c of
  PStmt s     -> map pad (emitStmt ctx s)
  PRet []     -> [pad "return;"]
  PRet [(r0, e)] -> [pad ("return " ++ cValN ctx (cxBits ctx r0) e ++ ";")]
  -- several return registers: a struct (fw_ret, include/fwdec.h)
  PRet rs     -> [pad ("return (fw_ret){{" ++ intercalate ", " [ cValN ctx (cxBits ctx r) e | (r, e) <- rs ] ++ "}};")]
  PRetCall s@(Call _ _ _ [r]) | Just rs <- multiRet ctx s, Just i <- retIndex rs r ->
    [pad ("{ fw_ret ret_ = " ++ callText ctx s ++ "; return ret_.r[" ++ show i ++ "]; }")]
  PRetCall s  -> [pad ("return " ++ callText ctx s ++ ";")]
  PGoto t     -> [pad ("goto L_" ++ hexA t ++ ";")]
  PIfGoto e t -> [pad ("if (" ++ condText ctx e ++ ") goto L_" ++ hexA t ++ ";")]
  PLabel a
    | M.member a (cxUsed ctx) -> ["L_" ++ hexA a ++ ":;"]
    | otherwise               -> []
  PBreak      -> [pad "break;"]
  PContinue   -> [pad "continue;"]
  PIfBreak e  -> [pad ("if (" ++ condText ctx e ++ ") break;")]
  PSwitch e ts ->
    [pad ("switch (" ++ cCond ctx e ++ ") {")]
    ++ [ pad ("    " ++ unwords (map label ls) ++ " goto L_" ++ hexA t ++ ";") | (ls, t) <- labelled ts ]
    ++ [pad "}"]
  PSwitchS e arms ->
    [pad ("switch (" ++ cCond ctx e ++ ") {")]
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
    label l = case l of
      Is k | k > 0xFFFF -> "case 0x" ++ showHex k ":"      -- (hex: any unsigned type will do)
           | otherwise  -> "case " ++ show k ++ ":"
      Default -> "default:"
    assign s = case emitStmt ctx s of
      [l] -> init l
      ls  -> concat ls

-- | A condition, without parentheses around it. @(r = f()) == 1@, as C
-- programs say it, when the test starts with r and reads it only there.
condText :: Ctx -> PCond -> String
condText ctx = go
  where
    go c = case c of
      Test e    -> cCond ctx e
      Both a b  -> paren a ++ " && " ++ paren b
      OneOf a b -> paren a ++ " || " ++ paren b
      After s (Test e) | Just r <- written s, filter (== r) (regsOf e) == [r]
                       , Just rest <- stripPrefix (r ++ " ") (cCond ctx e) -> "(" ++ inline s ++ ") " ++ rest
      After s d -> inline s ++ ", " ++ go d
    paren c = "(" ++ go c ++ ")"
    written s = case s of { Set r _ -> Just r; Call _ _ _ [r] -> Just r; _ -> Nothing }
    inline s = case s of
      Call _ _ _ [r] | Just rs <- multiRet ctx s, Just i <- retIndex rs r -> r ++ " = " ++ callText ctx s ++ ".r[" ++ show i ++ "]"
      _ -> concatMap init (emitStmt ctx s)

emitStmt :: Ctx -> Stmt -> [String]
emitStmt ctx s = case s of
  Set _ (Unk t) | take 1 (reverse t) == "?" -> []   -- "unknown after the TODO above"
  Set r e       -> [r ++ " = " ++ cValN ctx (cxBits ctx r) e ++ ";"]
  Store a n e   -> [cLval ctx a n ++ " = " ++ cValN ctx n e ++ ";"]
  Ret           -> ["return;"]
  Call _ _ _ res@(_ : _) | Just rs <- multiRet ctx s ->
    ["{ fw_ret ret_ = " ++ callText ctx s ++ ";"
     ++ concat [ " " ++ r ++ " = ret_.r[" ++ show i ++ "];" | r <- res, Just i <- [retIndex rs r] ] ++ " }"]
  Call _ _ _ (r : _) -> [r ++ " = " ++ callText ctx s ++ ";"]
  Call{}        -> [callText ctx s ++ ";"]
  Goto a        -> ["goto L_" ++ hexA a ++ ";"]
  IfGoto e a    -> ["if (" ++ cCond ctx e ++ ") goto L_" ++ hexA a ++ ";"]
  Switch e _    -> ["switch (" ++ cCond ctx e ++ ") /* ... */;"]
  Comment t     -> ["/* " ++ t ++ " */"]
  Intrinsic t   -> [t ++ ";"]
  Todo t _      -> ["/* TODO: " ++ t ++ " */"]

-- | A direct call to a function returning several registers: its return
-- registers (the call's results are some of them, by position).
multiRet :: Ctx -> Stmt -> Maybe [String]
multiRet ctx (Call (Const g) _ _ _) | rs@(_ : _ : _) <- take 4 (cxRets ctx (fromInteger g)) = Just rs
multiRet _ _ = Nothing

-- | Which of a callee's return registers holds a result register.
retIndex :: [String] -> String -> Maybe Int
retIndex rs r = lookup r (zip rs [0 ..])

callText :: Ctx -> Stmt -> String
callText ctx (Call t _ args res) = callee t ++ "(" ++ intercalate ", " (map arg args) ++ ")"
  where
    callee (Const a) = "sub_" ++ showHex a ""
    callee e         = "(*(" ++ retT ++ " (*)())" ++ cExpr ctx (pointer e) ++ ")"
    -- the pointer that leads to this address
    pointer e = case (rmCodeBits (cxRm ctx), e) of
      (0, _) -> e
      (b, Bin And p (Const m)) | m == 2 ^ rmAddrBits (cxRm ctx) - 1 - b -> p
      (b, _) -> Bin Or e (Const b)
    retT = case res of
      (r : _) -> ctype (cxBits ctx r)
      []      -> "void"
    arg (r, e)
      | rmArgsPositional (cxRm ctx) = value (argBits r) e
      | otherwise                   = "/*" ++ map (\c -> if c == '.' then '_' else c) r ++ "*/ " ++ value (argBits r) e
    -- A function pointer has no parameter types to convert to: a 64-bit
    -- expression for a 32-bit register would be passed as 64 bits, on a
    -- 32-bit machine in other registers.
    value n e = case t of
      Const _ -> cValN ctx n e
      _ | ctBits (pTy (cP ctx n e)) > max 32 n -> "(" ++ ctype n ++ ")" ++ pTxt (cP ctx n e)
        | otherwise -> cValN ctx n e
    argBits r = if isStackArg r then 64 else cxBits ctx r
callText _ _ = ""

-- | A value of which only the low nd bits are kept (an assignment to an
-- nd-bit variable, an nd-bit store, an nd-bit argument).
cValN :: Ctx -> Int -> Expr -> String
-- (An address is a number here, so a pointer is converted.)
cValN ctx _ (Const k) | Just s <- rmPtrSym (cxRm ctx) k =
  "(uint" ++ show (cWidth (rmAddrBits (cxRm ctx))) ++ "_t)" ++ (case s of { MemIO p -> p; MemVar v -> '&' : v })
cValN ctx nd e = strip (pTxt (cP ctx nd e))

cLval :: Ctx -> Expr -> Int -> String
cLval ctx (Const a) n | a >= 0 = case rmMemSym (cxRm ctx) a n of
  Just (MemIO nm)  -> nm
  Just (MemVar nm)
    | M.lookup nm (cxGlobals ctx) == Just n -> nm
    | otherwise -> "*(" ++ ctype n ++ " *)&" ++ nm
  Nothing -> "*(volatile " ++ ctype n ++ " *)0x" ++ showHex a ""
cLval ctx e n
  | Just (r, i, o) <- fieldAccess (cxRm ctx) (cxUnit ctx) (cxRecords ctx) e n =
      recordName r ++ "[" ++ cAddr ctx i ++ "]." ++ fieldName r o
  | Just (k, i) <- arrayAccess (cxRm ctx) (cxUnit ctx) e n = arrayName (cxArrays ctx) k n ++ "[" ++ cAddr ctx i ++ "]"
  | "sp0" `elem` regsOf e = "*(" ++ ctype n ++ " *)(" ++ cAddr ctx e ++ ")"
  | otherwise             = "*(volatile " ++ ctype n ++ " *)(" ++ cAddr ctx e ++ ")"

-- | The C type of a value of the given width: the narrowest of the C
-- fixed-width types that holds it (a 1-bit flag is a uint8_t).
stype :: Bool -> Int -> String
stype sg bits = (if sg then "" else "u") ++ "int" ++ show (cWidth bits) ++ "_t"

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

-- | The type of a variable or load of n bits, after promotion.
promoted :: Int -> CT
promoted n | n < 32    = CT True 32
           | n == 32   = CT False 32
           | otherwise = u64T

-- | A read of an n-bit variable of which nd bits matter. One declared
-- signed holds the same bits; when more than those are wanted, they are
-- the zero-extended ones.
readP :: Ctx -> Int -> String -> Int -> P
readP ctx nd v n
  | v `S.member` cxSigned ctx = readSigned nd v n
  | otherwise                 = varP v n

readSigned :: Int -> String -> Int -> P
readSigned nd v n
  | nd <= n   = signedP v n
  | otherwise = varP ("(" ++ ctype n ++ ")" ++ v) n

signedP :: String -> Int -> P
signedP v n = P v (CT True (max 32 n)) True n

-- | A variable declared signed, and its width.
signedVar :: Ctx -> Expr -> Maybe (String, Int)
signedVar ctx e = case variable (cxRm ctx) (cxBits ctx) e of
  Just (v, n) | v `S.member` cxSigned ctx, maybe True (== n) (M.lookup v (cxGlobals ctx)) -> Just (v, n)
  _ -> Nothing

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
-- every read is printed for the type the variable has ('readP').
signVotes :: RegModel -> (String -> Int) -> [PC] -> M.Map String Int
signVotes rm bits cs = M.fromListWith (+) (concatMap piece cs)
  where
    piece c = case c of
      PStmt s      -> stmt s
      PIf e a b    -> cond e ++ concatMap piece a ++ concatMap piece b
      PLoop k b    -> loop k ++ concatMap piece b
      PIfGoto e _  -> cond e
      PIfBreak e   -> cond e
      PRet rs      -> concat [ at (if isStackArg r then 64 else bits r) e | (r, e) <- rs ]
      PSwitch e _  -> at 64 e
      PRetCall s   -> stmt s
      PSwitchS e arms -> at 64 e ++ concatMap (concatMap piece . snd) arms
      _            -> []
    stmt s = case s of
      Set r e         -> at (bits r) e
      Store a n e     -> at (rmAddrBits rm) a ++ at n e
      Call t _ args _ -> at (rmAddrBits rm) t ++ concat [ at (if isStackArg r then 64 else bits r) e | (r, e) <- args ]
      _               -> []
    loop k = case k of
      PDoWhile e -> cond e
      PWhile e   -> cond e
      PFor a e b -> stmt a ++ cond e ++ stmt b
      PForever   -> []
    cond = concatMap (either stmt (at 64)) . condParts
    at :: Int -> Expr -> [(String, Int)]
    at nd e = case e of
      _ | Just (v, n) <- variable rm bits e -> [ (v, -1) | nd > n ]
      MemE a _ -> at (rmAddrBits rm) a
      Un op a
        | Just n <- lookup op [(SExt8, 8), (SExt16, 16), (SExt32, 32), (SExt64, 64)] -> signed n a
        | otherwise -> at (if op `elem` [Neg, Inv] then nd else 64) a
      Bin op a b
        | op `elem` [Eq, Ne], Const _ <- b, Just _ <- variable rm bits a -> []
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
      Just (v, m) | m == n, m `elem` [8, 16, 32, 64] -> [(v, 1)]
      _ -> at n e

varP :: String -> Int -> P
varP t n = P t (promoted n) False (min 64 n)

-- | The usual arithmetic conversions of two promoted types.
common :: CT -> CT -> CT
common a b
  | ctBits a /= ctBits b = if ctBits a > ctBits b then a else b
  | otherwise            = CT (ctSigned a && ctSigned b) (ctBits a)

-- | Bits a non-negative value can have in the type without overflow.
cap :: CT -> Int
cap (CT sg n) = if sg then n - 1 else n

-- | Bits of the value as a signed number (a sign bit for non-negatives).
sw :: P -> Int
sw p = if pNeg p then pW p else pW p + 1

bitLen :: Integer -> Int
bitLen k = length (takeWhile (> 0) (iterate (`div` 2) k))

isLit :: String -> Bool
isLit t = not (null t) && all (`elem` "0123456789abcdefx") t

-- | Widen to uint64_t: the C value then equals the IR's pattern exactly.
widen :: P -> P
widen p
  | pTy p == u64T = p
  | isLit (pTxt p) = P (pTxt p ++ "ULL") u64T False (pW p)
  | otherwise = P ("(uint64_t)" ++ pTxt p) u64T False (if pNeg p then 64 else pW p)

-- | The unsigned type that computes the low nd bits right.
wideT :: Int -> CT
wideT nd = if nd <= 32 then CT False 32 else u64T

-- | Widen for a demand of nd bits: to unsigned (32-bit) when that is enough.
widenTo :: Int -> P -> P
widenTo nd p
  | nd > 32 = widen p
  | not (ctSigned (pTy p)) = p
  | isLit (pTxt p), pW p <= 32 = P (pTxt p ++ "u") (CT False 32) False (min 32 (pW p))
  | otherwise = P ("(uint32_t)" ++ pTxt p) (CT False 32) False (if pNeg p then 32 else min 32 (pW p))

-- | How many low bits of its left operand a non-modular operator reads.
lowBits :: BinOp -> Int
lowBits op = case op of
  Sar16 -> 16
  Sar32 -> 32
  SDiv  -> 32
  SMod  -> 32
  _     -> 64

unDemand :: UnOp -> Int
unDemand op = case op of
  SExt8  -> 8
  SExt16 -> 16
  SExt32 -> 32
  _      -> 64

modular :: BinOp -> Bool
modular op = op `elem` [Add, Sub, Mul, And, Or, Xor, Shl]

-- | A binary operator applied in uint64_t: widening one operand is enough,
-- the usual conversions then turn the other into its pattern mod 2^64.
-- (A literal is never the one widened when the other side can be.)
in64 :: String -> P -> P -> Int -> P
in64 = inW 64

-- | The same with a demand of nd bits: for a modular operator and nd <= 32,
-- unsigned 32-bit arithmetic gives the low bits right.
inW :: Int -> String -> P -> P -> Int -> P
inW nd op a b w =
  let ty = wideT nd
      ok p = not (ctSigned (pTy p)) && ctBits (pTy p) >= ctBits ty
      -- a signed 64-bit operand would make the common type signed 64-bit
      fix p = if ctSigned (pTy p) && ctBits (pTy p) == 64 then widenTo nd p else p
      (a0, b0) = (fix a, fix b)
      (a', b') | ok a0 || ok b0  = (a0, b0)
               | isLit (pTxt a0) = (a0, widenTo nd b0)
               | otherwise       = (widenTo nd a0, b0)
      t = common (pTy a') (pTy b')
  in P ("(" ++ pTxt a' ++ " " ++ op ++ " " ++ pTxt b' ++ ")") t False (min (ctBits t) w)

-- | In the natural common type.
nat :: String -> P -> P -> CT -> Bool -> Int -> P
nat op a b t neg w = P ("(" ++ pTxt a ++ " " ++ op ++ " " ++ pTxt b ++ ")") t neg w

relP :: String -> P -> P -> P
relP op a b = P ("(" ++ pTxt a ++ " " ++ op ++ " " ++ pTxt b ++ ")") (CT True 32) False 1

-- | Is the count's value certainly below 2^k?
below :: P -> Int -> Bool
below c k = not (pNeg c) && pW c <= k

cExpr :: Ctx -> Expr -> String
cExpr ctx e = pTxt (cP ctx 64 e)

-- | Print with a demand: only the low @nd@ bits of the value matter (the
-- context truncates, e.g. an assignment to a 32-bit variable). Operators
-- whose low bits depend only on their operands' low bits (+ - * & | ^ <<
-- ~ neg) pass the demand down and may then compute in a narrower unsigned
-- type; every other operator demands all 64 bits of its operands.
cP :: Ctx -> Int -> Expr -> P
cP ctx nd ex = case ex of
  Const k
    -- (not -2^31: the literal 0x80000000 is unsigned in C, and so is its negation)
    | k < 0, k > negate (2 ^ (31 :: Int)) -> P ("-0x" ++ showHex (negate k) "") (CT True 32) True (bitLen (negate k) + 1)
    | k < 0          -> P ("0x" ++ showHex (k `mod` 2 ^ (64 :: Int)) "" ++ "ULL") u64T False 64
    | k < 10         -> P (show k) (CT True 32) False (bitLen k)
    | k < 2 ^ (31 :: Int) -> P ("0x" ++ showHex k "") (CT True 32) False (bitLen k)
    | k < 2 ^ (32 :: Int) -> P ("0x" ++ showHex k "") (CT False 32) False 32
    | k < 2 ^ (63 :: Int) -> P ("0x" ++ showHex k "") (CT True 64) False (bitLen k)
    | otherwise      -> P ("0x" ++ showHex (k `mod` 2 ^ (64 :: Int)) "" ++ "ULL") u64T False 64
  RegE r             -> readP ctx nd r (cxBits ctx r)
  MemE (Const a) n | a >= 0, Just (MemVar nm) <- rmMemSym (cxRm ctx) a n
                   , M.lookup nm (cxGlobals ctx) /= Just n -> varP ("(" ++ ctype n ++ ")" ++ nm) n
  MemE (Const a) n | a >= 0, Just (MemVar nm) <- rmMemSym (cxRm ctx) a n -> readP ctx nd nm n
  MemE a n | Just (r, _, o) <- fieldAccess (cxRm ctx) (cxUnit ctx) (cxRecords ctx) a n
           , fieldSigned r o -> readSigned nd (cLval ctx a n) n
  MemE a n           -> varP (cLval ctx a n) n
  -- a small constant compares with a signed variable as it is; one with
  -- the sign bit set is the negative number the variable then holds
  Bin op a (Const k) | op `elem` [Eq, Ne], Just (v, n) <- signedVar ctx a, k >= 0, k < 2 ^ n ->
    relP (if op == Eq then "==" else "!=") (signedP v n) (cP ctx 64 (Const (if k < 2 ^ (n - 1) then k else k - 2 ^ n)))
  Bin op a b | op `elem` [Eq, Ne], Just (v, n) <- signedVar ctx a, Just (w, m) <- signedVar ctx b, n == m ->
    relP (if op == Eq then "==" else "!=") (signedP v n) (signedP w m)
  -- x ^ 111...1 is ~x, as far as anyone looks
  Bin Xor a (Const m) | nd < 64, (m + 1) `mod` 2 ^ nd == 0 -> unP nd Inv (cP ctx nd a)
  -- x + 0xfff...f68 is x - 0x98 modulo 2^64
  Bin Add a (Const k) | k >= 2 ^ (63 :: Int), k < 2 ^ (64 :: Int) -> cP ctx nd (Bin Sub a (Const (2 ^ (64 :: Int) - k)))
  -- a constant mask needs only its own bits of the other operand
  Bin And a (Const m) | m > 0, m < 2 ^ (64 :: Int) ->
    binP nd And (cP ctx (min nd (bitLen m)) a) (cP ctx 64 (Const m))
  Bin op a b         -> let na | modular op = nd
                                 | otherwise  = lowBits op
                            nb | modular op && op /= Shl = nd
                               | op `elem` [SDiv, SMod] = 32
                               | otherwise = 64
                        in binP nd op (cP ctx na a) (cP ctx nb b)
  Un op a            -> unP nd op (cP ctx (if op `elem` [Neg, Inv] then nd else unDemand op) a)
  Sel c (Un SExt16 a) b | a == b ->
    -- c ? (sign-extended low 16 bits of a) : a, as a uint64_t
    P ("sext_if(" ++ cCond ctx c ++ ", " ++ cCond ctx a ++ ")") u64T False 64
  Sel c a b          ->
    let pc = cP ctx 64 c; pa = cP ctx nd a; pb = cP ctx nd b
        t = common (pTy pa) (pTy pb)
        sel x y ty neg w = P ("(" ++ pTxt pc ++ " ? " ++ pTxt x ++ " : " ++ pTxt y ++ ")") ty neg w
    in if not (pNeg pa) && not (pNeg pb) then sel pa pb t False (max (pW pa) (pW pb))
       else if ctSigned t then sel pa pb t True (max (sw pa) (sw pb))
       else let pa' = widenTo nd pa; pb' = widenTo nd pb; t' = common (pTy pa') (pTy pb')
            in sel pa' pb' t' False (ctBits t')
  Unk s              -> P s u64T False 64

binP :: Int -> BinOp -> P -> P -> P
binP nd op a b = case op of
  Add | nonneg, w1 <= cap t       -> nat "+" a b t False w1
      | ctSigned t, sgn1 <= ctBits t -> nat "+" a b t True sgn1
      | otherwise                 -> inW (if nonneg then min nd w1 else nd) "+" a b (if nonneg then w1 else 64)
  Sub | ctSigned t, sgn1 <= ctBits t -> nat "-" a b t True sgn1
      | otherwise                 -> inW nd "-" a b 64
  Mul | nonneg, pW a + pW b <= cap t -> nat "*" a b t False (pW a + pW b)
      | ctSigned t, sw a + sw b <= ctBits t -> nat "*" a b t True (sw a + sw b)
      | otherwise                 -> inW (if nonneg then min nd (pW a + pW b) else nd) "*" a b (if nonneg then pW a + pW b else 64)
  And | not (pNeg a) || not (pNeg b) ->
          let w = minimum ([ pW a | not (pNeg a) ] ++ [ pW b | not (pNeg b) ])
          in case b of
               P t' _ _ _ | not (pNeg a), Just k <- litVal t', k >= 2 ^ pW a - 1, k + 1 == 2 ^ bitLen k -> a
               -- a mask clearing low bits of a 32-bit unsigned value
               -- (a non-negative value below 2^32 is unchanged by unsigned)
               P t' _ _ _ | not (pNeg a), pW a <= 32, Just k <- litVal t', k >= 0xFF000000, k < 0xFFFFFFFF ->
                 P ("(" ++ pTxt a ++ " & ~" ++ (if 0xFFFFFFFF - k < 10 then show (0xFFFFFFFF - k) else "0x" ++ showHex (0xFFFFFFFF - k) "") ++ "u)") (common (pTy a) (CT False 32)) False (pW a)
               _ -> nat "&" a b t False w
      | ctSigned t                 -> nat "&" a b t True (max (sw a) (sw b))
      | otherwise                  -> inW nd "&" a b 64
  Or  -> orLike "|"
  Xor -> orLike "^"
  Shl -> case litVal (pTxt b) of
    Just k | k >= 64 -> P "0" (CT True 32) False 0
           -- (C needs the count below the type's width, even for a zero value)
           | not (pNeg a), pW a + fromInteger k <= cap (pTy a), k < toInteger (ctBits (pTy a)) ->
               P ("(" ++ pTxt a ++ " << " ++ pTxt b ++ ")") (pTy a) False (pW a + fromInteger k)
           -- only the low nd bits are wanted: a shift in 32-bit unsigned
           | min nd (if pNeg a then 64 else pW a + fromInteger k) <= 32, k < 32 -> let a' = widenTo 32 a in
               P ("(" ++ pTxt a' ++ " << " ++ pTxt b ++ ")") (pTy a') False (min (ctBits (pTy a')) (pW a' + fromInteger k))
           | otherwise -> shiftIn64 "<<" (if pNeg a then 64 else pW a + fromInteger k)
    Nothing -> shiftIn64 "<<" 64
  Shr -> case litVal (pTxt b) of
    Just k | k >= 64 -> P "0" (CT True 32) False 0
           | not (pNeg a), k >= toInteger (pW a) -> P "0" (CT True 32) False 0
           | not (pNeg a), k < toInteger (ctBits (pTy a)) ->
               P ("(" ++ pTxt a ++ " >> " ++ pTxt b ++ ")") (pTy a) False (pW a - fromInteger k)
           | otherwise -> shiftIn64 ">>" (64 - fromInteger k)
    Nothing | not (pNeg a), below b (log2 (ctBits (pTy a))) ->
                P ("(" ++ pTxt a ++ " >> " ++ pTxt b ++ ")") (pTy a) False (pW a)
            | otherwise -> shiftIn64 ">>" (if pNeg a then 64 else pW a)
  Sar16 -> sar 16
  Sar32 -> sar 32
  Sar64 -> sar 64
  SDiv  -> P ("(" ++ s32 a ++ " / " ++ s32 b ++ ")") (CT True 32) True 32
  SMod  -> P ("(" ++ s32 a ++ " % " ++ s32 b ++ ")") (CT True 32) True 32
  SDiv64 -> P ("((int64_t)" ++ pTxt a ++ " / " ++ s64 b ++ ")") (CT True 64) True 64
  SMod64 -> P ("((int64_t)" ++ pTxt a ++ " % " ++ s64 b ++ ")") (CT True 64) True 64
  UDiv | nonneg    -> nat "/" a b t False (pW a)
       | otherwise -> in64 "/" a b 64
  UMod | nonneg    -> nat "%" a b t False (min (pW a) (pW b))
       | otherwise -> in64 "%" a b 64
  UMulHi64 -> P ("(uint64_t)(((unsigned __int128)" ++ pTxt (widen a) ++ " * " ++ pTxt (widen b) ++ ") >> 64)") u64T False 64
  SMulHi64 -> P ("(uint64_t)(((__int128)(int64_t)" ++ pTxt a ++ " * (int64_t)" ++ pTxt b ++ ") >> 64)") u64T False 64
  Eq  -> eqLike "=="
  Ne  -> eqLike "!="
  Lt  -> sRel "<"
  Gt  -> sRel ">"
  Le  -> sRel "<="
  Ge  -> sRel ">="
  ULt -> uRel "<"
  UGt -> uRel ">"
  ULe -> uRel "<="
  UGe -> uRel ">="
  LAnd -> relP "&&" a b
  LOr  -> relP "||" a b
  where
    t = common (pTy a) (pTy b)
    nonneg = not (pNeg a) && not (pNeg b)
    w1 = max (pW a) (pW b) + 1
    sgn1 = max (sw a) (sw b) + 1
    orLike o
      | nonneg     = nat o a b t False (max (pW a) (pW b))
      | ctSigned t = nat o a b t True (max (sw a) (sw b))
      | otherwise  = inW nd o a b 64
    -- a shift computed in uint64_t; a count not known below 64 is guarded
    -- (the IR gives 0 for counts of 64 or more)
    shiftIn64 o w
      | Just _ <- litVal (pTxt b) = P ("(" ++ pTxt (widen a) ++ " " ++ o ++ " " ++ pTxt b ++ ")") u64T False (min 64 w)
      | below b 6 = P ("(" ++ pTxt (widen a) ++ " " ++ o ++ " " ++ pTxt b ++ ")") u64T False (min 64 w)
      | otherwise = P ((if o == "<<" then "shl64(" else "shr64(") ++ strip (pTxt a) ++ ", " ++ strip (pTxt b) ++ ")") u64T False (min 64 w)
    -- arithmetic shift of the low n bits, sign-extended; counts saturate
    sar n =
      let cnt = case litVal (pTxt b) of
                  Just k -> if k > 63 then "63" else pTxt b
                  Nothing -> pTxt b
          narrow = n < 64 && (maybe (below b 5) (< 32) (litVal (pTxt b)))
          plain = isLit (pTxt b) || below b 6
      in if not plain
           then P ("sar64(" ++ (if n < 64 then "(int" ++ show n ++ "_t)" else "") ++ pTxt a ++ ", " ++ strip (pTxt b) ++ ")") u64T False 64
         else if narrow
           then P ("(" ++ (if pTy a == CT True 32 && sw a <= n then "" else "(int" ++ show n ++ "_t)") ++ pTxt a ++ " >> " ++ cnt ++ ")") (CT True 32) True n
           else P ("((int64_t)" ++ (if n < 64 then "(int" ++ show n ++ "_t)" else "") ++ pTxt a ++ " >> " ++ cnt ++ ")")
                  (CT True 64) True 64
    s32 x = if pTy x == CT True 32 then pTxt x else "(int32_t)" ++ pTxt x
    s64 x = if isLit (pTxt x) && maybe False (< 2 ^ (63 :: Int)) (litVal (pTxt x)) then pTxt x else "(int64_t)" ++ pTxt x
    eqLike o
      | nonneg || ctSigned t = relP o a b
      | otherwise            = relP o (fst (pair64 a b)) (snd (pair64 a b))
    sRel o
      | nonneg, pW a <= 63, pW b <= 63 = relP o a b
      | ctSigned t                     = relP o a b
      | otherwise = relP o (P ("(int64_t)" ++ pTxt a) (CT True 64) True 64) (P ("(int64_t)" ++ pTxt b) (CT True 64) True 64)
    uRel o
      | nonneg    = relP o a b
      | otherwise = relP o (fst (pair64 a b)) (snd (pair64 a b))
    pair64 x y | isLit (pTxt x) = (x, widen y)
               | otherwise      = (widen x, y)

unP :: Int -> UnOp -> P -> P
unP nd op a = case op of
  Neg | ctSigned (pTy a), sw a < ctBits (pTy a) -> P (minus (pTxt a)) (pTy a) True (sw a + 1)
      | otherwise -> let a' = widenTo nd a in P (minus (pTxt a')) (pTy a') False (ctBits (pTy a'))
  Not -> P ("!" ++ pTxt a) (CT True 32) False 1
  Inv | ctSigned (pTy a) -> P ("~" ++ pTxt a) (pTy a) True (sw a)
      | otherwise        -> let a' = widenTo nd a in P ("~" ++ pTxt a') (pTy a') False (ctBits (pTy a'))
  -- already in the signed range: the cast would change nothing
  SExt8  | sw a <= 8  -> a
  SExt16 | sw a <= 16 -> a
  SExt32 | sw a <= 32 -> a
  SExt8  -> P ("(int8_t)" ++ pTxt a) (CT True 32) True 8
  SExt16 -> P ("(int16_t)" ++ pTxt a) (CT True 32) True 16
  SExt32 -> P ("(int32_t)" ++ pTxt a) (CT True 32) True 32
  SExt64 -> a
  Popcnt -> P ("__builtin_popcountll(" ++ pTxt a ++ ")") (CT True 32) False 7
  -- the builtins are undefined for 0; the IR says 64 (GNU statement
  -- expression, so the operand is evaluated once)
  Ctz64  -> P ("({ uint64_t z_ = " ++ pTxt a ++ "; z_ ? (uint64_t)__builtin_ctzll(z_) : 64; })") u64T False 7
  Clz64  -> P ("({ uint64_t z_ = " ++ pTxt a ++ "; z_ ? (uint64_t)__builtin_clzll(z_) : 64; })") u64T False 7

-- | Negation: "- -x", never "--x" (a decrement).
minus :: String -> String
minus t@('-' : _) = "-(" ++ t ++ ")"
minus t = "-" ++ t

litVal :: String -> Maybe Integer
litVal t = case t of
  ('0' : 'x' : h) | not (null h), all (`elem` "0123456789abcdef") h -> Just (fst (head (readHex h)))
  _ | not (null t), all (`elem` "0123456789") t -> Just (read t)
  _ -> Nothing

log2 :: Int -> Int
log2 n = length (takeWhile (< n) (iterate (* 2) 1))

-- | Print one expression as C (for tests): variable widths from the
-- function given.
printExpr :: RegModel -> (String -> Int) -> S.Set String -> Expr -> String
printExpr rm bits sg = cCond (Ctx rm M.empty 8 M.empty [] sg M.empty bits (const []))

-- | Print one expression whose value is kept only to its low nd bits.
printExprN :: RegModel -> (String -> Int) -> S.Set String -> Int -> Expr -> String
printExprN rm bits sg nd = cValN (Ctx rm M.empty 8 M.empty [] sg M.empty bits (const [])) nd

-- | An expression in a position that supplies its own parentheses.
-- | Memory accesses (address, width) as lvalues, with the declarations they
-- need (for the test suite).
printAccesses :: Valid -> RegModel -> (String -> Int) -> S.Set String -> Int -> [(Expr, Int)] -> ([String], [String])
printAccesses notes rm bits sg unitBits as0 = (recordDecls unitBits (recordsIn rm unitBits recs es) ++ arrayDecls arrs, [ cLval ctx a n | (a, n) <- as ])
  where
    as   = [ (structAddr unitBits known n a, n) | (a, n) <- as0 ]
    known = structRecords notes
    es   = [ MemE a n | (a, n) <- as ]
    recs = recordsOf unitBits known (Globals M.empty (stridedIn rm unitBits es) M.empty)
    arrs = arraysOf rm unitBits recs es
    ctx  = Ctx rm M.empty unitBits arrs recs sg M.empty bits (const [])

cCond :: Ctx -> Expr -> String
cCond ctx e = strip (cExpr ctx e)

-- | An address: only the CPU's address bits matter.
cAddr :: Ctx -> Expr -> String
cAddr ctx e = strip (pTxt (cP ctx (rmAddrBits (cxRm ctx)) (tidy (addrSum (cxRm ctx) e))))
  where
    -- the constants of a sum in one, at the end
    tidy (ts, k)
      | length ts < 2 || k == 0 = e
      | k >= half = Bin Sub (foldl1 (Bin Add) ts) (Const (2 * half - k))
      | otherwise = Bin Add (foldl1 (Bin Add) ts) (Const k)
    half = 2 ^ (rmAddrBits (cxRm ctx) - 1) :: Integer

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
