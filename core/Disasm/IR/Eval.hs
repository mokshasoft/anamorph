-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE RankNTypes #-}
-- | Reference semantics of the IR: an interpreter for expressions,
-- statements, basic blocks and the structured C tree.
--
-- It exists so that every decompiler pass can be checked by running the
-- code before and after the pass on the same random state (see the test
-- suite). The meaning fixed here is the one the C printer must reproduce.
--
-- Values are 64-bit two's-complement bit patterns, kept in [0, 2^64):
--
--  * Add, Sub, Mul, Shl, Neg, Inv wrap modulo 2^64.
--  * Shr is logical, on the 64-bit pattern. Shifts by 64 or more give 0
--    (or all sign bits, for the arithmetic shifts).
--  * SExtN reads the low N bits as signed and yields their 64-bit sign
--    extension. Lt, Gt, Le, Ge compare as signed 64-bit; ULt and the other
--    unsigned comparisons compare as unsigned 64-bit.
--  * Sar16/Sar32 sign-extend the low 16/32 bits and then shift. SDiv and
--    SMod divide the low 32 bits read as signed (truncating), SDiv64 and
--    SMod64 the full 64 bits. Dividing by zero, or the most negative value
--    by -1, has no defined result ('Nothing').
--  * Popcnt counts the set bits; Ctz64 and Clz64 count trailing/leading
--    zero bits of the 64-bit pattern, and give 64 for zero.
--  * Relations, LAnd, LOr and Not yield 0 or 1.
--  * A load of n bits reads n/8 bytes little-endian; a store writes them.
--  * A register write keeps the register's low 'cfgBits' bits.
--  * 'Unk' has no value: evaluation gives 'Nothing'.
module Disasm.IR.Eval
  ( St(..)
  , Event(..)
  , Cfg(..)
  , Outcome(..)
  , initSt
  , evalE
  , execStmt
  , runBlocks
  , runC
  , wrap
  , toSigned
  ) where

import           Data.Bits ((.&.), (.|.), complement, popCount, shiftL, shiftR, testBit, xor)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(bStart, bStmts, bTerm)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  )
import           Disasm.Decompile.Structure
  ( C
        ( CBreak, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CStmt, CSwitch,
          CSwitchS )
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64, SDiv, SDiv64,
          Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod, UMulHi64, Xor )
  , Expr(Bin, Const, MemE, RegE, Sel, Un, Unk)
  , Stmt(Call, Comment, Intrinsic, Set, Store, Todo)
  , UnOp(Clz64, Ctz64, Inv, Neg, Not, Popcnt, SExt16, SExt32, SExt64, SExt8)
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T

-- | Machine state: registers and byte memory, each with a default for
-- locations never written (so random initial states need no enumeration).
data St = St
  { stRegs    :: !(M.Map String Integer)
  , stRegInit :: String -> Integer
  , stMem     :: !(M.Map Integer Integer)
  , stMemInit :: Integer -> Integer
  , stUndef   :: !(S.Set String)      -- ^ registers with no defined value (a
                                       --   call destroyed them): reading one
                                       --   has no result
  }

-- | What the outside world sees besides the final state.
data Event = ECall !Integer ![Integer]     -- ^ call: target, argument values
  deriving (Eq, Show)

data Cfg = Cfg
  { cfgBits    :: String -> Int        -- ^ register width
  , cfgResults :: [String]             -- ^ registers a call returns its value in
  , cfgClobber :: Integer -> [String]  -- ^ other registers a call to this
                                       --   target destroys
  }

data Outcome
  = Done !St ![Event] ![Integer]       -- ^ final state, events, returned values
  | Undefined !String                  -- ^ no defined result (Unk, x / 0, bad jump)
  | OutOfFuel

initSt :: (String -> Integer) -> (Integer -> Integer) -> St
initSt r m = St M.empty (wrap . r) M.empty ((`mod` 256) . m) S.empty

wrap :: Integer -> Integer
wrap x = x `mod` (2 ^ (64 :: Int))

toSigned :: Int -> Integer -> Integer
toSigned n x = let m = 2 ^ n; v = x `mod` m in if v >= m `div` 2 then v - m else v

reg :: St -> String -> Integer
reg st r = M.findWithDefault (stRegInit st r) r (stRegs st)

loadMem :: St -> Integer -> Int -> Integer
loadMem st a n = sum [ byte (wrap (a + i)) * 2 ^ (8 * i) | i <- [0 .. toInteger (n `div` 8) - 1] ]
  where byte x = M.findWithDefault (stMemInit st x) x (stMem st)

storeMem :: Integer -> Int -> Integer -> St -> St
storeMem a n v st = st { stMem = foldr put (stMem st) [0 .. toInteger (n `div` 8) - 1] }
  where put i = M.insert (wrap (a + i)) ((v `shiftR` (8 * fromInteger i)) .&. 0xFF)

evalE :: St -> Expr -> Maybe Integer
evalE st ex = case ex of
  Const k   -> Just (wrap k)
  RegE r    | r `S.member` stUndef st -> Nothing
            | otherwise -> Just (reg st r)
  MemE a n  -> (\x -> loadMem st x n) <$> evalE st a
  Unk _     -> Nothing
  Sel c a b -> do v <- evalE st c; if v /= 0 then evalE st a else evalE st b
  Un op a   -> evalE st a >>= unop op
  Bin LAnd a b -> do x <- evalE st a
                     if x == 0 then Just 0 else bool . (/= 0) <$> evalE st b
  Bin LOr a b  -> do x <- evalE st a
                     if x /= 0 then Just 1 else bool . (/= 0) <$> evalE st b
  Bin op a b   -> do x <- evalE st a; y <- evalE st b; binop op x y

bool :: Bool -> Integer
bool b = if b then 1 else 0

unop :: UnOp -> Integer -> Maybe Integer
unop op x = Just $ case op of
  Neg    -> wrap (negate x)
  Not    -> bool (x == 0)
  Inv    -> wrap (complement x)
  SExt8  -> wrap (toSigned 8 x)
  SExt16 -> wrap (toSigned 16 x)
  SExt32 -> wrap (toSigned 32 x)
  SExt64 -> x
  Popcnt -> toInteger (popCount x)
  Ctz64  -> if x == 0 then 64 else toInteger (length (takeWhile (not . testBit x) [0 .. 63 :: Int]))
  Clz64  -> if x == 0 then 64 else toInteger (length (takeWhile (not . testBit x) [63, 62 .. 0 :: Int]))

binop :: BinOp -> Integer -> Integer -> Maybe Integer
binop op x y = case op of
  Add  -> ok (x + y)
  Sub  -> ok (x - y)
  Mul  -> ok (x * y)
  And  -> ok (x .&. y)
  Or   -> ok (x .|. y)
  Xor  -> ok (x `xor` y)
  Shl  -> ok (if y >= 64 then 0 else x `shiftL` fromInteger y)
  Shr  -> ok (if y >= 64 then 0 else x `shiftR` fromInteger y)
  Sar16 -> ok (sar 16)
  Sar32 -> ok (sar 32)
  Sar64 -> ok (sar 64)
  SDiv  -> sdiv 32 quot
  SMod  -> sdiv 32 rem
  SDiv64 -> sdiv 64 quot
  SMod64 -> sdiv 64 rem
  UDiv  -> if y == 0 then Nothing else ok (x `quot` y)
  UMod  -> if y == 0 then Nothing else ok (x `rem` y)
  UMulHi64 -> ok ((x * y) `shiftR` 64)
  SMulHi64 -> ok ((toSigned 64 x * toSigned 64 y) `shiftR` 64)
  Eq  -> ok (bool (x == y))
  Ne  -> ok (bool (x /= y))
  Lt  -> ok (bool (s x <  s y))
  Gt  -> ok (bool (s x >  s y))
  Le  -> ok (bool (s x <= s y))
  Ge  -> ok (bool (s x >= s y))
  ULt -> ok (bool (x <  y))
  UGt -> ok (bool (x >  y))
  ULe -> ok (bool (x <= y))
  UGe -> ok (bool (x >= y))
  LAnd -> ok (bool (x /= 0 && y /= 0))
  LOr  -> ok (bool (x /= 0 || y /= 0))
  where
    ok = Just . wrap
    s = toSigned 64
    sar n = toSigned n x `shiftR` fromInteger (min 64 y)
    sdiv n f =
      let a = toSigned n x; b = toSigned n y
      in if b == 0 || (b == -1 && a == negate (2 ^ (n - 1))) then Nothing else ok (a `f` b)

-- | One straight-line statement. Control statements do not occur inside
-- blocks or the structured tree's statements.
execStmt :: Cfg -> St -> Stmt -> Either String (St, [Event])
execStmt cfg st s = case s of
  Set r e -> do
    v <- val e
    pure (setReg cfg r v st, [])
  Store a n e -> do
    x <- val a; v <- val e
    pure (storeMem x n v st, [])
  Call t _ args res -> do
    tv <- val t
    avs <- mapM (val . snd) args
    let out r = wrap (fromIntegral (hashStr (r ++ show (tv : avs))))
        st' = foldl (\acc r -> setReg cfg r (out r) acc) st (cfgResults cfg)
        -- what the call destroys besides its results has no value after it
        destroyed = [ r | r <- cfgClobber cfg tv, r `notElem` cfgResults cfg ]
    _ <- pure res
    pure (st' { stUndef = S.union (stUndef st') (S.fromList destroyed) }, [ECall tv avs])
  Comment _   -> pure (st, [])
  Intrinsic _ -> pure (st, [])
  Todo t _    -> Left ("TODO " ++ t)
  _           -> Left ("control statement inside a block: " ++ show s)
  where val e = maybe (Left ("no value: " ++ show e)) Right (evalE st e)

setReg :: Cfg -> String -> Integer -> St -> St
setReg cfg r v st = st { stRegs = M.insert r (v `mod` (2 ^ cfgBits cfg r)) (stRegs st), stUndef = S.delete r (stUndef st) }

hashStr :: String -> Word64
hashStr = foldl (\h c -> (h `xor` fromIntegral (fromEnum c)) * 1099511628211) 14695981039346656037

-- ---------------------------------------------------------------------------
-- Basic blocks
-- ---------------------------------------------------------------------------

-- | Run blocks from the entry until a return, with a step budget.
runBlocks :: Cfg -> Int -> Word64 -> [Block] -> St -> Outcome
runBlocks cfg fuel0 entry bs st0 = go fuel0 entry st0 []
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    go fuel a st evs
      | fuel <= 0 = OutOfFuel
      | otherwise = case M.lookup a byA of
          Nothing -> Undefined ("jump to missing block " ++ show a)
          Just b  -> case stmts st (bStmts b) evs of
            Left err -> Undefined err
            Right (st', evs') -> term (fuel - 1) st' evs' (bTerm b)
    stmts st [] evs = Right (st, evs)
    stmts st (s : ss) evs = do
      (st', e) <- execStmt cfg st s
      stmts st' ss (evs ++ e)
    term fuel st evs t = case t of
      TRet rs -> case mapM (evalE st . snd) rs of
        Nothing -> Undefined "return value"
        Just vs -> Done st evs vs
      TFall n -> go fuel n st evs
      TGoto n -> go fuel n st evs
      TIf c tk nt -> case evalE st c of
        Nothing -> Undefined "condition"
        Just v  -> go fuel (if v /= 0 then tk else nt) st evs
      TSwitch e ts -> case evalE st e of
        Just i | i < toInteger (length ts) -> go fuel (ts !! fromInteger i) st evs
        _ -> Undefined "switch index"
      TEnd -> Undefined "end of lifted code"

-- ---------------------------------------------------------------------------
-- Structured C
--
-- The tree is compiled to flat code (labels and jumps), which gives gotos
-- into and out of nested statements their C meaning without a special
-- case for each shape.
-- ---------------------------------------------------------------------------

data Flat
  = FStmt Stmt
  | FLabel Lbl
  | FJump Lbl
  | FJumpIf Expr Bool Lbl              -- ^ jump when the condition is (non)zero
  | FRet [Expr]
  | FRetCall Stmt
  | FTable Expr [Lbl] (Maybe Lbl)      -- ^ index, targets, where an index out of range goes
  | FBad String                        -- ^ a statement with no meaning here

data Lbl = LAddr Word64 | LGen Int
  deriving (Eq, Ord, Show)

-- | The structured C (typed) as flat lowered code, as the printer lowers it.
flatten :: [C] -> [Flat]
flatten cs0 = fst (goList Nothing cs0 0)
  where
    ls = Lo.lowerStmt
    lx :: T.Expr w -> Expr
    lx = Lo.exact
    retVal (T.Arg r e) = case ls (T.Set r e) of
      Set _ v -> v
      _       -> lx e
    goList brk cs n = foldl (\(acc, k) c -> let (f, k') = go brk c k in (acc ++ f, k')) ([], n) cs
    go brk c n = case c of
      CStmt s      -> ([FStmt (ls s)], n)
      CLabel a     -> ([FLabel (LAddr a)], n)
      CGoto a      -> ([FJump (LAddr a)], n)
      CIfGoto e a  -> ([FJumpIf (lx e) True (LAddr a)], n)
      CBreak       -> (maybe [FBad "break outside a loop"] (\b -> [FJump b]) brk, n)
      CIfBreak e   -> (maybe [FBad "break outside a loop"] (\b -> [FJumpIf (lx e) True b]) brk, n)
      CRet rs      -> ([FRet (map retVal rs)], n)
      CRetCall s   -> ([FRetCall (ls s)], n)
      CSwitch (T.SomeExpr e) ts -> ([FTable (lx e) (map LAddr ts) Nothing], n)
      CIf e th el ->
        let lElse = LGen n; lEnd = LGen (n + 1)
            (t, n1) = goList brk th (n + 2)
            (f, n2) = goList brk el n1
        in ([FJumpIf (lx e) False lElse] ++ t ++ [FJump lEnd, FLabel lElse] ++ f ++ [FLabel lEnd], n2)
      CLoop k body ->
        let top = LGen n; cont = LGen (n + 1); exit = LGen (n + 2)
            (b, n1) = goList (Just exit) body (n + 3)
        in case k of
             Forever   -> ([FLabel top] ++ b ++ [FLabel cont, FJump top, FLabel exit], n1)
             DoWhile e -> ([FLabel top] ++ b ++ [FLabel cont, FJumpIf (lx e) True top, FLabel exit], n1)
             While e   -> ([FLabel top, FJumpIf (lx e) False exit] ++ b ++ [FLabel cont, FJump top, FLabel exit], n1)
             For i e u -> ([FStmt (ls i), FLabel top, FJumpIf (lx e) False exit] ++ b
                           ++ [FLabel cont, FStmt (ls u), FJump top, FLabel exit], n1)
      CSwitchS (T.SomeExpr e) arms ->
        let exit = LGen n
            lbls = [ LGen (n + 1 + k) | k <- [0 .. length arms - 1] ]
            (bodies, n1) = foldl (\(acc, k) (l, (_, body)) ->
                                    let (f, k') = goList (Just exit) body k in (acc ++ [FLabel l] ++ f, k'))
                                 ([], n + 1 + length arms) (zip lbls arms)
            maxI = maximum (0 : concatMap fst arms)
            table = [ case [ l | (l, (is, _)) <- zip lbls arms, i `elem` is ] of
                        (l : _) -> l
                        []      -> exit
                    | i <- [0 .. maxI] ]
        in ([FTable (lx e) table (Just exit)] ++ bodies ++ [FLabel exit], n1)

-- | Run structured C. Falling off the end returns no value. A call means
-- what the printer makes of it: it assigns its results ('Call''s last
-- field), and every other register keeps its value. A register the call
-- destroys and the code reads is then a value the machine does not have
-- (no result in the reference run) or a result the call must name.
runC :: Cfg -> Int -> [C] -> St -> Outcome
runC cfg fuel0 cs st0 = go fuel0 0 st0 []
  where
    asPrinted s = case s of
      Call _ _ _ res -> cfg { cfgResults = res, cfgClobber = const [] }
      _              -> cfg
    code = flatten cs
    n = length code
    arr = M.fromList (zip [0 ..] code)
    labels = M.fromList [ (l, i) | (i, FLabel l) <- zip [0 :: Int ..] code ]
    jump fuel l st evs = case M.lookup l labels of
      Just i  -> go (fuel - 1) i st evs
      Nothing -> Undefined ("no label " ++ show l)
    go fuel pc st evs
      | fuel <= 0 = OutOfFuel
      | pc >= n   = Done st evs []
      | otherwise = case arr M.! pc of
          FStmt s -> case execStmt (asPrinted s) st s of
            Left err -> Undefined err
            Right (st', e) -> go fuel (pc + 1) st' (evs ++ e)
          FLabel _ -> go fuel (pc + 1) st evs
          FJump l  -> jump fuel l st evs
          FJumpIf e want l -> case evalE st e of
            Nothing -> Undefined "condition"
            Just v | (v /= 0) == want -> jump fuel l st evs
                   | otherwise        -> go fuel (pc + 1) st evs
          FRet es -> maybe (Undefined "return value") (Done st evs) (mapM (evalE st) es)
          FRetCall s@(Call _ _ _ res) -> case execStmt (asPrinted s) st s of
            Left err -> Undefined err
            Right (st', e) -> maybe (Undefined "return value") (Done st' (evs ++ e))
                                    (mapM (evalE st' . RegE) (take 1 res))
          FRetCall _ -> Undefined "return of a non-call"
          FBad why -> Undefined why
          FTable e ls dflt -> case evalE st e of
            Just i | i < toInteger (length ls) -> jump fuel (ls !! fromInteger i) st evs
            _ -> maybe (Undefined "switch index") (\l -> jump fuel l st evs) dflt
