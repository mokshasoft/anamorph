-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Reference semantics of the IR: an interpreter for expressions,
-- statements and basic blocks. (The structured C tree has its own:
-- "Disasm.Decompile.RunC".)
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
--  * Memory is of cells of 'stCell' bits (the ISA's address unit: 8, but
--    16 on the word-addressed C28x), one at each address. A load of n bits
--    reads max 1 (n/c) cells little-endian; a store writes them.
--  * A register write keeps the register's low 'cfgBits' bits.
--  * 'Unk' has no value: evaluation gives 'Nothing'.
module Disasm.IR.Eval
  ( St(..)
  , Event(..)
  , Cfg(..)
  , Outcome(..)
  , initSt
  , initStCell
  , evalE
  , execStmt
  , runBlocks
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
  , caseFor
  )
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Fp, FpIs, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64,
          SDiv, SDiv64, Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod,
          UMulHi64, Xor )
  , Expr(Bin, Const, MemE, RegE, Sel, Un, Unk)
  , Stmt(Call, Comment, Intrinsic, Set, Store, Todo)
  , UnOp(Clz64, Ctz64, FpTo, Inv, Neg, Not, Popcnt, Sat32, SExt16, SExt32, SExt64, SExt8)
  )
import           Disasm.IR.Float (fpArith, fpFun, fpRel)

-- | Machine state: registers and memory of cells, each with a default for
-- locations never written (so random initial states need no enumeration).
data St = St
  { stRegs    :: !(M.Map String Integer)
  , stRegInit :: String -> Integer
  , stMem     :: !(M.Map Integer Integer)
  , stMemInit :: Integer -> Integer
  , stUndef   :: !(S.Set String)      -- ^ registers with no defined value (a
                                       --   call destroyed them): reading one
                                       --   has no result
  , stCell    :: !Int                 -- ^ a memory cell's bits (formal:
                                       --   Flow.Sem's Floats cp, cp + 1 bits)
  }

-- | What the outside world sees besides the final state.
data Event = ECall !Integer ![Integer]     -- ^ call: target, argument values
  deriving (Eq, Show)

data Cfg = Cfg
  { cfgBits    :: String -> Int        -- ^ register width
  , cfgResults :: [(String, String)]   -- ^ registers a call returns its value in, and the variables that get them
  , cfgClobber :: Integer -> [String]  -- ^ other registers a call to this
                                       --   target destroys
  }

data Outcome
  = Done !St ![Event] ![Integer]       -- ^ final state, events, returned values
  | Undefined !String                  -- ^ no defined result (Unk, x / 0, bad jump)
  | OutOfFuel

initSt :: (String -> Integer) -> (Integer -> Integer) -> St
initSt = initStCell 8

-- | A state whose memory's cells are of u bits.
initStCell :: Int -> (String -> Integer) -> (Integer -> Integer) -> St
initStCell u r m = St M.empty (wrap . r) M.empty ((`mod` (2 ^ u)) . m) S.empty u

wrap :: Integer -> Integer
wrap x = x `mod` (2 ^ (64 :: Int))

toSigned :: Int -> Integer -> Integer
toSigned n x = let m = 2 ^ n; v = x `mod` m in if v >= m `div` 2 then v - m else v

reg :: St -> String -> Integer
reg st r = M.findWithDefault (stRegInit st r) r (stRegs st)

-- the cells an access of n bits touches (at least one: formal Meaning.load)
cellsOf :: St -> Int -> [Integer]
cellsOf st n = [0 .. toInteger (max 1 (n `div` stCell st)) - 1]

loadMem :: St -> Integer -> Int -> Integer
loadMem st a n = sum [ cell (wrap (a + i)) * 2 ^ (toInteger (stCell st) * i) | i <- cellsOf st n ]
  where cell x = M.findWithDefault (stMemInit st x) x (stMem st)

storeMem :: Integer -> Int -> Integer -> St -> St
storeMem a n v st = st { stMem = foldr put (stMem st) (cellsOf st n) }
  where put i = M.insert (wrap (a + i)) ((v `shiftR` (stCell st * fromInteger i)) .&. (2 ^ stCell st - 1))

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
unop (FpTo o) x = fpFun o x
unop op x = Just $ case op of
  Neg    -> wrap (negate x)
  Not    -> bool (x == 0)
  Inv    -> wrap (complement x)
  SExt8  -> wrap (toSigned 8 x)
  SExt16 -> wrap (toSigned 16 x)
  SExt32 -> wrap (toSigned 32 x)
  SExt64 -> x
  Popcnt -> toInteger (popCount x)
  Sat32  -> wrap (max (negate 0x80000000) (min 0x7FFFFFFF (toSigned 64 x)))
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
  Fp n o -> fpArith o n x y
  FpIs n o -> bool <$> fpRel o n x y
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
    avs0 <- mapM (val . snd) args
    -- (an external call is given its real arguments, as Flow.Sem.Prog's
    -- `realArgs`: not the callee's entry stack pointer, `@sp`, nor the
    -- slot arguments, `stk.c`, which are in memory at its entry)
    let avs = [ v | ((n, _), v) <- zip args avs0, n /= "@sp", take 4 n /= "stk." ]
        out r = wrap (fromIntegral (hashStr (r ++ show (tv : avs))))
        st' = foldl (\acc (r, v) -> setReg cfg v (out r) acc) st results
        -- what the call destroys besides its results has no value after it
        destroyed = [ r | r <- cfgClobber cfg tv, r `notElem` map snd results ]
        -- the statement says, once the decompiler has filled it in
        results = if null res then cfgResults cfg else res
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
        Just i | Just a <- caseFor ts i -> go fuel a st evs
        _ -> Undefined "switch index"
      TEnd -> Undefined "end of lifted code"
