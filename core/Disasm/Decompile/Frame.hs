-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | The stack frame pass, on the typed IR: the stack pointer as its entry
-- value plus a constant everywhere, register save/restore pairs hidden,
-- and stack slots turned into variables.
module Disasm.Decompile.Frame
  ( Frame(..)
  , framePass
  , slotOff
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , TTerm(TTRet)
  , mapTTerm
  , ttermExprs
  )
import           Disasm.Decompile.Flow (someRegOf)
import           Disasm.IR
  ( RegModel(rmCallerSave, rmCallPush, rmLinkReg, rmSP, rmStackDown, rmVirtual)
  , callClobbers
  , rmOverlaps
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, Sub)
  , Expr(Bin, Const, MemE, RegE, ZExt)
  , Reg(Reg, regName, regW)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , SomeW(SomeW)
  , Stmt(Call, Set, Store, Todo)
  , SW(SW64)
  , W(W64)
  , bitsW
  , children
  , cnst
  , mapExpr
  , mapStmtExprs
  , regsOf
  , resize
  , signedAt
  , someName
  , someW
  , stmtExprs
  , stmtReads
  , subExprs
  , substReg
  , substWith
  , widthOf
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (simplifyT)
import           Numeric (showHex)

data Frame = Frame
  { frBlocks  :: [TBlock]
  , frSaved   :: [String]             -- ^ registers whose save/restore was hidden
  , frLocals  :: M.Map String Int     -- ^ stack slots turned into variables, size in bits
  , frSlots   :: M.Map String Integer -- ^ their offsets from the entry stack pointer
  , frNote    :: Maybe String         -- ^ why the frame was not (fully) analysed
  , frSpRange :: (Integer, Integer)   -- ^ lowest and highest stack-pointer offset from
                                      --   its entry value (the frame's extent, even where
                                      --   it is reached through a pointer)
  }

-- | Express the stack pointer as @sp0 + k@ (sp0 = its value on entry) at
-- every point, then:
--
--  * drop the stack-pointer adjustments (they only allocate the frame);
--  * hide a register's save in the entry block and its restores right
--    before returning, when the slot is used for nothing else;
--  * when the frame's address never escapes (no pointer to a slot is
--    computed), turn each stack slot accessed with one size at one offset
--    into a variable @local_N@ of that width. Calls are treated as reading
--    them all, as outgoing stack arguments live there.
--
-- If the stack pointer is ever set to something that is not a constant
-- offset, or two paths disagree, the function is left as it was.
--
-- @calleeSlots@ gives, for a call target, the offsets (from the callee's
-- own entry stack pointer) of the stack arguments it reads; the caller's
-- slots there become explicit arguments of the call.
framePass :: RegModel -> Int -> (SomeExpr -> [Integer]) -> Word64 -> [TBlock] -> Frame
framePass rm unitBits calleeSlots entry bs0 = case someRegOf rm <$> rmSP rm of
  Nothing -> Frame bs0 [] M.empty M.empty Nothing (0, 0)
  Just (SomeReg sp) -> withSp sp
  where
   withSp :: forall ws. Reg ws -> Frame
   withSp sp =
    let bs = framePointer rm sp at entry bs0
    in case spOffsets bs of
         Left why  -> Frame bs [] M.empty M.empty (Just why) (0, 0)
         Right offs -> finish (spRange offs bs) (map (rewriteSP offs) bs)
    where
    sp0 = Reg "sp0" (regW sp)
    -- sp0 + k, at the stack pointer's width
    at :: Integer -> Expr ws
    at k = simplifyT (Bin Add (RegE sp0) (withKnown (regW sp) (cnst k)))
    -- sp0 + k at another width: a wider register holds the widened address
    atW :: SW v -> Integer -> Maybe (Expr v)
    atW v k = case coerceW v (at k) of
      Just e -> Just e
      Nothing | bitsW v > bitsW (regW sp) -> Just (simplifyT (Bin Add (resize v (RegE sp0)) (withKnown v (cnst k))))
              | otherwise -> Nothing

    -- the stack pointer replaced by sp0 + o, and every address in the
    -- frame written as sp0 + c (a 16-bit stack pointer widened to form an
    -- address, then offset, reads zext(sp0) + c rather than
    -- zext(sp0 + o) - k)
    spSubst :: Integer -> Expr v -> Expr v
    spSubst o = mapExpr canon . simplifyT . substWith (\r -> if isSp r then coerceW (regW r) (at o) else Nothing)
    canon :: Expr v -> Expr v
    canon e = case e of
      RegE _ -> e
      _ | Just c <- slotOff e, Just e' <- atW (widthOf e) c -> e'
        | otherwise -> e

    -- One statement's effect on (stack pointer offset, frame registers).
    spStep :: (Integer, M.Map String Integer) -> Stmt -> Maybe (Integer, M.Map String Integer)
    spStep (o, fr) x = case x of
      Set r e | isSp r -> (\o' -> (o', fr)) <$> val e
      Set r e -> let fr' = foldr M.delete fr (rmOverlaps rm (regName r))
                 in Just (o, maybe fr' (\k -> M.insert (regName r) k fr') (val e))
      Call _ c _ _ -> Just (o, M.filterWithKey (\k _ -> k `notElem` callClobbers rm c) fr)
      Todo _ _ -> Just (o, M.empty)
      _ -> Just (o, fr)
      where
        val :: Expr v -> Maybe Integer
        val e = slotOff (simplifyT (substWith env e))
        env :: Reg v -> Maybe (Expr v)
        env r | isSp r = atW (regW r) o
              | Just k <- M.lookup (regName r) fr = atW (regW r) k
              | otherwise = Nothing

    isSp :: Reg v -> Bool
    isSp r = Just (regName r) == rmSP rm

    -- The stack pointer as sp0 + k at the start of every block, by forward
    -- dataflow. Other registers holding sp0 + k are tracked too (a frame
    -- pointer: @mov rbp, rsp@), so @mov rsp, rbp@ / @leave@ resolve even
    -- where the frame pointer is set up outside the entry block (gcc's
    -- shrink-wrapping: the prologue after an early-return test). At a join
    -- the stack pointer must agree; a frame register is kept where all
    -- paths agree on it.
    spOffsets bs = go (M.singleton entry (0, M.empty)) [entry]
      where
        byA = M.fromList [ (bStart b, b) | b <- bs ]
        go m [] = Right m
        go m (a : w) = case M.lookup a byA of
          Nothing -> go m w
          Just b  -> case foldl (\st x -> st >>= \st' -> spStep st' x) (Just (m M.! a)) (bStmts b) of
            Nothing -> Left "stack pointer not a constant offset"
            Just st -> push m w st (succsOf (bTerm b))
        push m w _ [] = go m w
        push m w st@(o, fr) (x : xs) = case M.lookup x m of
          Nothing -> push (M.insert x st m) (w ++ [x]) st xs
          Just (o', fr')
            | o' /= o   -> Left "stack depth differs between paths"
            | otherwise ->
                let fr2 = M.mapMaybe id (M.intersectionWith (\u v -> if u == v then Just u else Nothing) fr fr')
                in if M.size fr2 == M.size fr' then push m w st xs
                   else push (M.insert x (o, fr2) m) (w ++ [x]) st xs

    -- every offset the stack pointer takes: at block entries and after each
    -- statement
    spRange offs bs =
      let os = concat [ map fst (scanl (\st x -> fromMaybe st (spStep st x)) st0 (bStmts b))
                      | b <- bs, Just st0 <- [M.lookup (bStart b) offs] ]
      in (minimum (0 : os), maximum (0 : os))

    rewriteSP offs b = case M.lookup (bStart b) offs of
      Nothing -> b
      Just st0 ->
        let go st [] = ([], st)
            go st@(o, _) (s : rest) =
              let s'  = mapStmtExprs (spSubst o) s
                  -- remember the stack depth at each call (for stack arguments)
                  s'' = case s' of
                    Call t ks args res -> Call t ks (args ++ [Arg atSp (cnst o)]) res
                    _ -> s'
                  st' = fromMaybe st (spStep st s)
              in case s of
                   Set r _ | isSp r -> go st' rest
                   _ -> let (more, stEnd) = go st' rest in (s'' : more, stEnd)
            (ss, (oEnd, _)) = go st0 (bStmts b)
            t' = case bTerm b of
                   TTRet _ -> bTerm b
                   t       -> mapTTerm (spSubst oEnd) t
        in b { bStmts = ss, bTerm = t' }

    finish range bs1 =
      let accesses = concat [ accs (bStart b) i s | b <- bs1, (i, s) <- zip [0 :: Int ..] (bStmts b) ]
          escaped  = any escapes (concatMap bStmts bs1)
                     || any (\b -> or [ exprEscapes e | SomeExpr e <- ttermExprs (bTerm b) ]) bs1
          span' (c, n) = (c, c + toInteger (max 1 (n `div` unitBits)))
          overlap x y = let (a1, b1) = span' x; (a2, b2) = span' y in a1 < b2 && a2 < b1
          slots    = nub [ (c, n) | (c, n, _) <- accesses ]
          clashes x = any (\y -> y /= x && overlap x y) slots
          entryB   = M.lookup entry (M.fromList [ (bStart b, b) | b <- bs1 ])
          saves    = case entryB of
            Nothing -> []
            Just b  -> [ (c, bitsW (regW x), regName x, i)
                       | (i, Store a (RegE x)) <- zip [0 :: Int ..] (bStmts b)
                       , Just c <- [slotOff a]
                       , regName x `notElem` writtenBefore i (bStmts b)
                       , regName x `notElem` rmCallerSave rm || Just (regName x) == rmLinkReg rm
                       , not (isSp x), not (rmVirtual rm (regName x)) ]
          retBlock a = case M.lookup a (M.fromList [ (bStart b, b) | b <- bs1 ]) of
            Just b | TTRet _ <- bTerm b -> Just b
            _ -> Nothing
          isRestore x (blk, i, Load (Just y)) =
            y == x && isJust (retBlock blk)
            && maybe False (\b -> not (any ((x `elem`) . map someName . stmtReads) (drop (i + 1) (bStmts b)))
                                  && x `notElem` termRegs (bTerm b)) (retBlock blk)
          isRestore _ _ = False
          goodSave (c, n, x, i) =
            not (clashes (c, n))
            && and [ case k of
                       Stored j -> blk == entry && j == i
                       Load _   -> isRestore x (blk, j', k)
                   | (c', n', (blk, j', k)) <- accesses, c' == c, n' == n ]
          hidden   = [ (c, n, x) | sv@(c, n, x, _) <- saves, goodSave sv ]
          hiddenAt = S.fromList [ c | (c, _, _) <- hidden ]
          locals   = if escaped then M.empty else
                       M.fromList [ ((c, n), localName c) | (c, n) <- slots
                                  , not (c `S.member` hiddenAt), not (clashes (c, n)) ]
          localBits = M.fromList [ (nm, n) | ((_, n), nm) <- M.toList locals ]
          byOff     = M.fromList [ (c, (nm, n)) | ((c, n), nm) <- M.toList locals ]
          stackArgs t o = case someW (if unitBits == 8 then 32 else unitBits) of
            Just (SomeW ww) ->
              [ case M.lookup k byOff of
                  Just (nm, n) | Just (SomeW lw) <- someW n -> Arg (Reg "stk" ww) (resize ww (RegE (Reg nm lw)))
                  _ -> Arg (Reg "stk" ww) (withKnown ww (MemE (atSp0 k)))
              | c <- calleeSlots t, let k = o + push + c ]
            Nothing -> []
          -- the callee's entry sp: the call pushed its return address
          push = if rmStackDown rm then negate (rmCallPush rm) else rmCallPush rm
          rewrite s = case s of
            Call t ks args res ->
              let extra = concat [ stackArgs (SomeExpr t) (signedAt k k')
                                 | Arg r k@(Const k') <- args, regName r == "@sp" ]
              in [mapStmtExprs toLocal (Call t ks ([ a | a@(Arg r _) <- args, regName r /= "@sp" ] ++ extra) res)]
            Store a v@(RegE x) | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Set x v@(MemE a)   | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Store a e | Just c <- slotOff a, Just nm <- M.lookup (c, bitsW (widthOf e)) locals ->
              [Set (Reg nm (widthOf e)) (toLocal e)]
            _ -> [mapStmtExprs toLocal s]
          toLocal :: Expr v -> Expr v
          toLocal = mapExpr (\e -> case e of
            MemE a | Just c <- slotOff a, Just nm <- M.lookup (c, bitsW (widthOf e)) locals -> RegE (Reg nm (widthOf e))
            _ -> e)
          bs2 = [ b { bStmts = concatMap rewrite (bStmts b)
                    , bTerm  = mapTTerm toLocal (bTerm b) } | b <- bs1 ]
      in Frame bs2 (nub [ x | (_, _, x) <- hidden ]) localBits
               (M.fromList [ (nm, c) | ((c, _), nm) <- M.toList locals ])
               (if escaped then Just "frame address escapes: stack slots kept as memory" else Nothing)
               range

    localName c
      | rmStackDown rm = if c < 0 then "local_" ++ hx (negate c) else "stk_" ++ hx c
      | otherwise      = if c >= 0 then "local_" ++ hx c else "stk_m" ++ hx (negate c)
    hx k = showHex k ""

    writtenBefore i ss = [ regName r | Set r _ <- take i ss ]

    accs blk i s = case s of
      Store a e -> [ (c, bitsW (widthOf e), (blk, i, Stored i)) | Just c <- [slotOff a] ] ++ loads e
      Set y v@(MemE a) | Just c <- slotOff a -> [(c, bitsW (widthOf v), (blk, i, Load (Just (regName y))))]
      _ -> concat [ loads e | SomeExpr e <- stmtExprs s ]
      where loads :: Expr v -> [(Integer, Int, (Word64, Int, Access))]
            loads e = [ (c, bitsW (widthOf m), (blk, i, Load Nothing))
                      | SomeExpr m@(MemE a) <- subExprs e, Just c <- [slotOff a] ]

    escapes s = case s of
      -- flags (sub sp, #n sets them) only feed conditions
      Set r _ | rmVirtual rm (regName r) -> False
      Store a e | isJust (slotOff a) -> exprEscapes e
      _ -> or [ exprEscapes e | SomeExpr e <- stmtExprs s ]

    -- the frame's address is used other than to access a slot
    exprEscapes :: Expr v -> Bool
    exprEscapes e = case e of
      MemE a | isJust (slotOff a) -> False
      RegE r -> regName r == "sp0"
      _ -> or [ exprEscapes x | SomeExpr x <- children e ]

-- | The pseudo-register a call carries its stack depth in, until the frame
-- pass turns that into the call's stack arguments.
atSp :: Reg 'W64
atSp = Reg "@sp" SW64

-- | sp0 + k as a 64-bit address (for a stack argument read from memory: the
-- lowering reads only the address bits).
atSp0 :: Integer -> Expr 'W64
atSp0 k = simplifyT (Bin Add (RegE (Reg "sp0" SW64)) (cnst k))

-- | An expression at a width it is known to have.
coerceW :: SW v -> Expr u -> Maybe (Expr v)
coerceW v e = case testEquality v (widthOf e) of
  Just Refl -> Just e
  Nothing -> Nothing

data Def = forall w. Def !(Reg w) !(Expr w)

-- | A frame pointer: a register set once in the entry block to the stack
-- pointer plus a constant (@mov rbp, rsp@ after @push rbp@; @add r7, sp,
-- #0@) and otherwise only restored on the way out. Its reads are replaced
-- by the stack pointer expression it holds, so the frame pass sees its
-- slots as stack slots. Exact: the register holds that value at every
-- such read (the entry block runs first and nothing else writes it; calls
-- preserve it, being callee-saved).
framePointer :: RegModel -> Reg ws -> (Integer -> Expr ws) -> Word64 -> [TBlock] -> [TBlock]
framePointer rm sp at entry bs = case M.lookup entry byA of
  Just eb | entry `notElem` concatMap (succsOf . bTerm) bs
          , Just (i, Def f v) <- defn (bStmts eb)
          , regName f `notElem` (regName sp : rmCallerSave rm), not (rmVirtual rm (regName f))
          , okBlock (regName f) eb { bStmts = drop (i + 1) (bStmts eb) }
          , all (okBlock (regName f)) [ b | b <- bs, bStart b /= entry ] ->
      [ if bStart b == entry then rewriteEntry i f v b else rewriteOther f v b | b <- bs ]
  _ -> bs
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    -- first write of some register with sp + k, tracking sp through the block
    defn ss = go (0 :: Integer) (zip [0 :: Int ..] ss)
      where
        go _ [] = Nothing
        go o ((i, Set r e) : rest)
          | regName r == regName sp = case slotOff (spAt o e) of
              Just o' -> go o' rest
              Nothing -> Nothing
          | Just _ <- slotOff (spAt o e), regName sp `elem` map someName (regsOf e) = Just (i, Def r (spAt o e))
        go o (_ : rest) = go o rest
    spAt :: Integer -> Expr v -> Expr v
    spAt o = simplifyT . substWith (\r -> if regName r == regName sp then coerceW (regW r) (at o) else Nothing)
    -- in other blocks f is only restored, at the end of a returning block
    okBlock f b = case [ j | (j, Set g _) <- zip [0 :: Int ..] (bStmts b), regName g == f ] of
      [] -> True
      [j] | TTRet _ <- bTerm b ->
              not (any ((f `elem`) . map someName . stmtReads) (drop (j + 1) (bStmts b)))
              && f `notElem` termRegs (bTerm b)
      _ -> False
    -- sp0 is not a real register: the value is expressed through sp again
    -- (sp0 + k = sp + (k - o) at each point) by the normal pass, which runs
    -- next; here f is replaced by sp0 + k directly, which that pass keeps.
    rewriteEntry :: Int -> Reg w -> Expr w -> TBlock -> TBlock
    rewriteEntry i f v b =
      let (pre, rest) = splitAt i (bStmts b)
          b' = rewriteOther f v b { bStmts = drop 1 rest }
      in b' { bStmts = pre ++ bStmts b' }
    rewriteOther :: Reg w -> Expr w -> TBlock -> TBlock
    rewriteOther f v b =
      let (pre, post) = break isDef (bStmts b)
          isDef s = case s of { Set g _ -> regName g == regName f; _ -> False }
          sub :: Expr u -> Expr u
          sub = simplifyT . substReg f v
      in b { bStmts = map (mapStmtExprs sub) pre ++ post
           , bTerm = if null post then mapTTerm sub (bTerm b) else bTerm b }

data Access = Stored Int | Load (Maybe String)
  deriving (Eq)

-- | An address @sp0 + k@ (at any width: a 16-bit stack pointer is widened
-- to form a 32-bit address) as k.
slotOff :: Expr w -> Maybe Integer
slotOff e = case e of
  RegE r | regName r == "sp0" -> Just 0
  Bin Add a k@(Const v) -> (+ signedAt k v) <$> slotOff a
  Bin Sub a k@(Const v) -> subtract (signedAt k v) <$> slotOff a
  ZExt a -> slotOff a
  _ -> Nothing

termRegs :: TTerm -> [String]
termRegs t = concat [ map someName (regsOf e) | SomeExpr e <- ttermExprs t ]
