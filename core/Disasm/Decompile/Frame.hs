-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | The stack frame pass, on the typed IR: the stack pointer as its entry
-- value plus a constant everywhere, register save/restore pairs hidden,
-- and stack slots turned into variables.
module Disasm.Decompile.Frame
  ( Frame(..)
  , framePass
  , isStackArg
  , slotName
  , slotOff
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe)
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
  ( RegModel
        ( rmCallerSave, rmCallPush, rmIO, rmLinkReg, rmRegs, rmRetRegs, rmSP, rmStackDown, rmVirtual )
  , callClobbers
  , callPushes
  , rmOverlaps
  , rmParts
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Or, Sub)
  , Conv(Std)
  , Expr(Bin, Const, MemE, RegE, Shift, ZExt)
  , Reg(Reg, regName, regW)
  , ShOp(Shl, Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , SomeW(SomeW)
  , Stmt(Call, Set, Store, Todo)
  , SW(SW64)
  , W(W64, W8)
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
  , std
  , stmtExprs
  , stmtReads
  , subExprs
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
  , frIncoming :: [(Integer, Int)]    -- ^ the stack arguments read from slots kept as
                                      --   memory, offset and size in bits
  , frNote    :: Maybe String         -- ^ why the frame was not (fully) analysed
  , frSpRange :: (Integer, Integer)   -- ^ lowest and highest stack-pointer offset from
                                      --   its entry value (the frame's extent, even where
                                      --   it is reached through a pointer)
  }

-- | The variable for a stack slot, by its offset from the entry stack
-- pointer: the function's own, or one its caller filled.
slotName :: RegModel -> Integer -> String
slotName rm c
  | rmStackDown rm = if c < 0 then "local_" ++ hx (negate c) else "stk_" ++ hx c
  | otherwise      = if c >= 0 then "local_" ++ hx c else "stk_m" ++ hx (negate c)
  where hx k = showHex k ""

-- | What a call's argument on the stack is called: the callee's name for
-- the slot (stk_m4), but written so that it is no variable's name (the
-- caller may have a stk_m4 of its own).
stackArg :: String -> String
stackArg = map (\ch -> if ch == '_' then '.' else ch)

isStackArg :: String -> Bool
isStackArg = (== "stk.") . take 4

-- | Express the stack pointer as @sp0 + k@ (sp0 = its value on entry) at
-- every point, then:
--
--  * drop the stack-pointer adjustments (they only allocate the frame);
--  * hide a register's save in the entry block and its restores right
--    before returning, when the slot is used for nothing else;
--  * when the frame's address never escapes (no pointer to a slot is
--    computed), turn each stack slot into a variable @local_N@ of the
--    widest read of it. A read or a write of a part of it (the low word of
--    a 32-bit value) reads or changes those bits of the variable; a write
--    wider than what is read (a @push@ that makes room for two bytes) sets
--    each variable in it. Only slots that overlap without one holding the
--    other stay memory. Calls are treated as reading them all, as outgoing
--    stack arguments live there.
--
-- If the stack pointer is ever set to something that is not a constant
-- offset, or two paths disagree, the function is left as it was.
--
-- @calleeSlots@ gives, for a call target, the stack arguments it reads:
-- offsets from the callee's own entry stack pointer, and sizes; the caller's
-- slots there become explicit arguments of the call.
framePass :: RegModel -> Int -> (SomeExpr -> [(Integer, Int)]) -> Word64 -> [TBlock] -> Frame
framePass rm unitBits calleeSlots entry bs0 = case someRegOf rm <$> rmSP rm of
  Nothing -> Frame bs0 [] M.empty M.empty [] Nothing (0, 0)
  Just (SomeReg sp) -> withSp sp
  where
   withSp :: forall ws. Reg ws -> Frame
   withSp sp =
    case spOffsets bs0 of
      Left why   -> Frame bs0 [] M.empty M.empty [] (Just why) (0, 0)
      Right offs -> finish (spRange offs bs0) (deadAddrs (map (rewriteSP offs) bs0))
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

    -- the stack pointer, and each register that holds a frame address here
    -- (a frame pointer), replaced by sp0 + its offset, and every address in the
    -- frame written as sp0 + c (a 16-bit stack pointer widened to form an
    -- address, then offset, reads zext(sp0) + c rather than
    -- zext(sp0 + o) - k)
    spSubst :: (Integer, M.Map String Integer) -> Expr v -> Expr v
    spSubst st = mapExpr canon . simplifyT . substWith (held st)
    held :: (Integer, M.Map String Integer) -> Reg v -> Maybe (Expr v)
    held (o, fr) r
      | isSp r = atW (regW r) o
      | Just k <- M.lookup (regName r) fr = atW (regW r) k
      | otherwise = Nothing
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
      Call _ c _ _ -> Just (o, foldr M.delete fr (concatMap (rmOverlaps rm) (callClobbers rm c)))
      Todo _ _ -> Just (o, M.empty)
      _ -> Just (o, fr)
      where
        val :: Expr v -> Maybe Integer
        val e = slotOff (simplifyT (substWith (held (o, fr)) e))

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
              let s'  = mapStmtExprs (spSubst st) s
                  -- remember the stack depth at each call (for stack arguments)
                  s'' = case s' of
                    Call t ks args res -> Call t ks (args ++ [Arg atSp (cnst o)]) res
                    _ -> s'
                  st' = fromMaybe st (spStep st s)
              in case s of
                   Set r _ | isSp r -> go st' rest
                   _ -> let (more, stEnd) = go st' rest in (s'' : more, stEnd)
            (ss, stEnd') = go st0 (bStmts b)
            t' = case bTerm b of
                   TTRet _ -> bTerm b
                   t       -> mapTTerm (spSubst stEnd') t
        in b { bStmts = ss, bTerm = t' }

    -- Every use of a register that holds a frame address now says so itself.
    -- A write of one that nothing reads any more goes, or it would count as
    -- the address escaping: setting up the frame pointer, and an epilogue
    -- that takes the stack pointer back from it (@adds r7, #28; mov sp, r7;
    -- pop {r7}@). Likewise a load from the frame: a @pop {r3, pc}@ that only
    -- gives up the space is no read of the slot.
    deadAddrs bs = [ b { bStmts = fst (back liveAt b) } | b <- bs ]
      where
        back m b = foldr step ([], foldr gen (liveOut m b) (termRegs (bTerm b))) (bStmts b)
        step x (acc, live) = case x of
          Set r e | isJust (slotOff e) || fromSlot e, not (rmIO rm (regName r)), not (any (`S.member` live) (rmOverlaps rm (regName r))) -> (acc, live)
                  | otherwise -> (x : acc, foldr gen (foldr S.delete live (rmParts rm (regName r))) (map someName (stmtReads x)))
          Call _ c _ _ -> (x : acc, case c of
                             Std _ -> foldr gen (foldr S.delete live (callClobbers rm c)) (map someName (stmtReads x))
                             _     -> everything)
          Todo _ _ -> (x : acc, everything)
          _ -> (x : acc, foldr gen live (map someName (stmtReads x)))
        gen = S.insert
        fromSlot :: Expr v -> Bool
        fromSlot e = case e of { MemE a -> isJust (slotOff a); _ -> False }
        everything = M.keysSet (rmRegs rm)
        -- the caller may read the results, and what it expects to be kept
        atReturn = S.fromList (rmRetRegs rm) `S.union` (everything `S.difference` S.fromList (rmCallerSave rm))
        liveOut m b = case bTerm b of
          TTRet _ -> atReturn
          t | null (succsOf t) -> everything
            | otherwise -> S.unions [ M.findWithDefault S.empty x m | x <- succsOf t ]
        liveAt = settle (M.fromList [ (bStart b, S.empty) | b <- bs ])
        settle m = if m' == m then m else settle m'
          where m' = M.fromList [ (bStart b, snd (back m b)) | b <- bs ]

    finish range bs1 =
      let accesses = concat [ accs (bStart b) i s | b <- bs1, (i, s) <- zip [0 :: Int ..] (bStmts b) ]
                     ++ [ (c, bitsW (widthOf m), (bStart b, length (bStmts b), Load Nothing))
                        | b <- bs1, SomeExpr e <- ttermExprs (bTerm b), SomeExpr m@(MemE x) <- subExprs e, Just c <- [slotOff x] ]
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
          -- what is read, here and by callees, and what is written and never
          -- read: one that holds every other it overlaps is a variable, if
          -- every write to it can be said in variables too
          readAt   = nub ([ (c, n) | (c, n, (_, _, Load _)) <- accesses ] ++ passed)
          writtenAt = nub [ (c, n) | (c, n, (_, _, Stored _)) <- accesses ]
          regions  = readAt ++ [ x | x <- writtenAt, not (any (overlap x) readAt) ]
          variables = settled [ x | x@(c, n) <- regions, isJust (someW n)
                                  , not (any (`S.member` hiddenAt) [c .. snd (span' x) - 1])
                                  , and [ holds x y | y <- regions, overlap x y ] ]
          settled xs | length ok == length xs = xs
                     | otherwise              = settled ok
            where ok = [ x | x <- xs, and [ any (`holds` w) xs || sets xs w | w <- writtenAt, overlap x w ] ]
          -- everything read in a slot is in variables inside it
          sets xs w = and [ any (\x -> holds x r && holds w x) xs | r <- regions, overlap r w ]
          holds x y = let (a1, b1) = span' x; (a2, b2) = span' y in a1 <= a2 && b2 <= b1
          locals   = if escaped then M.empty else
                       M.fromList [ (x, slotName rm c) | x@(c, _) <- variables ]
          -- the variable a slot is in, and the slot's lowest bit there
          inLocal s@(c, _) = listToMaybe [ (nm, n, fromInteger (c - c') * unitBits) | (w@(c', n), nm) <- M.toList locals, holds w s ]
          readLocal :: SW v -> Integer -> Maybe (Expr v)
          readLocal w c = do
            (nm, n, sh) <- inLocal (c, bitsW w)
            SomeW lw <- someW n
            let v = RegE (Reg nm lw)
            pure (resize w (if sh == 0 then v else Shift Shr v (bitNo sh)))
          writeLocal :: Expr v -> Integer -> Maybe [Stmt]
          writeLocal e c
            | Just s <- writePart e c = Just [s]
            | inside@(_ : _) <- [ (nm, x) | (x, nm) <- M.toList locals, holds slot x ], sets variables slot =
                -- (the value once: it may read memory, or the variables)
                let v       = Reg (slotName rm c ++ "_w") (widthOf e)
                    (s0, u) = case e of { Const _ -> ([], e); _ -> ([Set v e], RegE v) }
                in Just (s0 ++ [ Set (Reg nm w) (resize w (Shift Shr u (bitNo (fromInteger (c' - c) * unitBits))))
                               | (nm, (c', n)) <- inside, Just (SomeW w) <- [someW n] ])
            | otherwise = Nothing
            where slot = (c, bitsW (widthOf e))
          writePart :: Expr v -> Integer -> Maybe Stmt
          writePart e c = do
            let k = bitsW (widthOf e)
            (nm, n, sh) <- inLocal (c, k)
            SomeW lw <- someW n
            let v    = Reg nm lw
                kept = 2 ^ n - 1 - (2 ^ k - 1) * 2 ^ sh :: Integer
                at'  = if sh == 0 then id else \x -> Shift Shl x (bitNo sh)
            pure (Set v (if k == n then resize lw e
                         else Bin Or (Bin And (RegE v) (withKnown lw (cnst kept))) (at' (resize lw e))))
          bitNo :: Int -> Expr 'W8
          bitNo = cnst . toInteger
          passed    = [ (o + pushed conv + c, n) | b <- bs1, Call t conv args _ <- bStmts b
                                          , Arg r k@(Const k') <- args, regName r == "@sp", let o = signedAt k k'
                                          , (c, n) <- calleeSlots (SomeExpr t) ]
          incoming c = if rmStackDown rm then c >= rmCallPush rm else c < negate (rmCallPush rm)
          stackRead = M.toList (M.fromListWith max [ (c, n) | (c, n, (_, _, Load _)) <- accesses, incoming c, not (c `S.member` hiddenAt)
                                                           , isNothing (inLocal (c, n)) ])
          localBits = M.fromList [ (nm, n) | ((_, n), nm) <- M.toList locals ]
          stackArgs conv t o =
            [ Arg (Reg (stackArg (slotName rm c)) ww) (fromMaybe (withKnown ww (MemE (atSp0 k))) (readLocal ww k))
            | (c, w) <- case t of { SomeExpr (Const _) -> calleeSlots t; _ -> outgoing o }
            , Just (SomeW ww) <- [someW w], let k = o + pushed conv + c ]
          -- The stack arguments of a call through a pointer, where no callee
          -- says what it reads: the slots next to the stack pointer, up to
          -- the first that nothing is written to, or that this function
          -- reads itself. (Their offsets are the callee's, as 'calleeSlots'.)
          outgoing o = next' firstArg
            where
              firstArg = if rmStackDown rm then rmCallPush rm else negate (rmCallPush rm)
              next' edge = case [ (c, w) | ((k, w), nm) <- M.toList locals
                                         , nm `S.member` written', nm `S.notMember` readHere
                                         , let c = k - o - pushed std, if rmStackDown rm then c == edge else snd (span' (c, w)) == edge ] of
                (c, w) : _ -> (c, w) : next' (if rmStackDown rm then snd (span' (c, w)) else c)
                []         -> []
          written'  = S.fromList [ nm | w <- writtenAt, (x, nm) <- M.toList locals, overlap x w ]
          readHere  = S.fromList [ nm | (c, n, (_, _, Load _)) <- accesses, Just (nm, _, _) <- [inLocal (c, n)] ]
          -- the callee's entry sp: the call pushed its return address
          pushed conv = if rmStackDown rm then negate (callPushes rm conv) else callPushes rm conv
          rewrite s = case s of
            Call t ks args res ->
              let extra = concat [ stackArgs ks (SomeExpr t) (signedAt k k')
                                 | Arg r k@(Const k') <- args, regName r == "@sp" ]
              in [mapStmtExprs toLocal (Call t ks ([ a | a@(Arg r _) <- args, regName r /= "@sp" ] ++ extra) res)]
            Store a v@(RegE x) | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Set x v@(MemE a)   | Just c <- slotOff a, (c, bitsW (widthOf v), regName x) `elem` hidden -> []
            Store a e | Just c <- slotOff a, Just ss <- writeLocal (toLocal e) c -> ss
            _ -> [mapStmtExprs toLocal s]
          toLocal :: Expr v -> Expr v
          toLocal = mapExpr (\e -> case e of
            MemE a | Just c <- slotOff a, Just v <- readLocal (widthOf e) c -> v
            _ -> e)
          bs2 = [ b { bStmts = concatMap rewrite (bStmts b)
                    , bTerm  = mapTTerm toLocal (bTerm b) } | b <- bs1 ]
      in Frame bs2 (nub [ x | (_, _, x) <- hidden ]) localBits
               (M.fromList [ (nm, c) | ((c, _), nm) <- M.toList locals ])
               stackRead
               (if escaped then Just "frame address escapes: stack slots kept as memory" else Nothing)
               range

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
