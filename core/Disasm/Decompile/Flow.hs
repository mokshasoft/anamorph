-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | Dataflow passes of the decompiler on the typed IR, all CPU-agnostic
-- (CPU facts come from the 'RegModel'):
--
--  * 'annotateCalls': attach argument registers to each call.
--  * 'liveness' / 'dse': global liveness and dead-store elimination.
--  * 'foldTemps': fold a temporary into its only use.
--  * 'foldConds': merge chains of conditional branches into && / ||.
--  * 'boundSwitches' / 'pruneUnreachable': trim jump tables, drop dead blocks.
--
-- Liveness works on register names (a value's width does not matter to
-- whether it is read).
module Disasm.Decompile.Flow
  ( lowerSimplified
  , lowerStmtS
  , annotateCalls
  , someRegOf
  , LiveCfg(..)
  , liveness
  , liveIn
  , liveIns
  , dse
  , foldTemps
  , foldConds
  , constBranches
  , boundSwitches
  , pruneUnreachable
  , threadJumps
  , onward
  , termRegs
  , stmtNames
  , predMap
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(bStart, bStmts, bTerm)
  , Cases(Cases)
  , CfgStmt(succsOf)
  , TBlock
  , Term(TIf, TRet, TSwitch)
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , lowerBlock
  , mapTargets
  , mapTTerm
  , ttermExprs
  )
import           Disasm.IR
  ( RegModel(rmIO, rmRegs, rmVirtual)
  , callClobbers
  , rmCallerSave
  , rmOverlaps
  , rmParts
  , rmSplit
  , usualArgs
  )
import qualified Disasm.IR as L
import qualified Disasm.IR.Lower as Lo
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Conv(Own)
  , Conv(Std)
  , Expr(Const, Logic, RegE, Rel)
  , LogOp(LAnd, LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName, regW)
  , RelOp(UGe, UGt, ULe, ULt)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Set, Store, Todo)
  , W(W1)
  , cnst
  , hasMem
  , mapStmtExprs
  , regsOf
  , someName
  , stmtReads
  , substReg
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (notE, simplifyT)

-- | A typed block in the lowered IR, every expression simplified with
-- 'L.simplifyE' (the printer reads that form).
lowerSimplified :: TBlock -> Block
lowerSimplified b =
  let b' = lowerBlock b
      t' = case bTerm b' of
        TIf c x y    -> TIf (L.simplifyE c) x y
        TSwitch e ts -> TSwitch (L.simplifyE e) ts
        TRet rs      -> TRet [ (r, L.simplifyE e) | (r, e) <- rs ]
        t            -> t
  in b' { bStmts = map simplifyStmt (bStmts b'), bTerm = t' }

-- | A statement lowered and simplified, as 'lowerSimplified' does.
lowerStmtS :: Stmt -> L.Stmt
lowerStmtS = simplifyStmt . Lo.lowerStmt

simplifyStmt :: L.Stmt -> L.Stmt
simplifyStmt s = case s of
  L.Set r e            -> L.Set r (f e)
  L.Store a n e        -> L.Store (f a) n (f e)
  L.Call t ks args res -> L.Call (f t) ks [ (r, f e) | (r, e) <- args ] res
  L.IfGoto c t         -> L.IfGoto (f c) t
  L.Switch e ts        -> L.Switch (f e) ts
  _                    -> s
  where f = L.simplifyE

-- ---------------------------------------------------------------------------
-- Call arguments
-- ---------------------------------------------------------------------------

-- | Attach arguments to every call: a direct call to a function whose
-- parameters are known gets exactly those registers; any other call (an
-- indirect one, or to code whose parameters are unknown) may read every
-- argument register, so it gets all of them: a value passed through
-- unchanged from the caller's own parameters is an argument too
-- (a part of a register already passed whole would only repeat it). A
-- direct call with the usual convention to a function whose clobbers are
-- known keeps the caller-save registers it leaves alone.
annotateCalls :: RegModel -> (Word64 -> Maybe [String]) -> (Word64 -> Maybe [String]) -> (Word64 -> [(String, Integer)]) -> TBlock -> TBlock
annotateCalls rm params clobbers leaves b = b { bStmts = concatMap (\s -> ann s : modesAfter s) (bStmts b) }
  where
    ann s = case s of
      Call t c _ res ->
        let rs = case t of
              Const g | Just ps <- params (fromInteger g) -> ps
              _ -> [ r | r <- usualArgs rm, not (any (\w -> w /= r && r `elem` rmParts rm w) (usualArgs rm)) ]
            c' = case (t, c) of
              (Const g, Std _) | Just cs <- clobbers (fromInteger g) ->
                Std [ someRegOf rm r | r <- rmCallerSave rm, r `notElem` cs ]
              _ -> c
        in Call t c' [ Arg r (RegE r) | n <- rs, SomeReg r <- [someRegOf rm n] ] res
      _ -> s
    -- the constants the callee leaves in mode registers
    modesAfter s = case s of
      Call (Const g) (Std _) _ _ -> [ Set r (withKnown (regW r) (cnst v)) | (n, v) <- leaves (fromInteger g), SomeReg r <- [someRegOf rm n] ]
      _ -> []

-- | A register the register model names (an argument, a result, the
-- stack pointer, a part of a split register), from the architecture's
-- register file. The test suite checks every such name is in it
-- ("register file closed").
someRegOf :: RegModel -> String -> SomeReg
someRegOf rm n = M.findWithDefault missing n (rmRegs rm)
  where missing = error ("register " ++ n ++ " is not in the register file (rmRegs)")

-- ---------------------------------------------------------------------------
-- Names
-- ---------------------------------------------------------------------------

-- | The registers a terminator reads.
termRegs :: TTerm -> [String]
termRegs t = concat [ map someName (regsOf e) | SomeExpr e <- ttermExprs t ]

-- | The registers a statement reads, by name.
stmtNames :: Stmt -> [String]
stmtNames = map someName . stmtReads

namesOf :: Expr w -> [String]
namesOf = map someName . regsOf

predMap :: CfgStmt s => [BlockOf s] -> M.Map Word64 [Word64]
predMap bs = M.map nub (M.fromListWith (++) [ (s, [bStart b]) | b <- bs, s <- succsOf (bTerm b) ])

-- ---------------------------------------------------------------------------
-- Liveness and dead-store elimination
--
-- Backward, over exact register names: reading r makes r live; writing r
-- kills the registers it wholly overwrites; a write is live when any
-- register overlapping it is. Unknown code (TODO, a jump out of the
-- lifted region) makes everything live, so the result stays sound.
-- ---------------------------------------------------------------------------

data LiveCfg = LiveCfg
  { lcRm      :: RegModel
  , lcAll     :: S.Set String                -- ^ "everything": unknown code reads this
  , lcAtRet   :: [Arg] -> S.Set String       -- ^ live at a return
  , lcCallRd  :: SomeExpr -> S.Set String    -- ^ extra regs a call to this target reads
                                             --   (stack slots holding its stack arguments)
  , lcResults :: SomeExpr -> S.Set String -> [SomeReg]  -- ^ results of a call used afterwards
  , lcKeep    :: SomeExpr -> Bool            -- ^ keep a dead write of this value (I/O read)
  }

-- | Live registers at the end of each block's statements.
liveness :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveness cfg bs = go (M.fromList [ (bStart b, S.empty) | b <- bs ])
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    go m = let m' = M.fromList [ (bStart b, outOf m b) | b <- bs ]
           in if m' == m then m else go m'
    outOf m b = expandLive (lcRm cfg) $ case bTerm b of
      TTRet rs -> lcAtRet cfg rs
      TTEnd    -> lcAll cfg
      t        -> S.unions (S.fromList (termRegs t) : [ inOf m s | s <- succsOf t ])
    inOf m a = case M.lookup a byA of
      Nothing -> lcAll cfg
      Just b  -> snd (backBlock cfg (M.findWithDefault S.empty a m) (bStmts b))

-- | Registers live on entry to the function.
liveIn :: LiveCfg -> Word64 -> [TBlock] -> S.Set String
liveIn cfg entry bs = case [ b | b <- bs, bStart b == entry ] of
  (b : _) -> snd (backBlock cfg (M.findWithDefault S.empty entry (liveness cfg bs)) (bStmts b))
  []      -> S.empty

-- | Drop dead register writes and record which call results are used.
dse :: LiveCfg -> [TBlock] -> [TBlock]
dse cfg bs = [ b { bStmts = fst (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) (bStmts b)) } | b <- bs ]
  where lv = liveness cfg bs

backBlock :: LiveCfg -> S.Set String -> [Stmt] -> ([Stmt], S.Set String)
backBlock cfg liveEnd ss = foldr step ([], expandLive (lcRm cfg) liveEnd) ss
  where
    rm = lcRm cfg
    killAll live rs = foldr (\r l -> foldr S.delete l (rmParts rm r)) live rs
    reads es = expandLive rm (S.fromList (concat [ namesOf e | SomeExpr e <- es ]))
    step s (acc, live) = case s of
      Set r e
        | not (any (`S.member` live) (rmOverlaps rm (regName r))) && not (lcKeep cfg (SomeExpr e))
          && not (rmIO rm (regName r)) -> (acc, live)
        | otherwise -> (s : acc, S.union (reads [SomeExpr e]) (killAll live [regName r]))
      -- Every call's results are the registers read after it that it may
      -- write ('lcResults'), whatever its convention: a register a call
      -- writes and the code then reads is assigned by the call in the C.
      Call t c args _ ->
        let res = lcResults cfg (SomeExpr t) live
            -- a helper with its own convention (C28x FFC) may read any
            -- machine register (its reads are not known until its return
            -- is) and need not change any: what is live after it is live
            -- before it
            liveBefore = case c of
              Own _ -> S.union live (expandLive rm (lcAll cfg))
              Std _ ->
                  S.unions [ killAll live (callClobbers rm c)
                           , reads (SomeExpr t : [ SomeExpr e | Arg _ e <- args ])
                           , expandLive rm (lcCallRd cfg (SomeExpr t)) ]
        in (Call t c args res : acc, liveBefore)
      -- an unlifted instruction reads what its plugin says; it may write
      -- anything, so it kills nothing
      Todo _ (ReadsRegs rs) -> (s : acc, S.union live (expandLive rm (S.fromList (map someName rs))))
      Todo _ ReadsAny       -> (s : acc, S.union live (expandLive rm (lcAll cfg)))
      _      -> (s : acc, S.union live (expandLive rm (S.fromList (stmtNames s))))

-- | A register that is exactly a pair of halves is live as its halves, so
-- writing both halves kills it (C28x: MOV AL; MOV AH; then reading ACC).
expandLive :: RegModel -> S.Set String -> S.Set String
expandLive rm = S.fromList . concatMap go . S.toList
  where go r = case rmSplit rm r of
                 [] -> [r]
                 hs -> concatMap go hs

-- | Live registers on entry to each block.
liveIns :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveIns cfg bs = M.fromList [ (bStart b, snd (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) (bStmts b))) | b <- bs ]
  where lv = liveness cfg bs

-- | Fold a temporary into its only use: @r = e; ...; x = f(r)@ becomes
-- @x = f(e)@ when r is read exactly once and is dead afterwards. This is
-- what turns @r0 = RCC->CR; r0 = r0 | 1; RCC->CR = r0@ into
-- @RCC->CR = RCC->CR | 1@. It never changes the order of memory accesses:
-- when e reads memory, only register-only statements may lie between the
-- definition and the use; nothing in between may write r or anything e
-- reads; the use may not read r twice (a load is never duplicated).
foldTemps :: LiveCfg -> [TBlock] -> [TBlock]
foldTemps cfg bs
  | count next < count bs = foldTemps cfg next    -- a fold can leave another temporary with one use
  | otherwise             = next
  where
    next = [ foldBlock b | b <- bs ]
    count = sum . map (length . bStmts)
    rm   = lcRm cfg
    ins  = liveIns cfg bs
    ov r = rmOverlaps rm r
    readsR r s = any (`elem` ov r) (stmtNames s)
    foldBlock b =
      let succIn = S.unions [ M.findWithDefault (lcAll cfg) x ins | x <- succsOf (bTerm b) ]
          outLive = case bTerm b of
            TTRet _ -> lcAtRet cfg []
            TTEnd   -> lcAll cfg
            _       -> succIn
          (ss, t) = go outLive (bStmts b) (bTerm b)
      in b { bStmts = ss, bTerm = t }
    go _ [] t = ([], t)
    go out (s@(Set r e) : rest) t
      | not (rmVirtual rm (regName r)), Just (rest', t') <- tryFold out r e rest t = go out rest' t'
      | otherwise = let (more, t') = go out rest t in (s : more, t')
    go out (s : rest) t = let (more, t') = go out rest t in (s : more, t')

    tryFold :: S.Set String -> Reg w -> Expr w -> [Stmt] -> TTerm -> Maybe ([Stmt], TTerm)
    tryFold out r e rest t =
      let rn = regName r
          (between, after) = break (readsR rn) rest
          okBetween = all okMid between
          okMid s = case s of
            Set w e' -> not (any (`elem` ov (regName w)) (rn : namesOf e))
                        && not (any (`elem` ov (regName w)) (concatMap ov (namesOf e)))
                        && not (hasMem e && hasMem e')
            Store{}  -> not (hasMem e)
            Comment _ -> True
            _        -> False
          once s = length (filter (`elem` ov rn) (stmtNames s)) == 1 && rn `elem` stmtNames s
          sub :: Expr v -> Expr v
          sub = simplifyT . substReg r e
      in if not okBetween then Nothing else case after of
           (u : rest2)
             | once u, deadAfter out rn u rest2 t ->
                 Just (between ++ [mapStmtExprs sub u] ++ rest2, t)
             | otherwise -> Nothing
           [] | termUses rn t == 1, not (any (`elem` ov rn) (S.toList out)) ->
                 Just (between, mapTTerm sub t)
              | otherwise -> Nothing

    termUses r t = length (filter (== r) (termRegs t)) + length (filter (\x -> x /= r && x `elem` ov r) (termRegs t)) * 100
    -- r is dead after statement u (followed by rest, then the terminator)
    deadAfter out r u rest t
      | writesAll u = True
      | otherwise = walk rest
      where
        writesAll (Set w _) = r `elem` rmParts rm (regName w)
        writesAll _         = False
        walk [] = not (any (`elem` ov r) (termRegs t)) && not (any (`elem` ov r) (S.toList out))
        walk (s : more)
          | readsR r s = False
          | writesAll s = True
          | Call _ c@(Std _) _ _ <- s, r `elem` callClobbers rm c = True
          | Todo _ _ <- s = False
          | otherwise = walk more

-- ---------------------------------------------------------------------------
-- Short-circuit conditions
-- ---------------------------------------------------------------------------

-- | Merge a conditional branch into the one before it when the second is
-- reached only from the first and does nothing else:
--
-- > A: if (c1) goto T; B: if (c2) goto T; N:   =>  A: if (c1 || c2) goto T; N:
-- > A: if (c1) goto N; B: if (c2) goto T; N:   =>  A: if (!c1 && c2) goto T; N:
--
-- c2 was computed from the state at the end of A (B is empty and its only
-- predecessor is A), so evaluating it there is exact.
foldConds :: Word64 -> [TBlock] -> [TBlock]
foldConds entry = go
  where
    go bs = case merge (predMap bs) bs of
      Just bs' -> go bs'
      Nothing  -> bs
    merge preds (a : b : rest)
      | TTIf c1 t1 n1 <- bTerm a, n1 == bStart b, t1 /= n1
      , null (bStmts b), bStart b /= entry
      , M.lookup (bStart b) preds == Just [bStart a]
      , TTIf c2 t2 n2 <- bTerm b
      , Just t' <- combine c1 t1 c2 t2 n2
      = Just (a { bTerm = t' } : rest)
      | otherwise = (a :) <$> merge preds (b : rest)
    merge _ _ = Nothing
    combine c1 t1 c2 t2 n2
      | t2 == t1  = Just (TTIf (Logic LOr c1 c2) t1 n2)
      | n2 == t1  = Just (TTIf (Logic LAnd (notE c1) c2) t2 n2)
      | otherwise = Nothing

-- | A condition that became constant is no branch: what it never reaches
-- goes away.
constBranches :: Word64 -> [TBlock] -> [TBlock]
constBranches entry = pruneUnreachable entry . map fixed
  where
    fixed b = case bTerm b of
      TTIf (Const 0) _ n -> b { bTerm = TTFall n }
      TTIf (Const _) t _ -> b { bTerm = TTGoto t }
      _                  -> b

-- ---------------------------------------------------------------------------
-- Jump tables and reachability
-- ---------------------------------------------------------------------------

-- | A jump table's length is not always visible next to it (the bounds
-- check can sit in another block that then jumps to the table). Every
-- path into the switch passes a guard @if (idx >= n) goto default@ on the
-- same index (through empty jump-only blocks): cases from n on are
-- unreachable and are dropped. Exact: those entries can never be taken.
-- (The index and the guard's operand are compared by value: the guard may
-- compare it widened.)
boundSwitches :: [TBlock] -> [TBlock]
boundSwitches bs = map trim bs
  where
    preds = predMap bs
    byA   = M.fromList [ (bStart b, b) | b <- bs ]
    trim b = case bTerm b of
      TTSwitch e (Cases arms Nothing) | Just n <- bound (3 :: Int) (key e) (bStart b) ->
        b { bTerm = TTSwitch e (Cases [ (ks', t) | (ks, t) <- arms, let ks' = filter (< n) ks, not (null ks') ] Nothing) }
      _ -> b
    key :: Expr w -> L.Expr
    key = L.simplifyE . Lo.exact
    bound d e s = case M.findWithDefault [] s preds of
      [] -> Nothing
      ps -> maximum <$> mapM (\p -> via d e s p) ps
    via d e s p = case M.lookup p byA of
      Nothing -> Nothing
      Just pb -> case bTerm pb of
        TTIf c t n
          | n == s, t /= s -> guardOut c
          | t == s, n /= s -> guardIn c
        TTGoto _ | null (bStmts pb), d > 0 -> bound (d - 1) e p
        TTFall _ | null (bStmts pb), d > 0 -> bound (d - 1) e p
        _ -> Nothing
      where
        -- taken edge leaves the switch: the switch runs when c is false
        guardOut :: Expr 'W1 -> Maybe Integer
        guardOut (Rel UGe x (Const k)) | key x == e = Just k
        guardOut (Rel UGt x (Const k)) | key x == e = Just (k + 1)
        guardOut _ = Nothing
        -- taken edge enters the switch: it runs when c is true
        guardIn :: Expr 'W1 -> Maybe Integer
        guardIn (Rel ULt x (Const k)) | key x == e = Just k
        guardIn (Rel ULe x (Const k)) | key x == e = Just (k + 1)
        guardIn _ = Nothing

-- | A jump to a block that only jumps on goes where that one does (Thumb-2
-- reaches a far target by hops; a shared return is then out of sight).
threadJumps :: Word64 -> [TBlock] -> [TBlock]
threadJumps entry bs = onward (pruneUnreachable entry [ b { bTerm = mapTargets (follow S.empty) (bTerm b) } | b <- bs ])
  where
    hops = M.fromList [ (bStart b, t) | b <- bs, null (bStmts b), TTGoto t <- [bTerm b] ]
    follow seen a = case M.lookup a hops of
      Just t | a `S.notMember` seen -> follow (S.insert a seen) t
      _ -> a

-- | For the order the blocks are in: what does not go on to the next block
-- is a jump; of a condition, the side that does is the fallthrough.
onward :: [TBlock] -> [TBlock]
onward bs = zipWith go bs (map (Just . bStart) (drop 1 bs) ++ [Nothing])
  where
    go b next = b { bTerm = case bTerm b of
      TTFall n | Just n /= next -> TTGoto n
      TTIf c t n | Just n /= next, Just t == next -> TTIf (notE c) n t
      t -> t }

-- | Drop blocks no path from the entry reaches.
pruneUnreachable :: CfgStmt s => Word64 -> [BlockOf s] -> [BlockOf s]
pruneUnreachable entry bs = [ b | b <- bs, bStart b `S.member` seen ]
  where
    byA  = M.fromList [ (bStart b, b) | b <- bs ]
    seen = go S.empty [entry]
    go acc [] = acc
    go acc (a : w)
      | a `S.member` acc = go acc w
      | otherwise = case M.lookup a byA of
          Nothing -> go acc w
          Just b  -> go (S.insert a acc) (succsOf (bTerm b) ++ w)
