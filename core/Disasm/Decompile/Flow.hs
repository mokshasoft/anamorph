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
--  * 'pruneUnreachable': drop dead blocks.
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
  , liveAfterCalls
  , dse
  , expandLive
  , foldTemps
  , foldConds
  , constBranches
  , pruneUnreachable
  , threadJumps
  , onward
  , slotOff
  , termRegs
  , stmtNames
  , predMap
  ) where

import           Data.List (nub, tails)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, isNothing)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.Access (ioRead)
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , Term(TIf, TRet, TSwitch)
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet)
  , lowerBlock
  , mapTargets
  , mapTTerm
  , ttermExprs
  )
import           Disasm.IR
  ( RegModel(rmArgOrder, rmFloatReg, rmRareArgs, rmRegs, rmViews, rmVirtual)
  , Views(viewRows)
  , atDevice
  , callClobbers
  , rmCallerSave
  , rmIO
  , rmOverlaps
  , rmParts
  , rmSplit
  , usualArgs
  )
import qualified Disasm.IR as L
import qualified Disasm.IR.Lower as Lo
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Mul, Or, Sub, Xor)
  , Conv(Own)
  , Conv(Std)
  , Expr(Bin, Const, Logic, MemE, RegE, Sel, Shift, Un, ZExt)
  , KnownW
  , LogOp(LAnd, LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName, regW)
  , Res(Res)
  , ShOp(Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Set, Store, Todo)
  , SW
  , UnOp(Inv)
  , W(W8)
  , children
  , cnst
  , eqE
  , hasMem
  , mapExpr
  , mapStmtExprs
  , regsOf
  , resize
  , resVar
  , signedAt
  , someBits
  , someName
  , stmtExprs
  , stmtReads
  , subExprs
  , substReg
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (logicE, notE, simplifyT)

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
--
-- Floats are passed beside the others, in registers few functions take
-- arguments in. A call to a function nobody knows gets those the caller has
-- set since its start or the last call ('floatsSet'). And of the rare
-- argument registers (the low half of a 64-bit argument on the C28x) those
-- the caller wrote and has not read since: the value is for the callee. (A
-- flag computed from it is no reader: a 64-bit sum takes the carry of its
-- low half.)
annotateCalls :: RegModel -> (Word64 -> Maybe [String]) -> (Word64 -> Maybe [String]) -> (Word64 -> [(String, Integer)]) -> [TBlock] -> [TBlock]
annotateCalls rm params clobbers leaves bs =
  [ b { bStmts = concat [ ann (rs ++ fs) s : modesAfter s | (rs, (fs, s)) <- zip (leftForCall rm bs b) (floatsSet rm bs b) ] } | b <- bs ]
  where
    ann fs s = case s of
      Call t c _ res ->
        let rs = case t of
              Const g | Just ps <- params (fromInteger g) -> ps
              _ -> [ r | r <- usualArgs rm, not (any (\w -> w /= r && r `elem` rmParts rm w) (usualArgs rm)) ] ++ fs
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

-- | For each statement of the block, the rare argument registers written
-- (somewhere on the way there since the last call) and not read since.
leftForCall :: RegModel -> [TBlock] -> TBlock -> [[String]]
leftForCall rm bs
  | null rare = \b -> [ [] | _ <- bStmts b ]
  | otherwise = \b -> [ filter (`S.member` k) rare | k <- scanl after (M.findWithDefault S.empty (bStart b) ins) (bStmts b) ]
  where
    rare = [ r | r <- rmRareArgs rm, not (rmFloatReg rm r) ]
    ins = settle (M.fromList [ (bStart b, S.empty) | b <- bs ])
    settle m = if m' == m then m else settle m'
      where m' = M.unionWith S.union m $ M.fromListWith S.union
                   [ (t, foldl after (M.findWithDefault S.empty (bStart b) m) (bStmts b)) | b <- bs, t <- succsOf (bTerm b) ]
    after k s = case s of
      Set r _ -> S.union (S.fromList [ x | x <- rare, regName r `elem` rmOverlaps rm x ]) (unread s k)
      Call {} -> S.empty
      _       -> unread s k
    unread s = case s of
      Set f _ | rmVirtual rm (regName f) -> id
      -- (a copy of all of it keeps it for later: it is still what was set
      -- for the call, as a 64-bit argument's low half in P)
      Set _ (RegE r) | regName r `elem` rare -> id
      _ -> S.filter (\x -> not (any ((`elem` rmOverlaps rm x) . someName) (stmtReads s)))

-- | The block's statements, each with the float argument registers set when
-- it is reached: what a call there may pass. Of a register with a narrow
-- and a wide name (x86: a single or a double in xmm0), the one it was last
-- written by. The wide one if that is not known: it has all the bits.
floatsSet :: RegModel -> [TBlock] -> TBlock -> [([String], Stmt)]
floatsSet rm bs
  | null rows = \b -> [ ([], s) | s <- bStmts b ]
  | otherwise = \b -> walk (M.findWithDefault M.empty (bStart b) ins) (bStmts b)
  where
    rows = filter (all (all (rmFloatReg rm))) (rmArgOrder rm)
    ins = settle (M.fromList [ (bStart b, M.empty) | b <- bs ])
    settle m = if m' == m then m else settle m'
      where m' = M.unionWith (M.unionWith (||)) m $ M.fromListWith (M.unionWith (||))
                   [ (t, foldl after (M.findWithDefault M.empty (bStart b) m) (bStmts b)) | b <- bs, t <- succsOf (bTerm b) ]
    walk _ [] = []
    walk k (s : ss) = (concatMap (passed k) rows, s) : walk (after k s) ss
    -- the registers of a row up to the last one set
    passed k row = case [ i | (i, ns) <- zip [0 :: Int ..] row, any (`M.member` k) (map lowest ns) ] of
      [] -> []
      is -> [ if M.findWithDefault True (lowest n) k then n else last ns | ns@(n : _) <- take (maximum is + 1) row ]
    -- by its lowest part: whether the register was written whole
    after :: M.Map String Bool -> Stmt -> M.Map String Bool
    after k s = case s of
      Set r e -> M.insert (lowest (regName r)) (not (null (rmSplit rm (regName r))) && wide k e) k
      Call _ c _ _ -> foldr (M.delete . lowest) k (callClobbers rm c)
      _ -> k
    wide :: M.Map String Bool -> Expr w -> Bool
    wide k e = case e of
      RegE r -> M.findWithDefault True (lowest (regName r)) k
      _ -> True
    lowest r = case rmSplit rm r of { p : _ -> lowest p; [] -> r }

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
  , lcUnit    :: Int                         -- ^ bits per address unit
  }

-- | Live registers at the end of each block's statements.
liveness :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveness cfg bs = go (M.fromList [ (bStart b, S.empty) | b <- bs ]) M.empty (S.fromList (map bStart bs))
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    before = predMap bs
    -- What is live at each block's end and at its start, and the blocks to
    -- look at (again): those before one whose start has changed. The last
    -- one first, as most of what comes after a block is behind it.
    go ends starts todo = case S.maxView todo of
      Nothing -> ends
      Just (a, rest) | Just b <- M.lookup a byA ->
        let end   = outOf starts b
            start = snd (backBlock cfg end (bStmts b))
            known = M.lookup a starts
        in if known /= Nothing && M.lookup a ends == Just end then go ends starts rest
           else go (M.insert a end ends) (M.insert a start starts)
                   (if known == Just start then rest else S.union rest (S.fromList (M.findWithDefault [] a before)))
                     | otherwise -> go ends starts rest
    outOf starts b = expandLive (lcRm cfg) $ case bTerm b of
      TTRet rs -> lcAtRet cfg rs
      TTEnd    -> lcAll cfg
      t        -> S.unions (S.fromList (termRegs t) : [ if M.member s byA then M.findWithDefault S.empty s starts else lcAll cfg | s <- succsOf t ])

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
        | not (any (`S.member` live) (rmOverlaps rm (regName r))) && not (ioRead rm (lcUnit cfg) (Lo.exact e))
          && not (rmIO rm (regName r)) -> (acc, live)
        | Just ss <- usedParts r e live -> foldr step (acc, live) ss
        | otherwise -> (s : acc, S.union (reads [SomeExpr e]) (killAll live [regName r]))
      -- Every call's results are the registers read after it that it may
      -- write ('lcResults'), whatever its convention: a register a call
      -- writes and the code then reads is assigned by the call in the C.
      Call t c args was ->
        let res = [ Res r r | SomeReg r <- lcResults cfg (SomeExpr t) live ]
                  -- (and on the stack, of the variables they are given to)
                  ++ [ r | r@(Res m v) <- was, M.notMember (regName m) (rmRegs rm), any (`S.member` live) (rmOverlaps rm (regName v)) ]
            -- a helper with its own convention (C28x FFC) may read any
            -- machine register (its reads are not known until its return
            -- is) and need not change any: what is live after it is live
            -- before it
            -- (a result may have a variable of its own already)
            after = live S.\\ S.fromList (map (someName . resVar) was)
            liveBefore = case c of
              Own _ -> S.union after (expandLive rm (lcAll cfg))
              Std _ ->
                  S.unions [ killAll after (callClobbers rm c)
                           , reads (SomeExpr t : [ SomeExpr e | Arg _ e <- args ])
                           , expandLive rm (lcCallRd cfg (SomeExpr t)) ]
        in (Call t c args res : acc, liveBefore)
      -- an unlifted instruction reads what its plugin says; it may write
      -- anything, so it kills nothing
      Todo _ (ReadsRegs rs) -> (s : acc, S.union live (expandLive rm (S.fromList (map someName rs))))
      Todo _ ReadsAny       -> (s : acc, S.union live (expandLive rm (lcAll cfg)))
      _      -> (s : acc, S.union live (expandLive rm (S.fromList (stmtNames s))))

    -- Of a register copied whole (or changed bit by bit) of which only some
    -- parts are needed, those are copied: a float in a register twice its
    -- size stays a float (x86 MOVAPS). Each part depends on the same part
    -- of what it is made of, so they can be written one after the other.
    usedParts :: Reg w -> Expr w -> S.Set String -> Maybe [Stmt]
    usedParts r e live
      | null needed || length needed == length ps || not (bitwise e) = Nothing
      | otherwise = Just [ Set p (simplifyT (withKnown (regW p) (partOf (regW p) o e))) | (o, SomeReg p) <- needed ]
      where ps = partsAt r
            needed = [ q | q@(_, p) <- ps, someName p `S.member` live ]
    -- the parts that make up a register, each from its lowest bit
    partsAt :: Reg w -> [(Int, SomeReg)]
    partsAt r = zip (scanl (+) 0 (map someBits ps)) ps
      where ps = [ p | n <- rmSplit rm (regName r), Just p <- [M.lookup n (rmRegs rm)] ]
    bitwise :: Expr w -> Bool
    bitwise e = case e of
      RegE _ -> True
      Const _ -> True
      Bin op a b -> op `elem` [And, Or, Xor] && bitwise a && bitwise b
      Un Inv a -> bitwise a
      _ -> False
    partOf :: KnownW v => SW v -> Int -> Expr w -> Expr v
    partOf w o e = case e of
      Const k -> cnst (k `div` 2 ^ o)
      Bin op a b -> Bin op (partOf w o a) (partOf w o b)
      Un op a -> Un op (partOf w o a)
      RegE r | Just (SomeReg p) <- lookup o (partsAt r), Just Refl <- testEquality (regW p) w -> RegE p
      _ -> resize w (if o == 0 then e else Shift Shr e (cnst (toInteger o) :: Expr 'W8))

-- | A register that is exactly a pair of halves is live as its halves, so
-- writing both halves kills it (C28x: MOV AL; MOV AH; then reading ACC).
expandLive :: RegModel -> S.Set String -> S.Set String
expandLive rm live = foldl whole live [ r | (r, _) <- viewRows (rmViews rm) ]
  where whole l r = case rmSplit rm r of
          hs@(_ : _) | r `S.member` l -> S.union (S.delete r l) (expandLive rm (S.fromList hs))
          _ -> l

-- | Each call, with the registers live right after it.
liveAfterCalls :: LiveCfg -> [TBlock] -> [(Stmt, S.Set String)]
liveAfterCalls cfg bs =
  [ (s, snd (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) rest))
  | b <- bs, (s@Call{}, rest) <- zip (bStmts b) (drop 1 (tails (bStmts b))) ]
  where lv = liveness cfg bs

-- | Live registers on entry to each block.
liveIns :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveIns cfg bs = M.fromList [ (bStart b, snd (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) (bStmts b))) | b <- bs ]
  where lv = liveness cfg bs

-- | Fold a temporary into its only use: @r = e; ...; x = f(r)@ becomes
-- @x = f(e)@ when r is read exactly once and is dead afterwards. This is
-- what turns @r0 = RCC->CR; r0 = r0 | 1; RCC->CR = r0@ into
-- @RCC->CR = RCC->CR | 1@. It never changes the order of memory accesses:
-- when e reads memory, only register-only statements may lie between the
-- definition and the use, and the use must still read in that order
-- ('inOrder'); nothing in between may write r or anything e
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
          sub = (if hasMem e then firstRead e else id) . simplifyT . substReg r e
      in if not okBetween then Nothing else case after of
           (u : rest2)
             | once u, deadAfter out rn u rest2 t, let u' = mapStmtExprs sub u, inOrder rm e (apart u') ->
                 Just (between ++ [u'] ++ rest2, t)
             | otherwise -> Nothing
           [] | termUses rn t == 1, not (any (`elem` ov rn) (S.toList out)), let t' = mapTTerm sub t, inOrder rm e [ [x] | x <- ttermExprs t' ] ->
                 Just (between, t')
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

    -- the expressions of a statement, which C evaluates in any order
    apart s = [ [x] | x <- stmtExprs s ]

-- | An address @sp0 + k@ (at any width: a 16-bit stack pointer is widened
-- to form a 32-bit address) as k.
slotOff :: Expr w -> Maybe Integer
slotOff e = case e of
  RegE r | regName r == "sp0" -> Just 0
  Bin Add a k@(Const v) -> (+ signedAt k v) <$> slotOff a
  Bin Sub a k@(Const v) -> subtract (signedAt k v) <$> slotOff a
  ZExt a -> slotOff a
  _ -> Nothing

-- | Put the operand that has the reads of @e@ first, where the order of the
-- operands makes no difference to the value.
firstRead :: Expr v -> Expr w -> Expr w
firstRead e = mapExpr (\x -> case x of
  Bin op a b | op `elem` [Add, And, Mul, Or, Xor], hasMem a, not (has a), has b -> Bin op b a
  _ -> x)
  where
    has :: Expr u -> Bool
    has x = or [ eqE a b | SomeExpr (MemE a) <- subExprs e, SomeExpr (MemE b) <- subExprs x ]

-- | Does a statement, given as the expressions C evaluates in any order,
-- read memory in the order the machine does, when the reads of @e@ come
-- before all its others? C orders only what depends on another read (the
-- pointer before what it points to). What compilers do is go from left to
-- right through one expression, which is relied on for two variables, or
-- no two of them could be in one; not for a device, where a read does
-- something, nor for one location read twice, where the second read is there
-- because something else may have written it. (Slots of the function's own
-- frame can be read in any order.) And does it always read them: what
-- follows @&&@, or is one side of @?:@, is not always evaluated.
inOrder :: RegModel -> Expr w -> [[SomeExpr]] -> Bool
inOrder rm e groups
  | null first = True
  | not (all (\a -> any (eq a) always) first) = False
  | null others = True
  | otherwise = length [ () | g <- groups, not (null (concatMap reads' g)) ] == 1
                && take (length first) found `same` first
                && not (any device (first ++ others))
                && and [ not (SomeExpr a `eq` SomeExpr b) | SomeExpr a <- first, SomeExpr b <- others ]
  where
    first  = reads' (SomeExpr e)
    found  = concatMap (concatMap reads') groups
    others = [ x | x <- drop (length first) found, not (dependent x) ]
    dependent (SomeExpr x) = any (\f -> any (eq f) (concatMap inner (subExprs x))) first
    inner (SomeExpr x) = case x of { MemE a -> [SomeExpr a]; _ -> [] }
    same as bs = length as == length bs && and (zipWith eq as bs)
    eq (SomeExpr a) (SomeExpr b) = eqE a b
    -- the addresses read, in order of evaluation
    reads' :: SomeExpr -> [SomeExpr]
    reads' (SomeExpr x) = case x of
      Sel c a b | Just rs <- oneRead a b -> reads' (SomeExpr c) ++ rs
      MemE a | isNothing (slotOff a) -> reads' (SomeExpr a) ++ [SomeExpr a]
      _ -> concatMap reads' (children x)
    -- (a value widened with or without its sign, as a mode says, is read once)
    oneRead :: Expr v -> Expr v -> Maybe [SomeExpr]
    oneRead a b = case (reads' (SomeExpr a), reads' (SomeExpr b)) of
      (rs, rs') | rs `same` rs' -> Just rs
      _ -> Nothing
    always = concatMap (concatMap surely) groups
    surely (SomeExpr x) = case x of
      Logic _ a _ -> surely (SomeExpr a)
      Sel c a b   -> surely (SomeExpr c) ++ if isJust (oneRead a b) then surely (SomeExpr a) else []
      MemE a      -> SomeExpr a : surely (SomeExpr a)
      _           -> concatMap surely (children x)
    device (SomeExpr a) = case a of { Const v -> atDevice rm v; _ -> False }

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
      | t2 == t1  = Just (TTIf (logicE LOr c1 c2) t1 n2)
      | n2 == t1  = Just (TTIf (logicE LAnd (notE c1) c2) t2 n2)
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
-- Reachability
-- ---------------------------------------------------------------------------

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
