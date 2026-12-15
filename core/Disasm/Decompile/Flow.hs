-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Dataflow passes of the decompiler, all CPU-agnostic (CPU facts come
-- from the 'RegModel'):
--
--  * 'annotateCalls': attach argument registers to each call.
--  * 'framePass': stack pointer as entry-sp + constant; hide register
--    save/restore pairs; stack slots become local variables.
--  * 'modeDataflow' / 'propagateAll': copy/constant propagation.
--  * 'liveness' / 'dse': global liveness and dead-store elimination.
--  * 'foldConds': merge chains of conditional branches into && / ||.
module Disasm.Decompile.Flow
  ( Env
  , annotateCalls
  , Frame(..)
  , framePass
  , modeDataflow
  , propagateAll
  , LiveCfg(..)
  , liveness
  , liveIn
  , dse
  , foldTemps
  , foldConds
  , boundSwitches
  , pruneUnreachable
  , termRegs
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Numeric (showHex)

import Disasm.Decompile.CFG
import Disasm.Decompile.Expr
import Disasm.IR

type Env = M.Map String Expr

-- ---------------------------------------------------------------------------
-- Call arguments
-- ---------------------------------------------------------------------------

-- | Attach arguments to every call: a direct call to a function whose
-- parameters are known gets exactly those registers; any other call (an
-- indirect one, or to code whose parameters are unknown) may read every
-- argument register, so it gets all of them: a value passed through
-- unchanged from the caller's own parameters is an argument too.
annotateCalls :: RegModel -> (Word64 -> Maybe [String]) -> Block -> Block
annotateCalls rm params b = b { bStmts = map ann (bStmts b) }
  where
    ann s = case s of
      Call t ks _ res ->
        let rs = case t of
              Const g | Just ps <- params (fromInteger g) -> ps
              _ -> rmArgRegs rm
        in Call t ks [ (r, RegE r) | r <- rs ] res
      _ -> s

-- ---------------------------------------------------------------------------
-- Stack frame
-- ---------------------------------------------------------------------------

data Frame = Frame
  { frBlocks :: [Block]
  , frSaved  :: [String]          -- ^ registers whose save/restore was hidden
  , frLocals :: M.Map String Int  -- ^ stack slots turned into variables, size in bits
  , frSlots  :: M.Map String Integer  -- ^ their offsets from the entry stack pointer
  , frNote   :: Maybe String      -- ^ why the frame was not (fully) analysed
  }

-- | Express the stack pointer as @sp0 + k@ (sp0 = its value on entry) at
-- every point, then:
--
--  * drop the stack-pointer adjustments (they only allocate the frame);
--  * hide a register's save in the entry block and its restores right
--    before returning, when the slot is used for nothing else;
--  * when the frame's address never escapes (no pointer to a slot is
--    computed), turn each stack slot accessed with one size at one offset
--    into a variable @local_N@. Calls are treated as reading them all, as
--    outgoing stack arguments live there.
--
-- If the stack pointer is ever set to something that is not a constant
-- offset, or two paths disagree, the function is left as it was.
--
-- @calleeSlots@ gives, for a call target, the offsets (from the callee's
-- own entry stack pointer) of the stack arguments it reads; the caller's
-- slots there become explicit arguments of the call.
framePass :: RegModel -> Int -> (Expr -> [Integer]) -> Word64 -> [Block] -> Frame
framePass rm unitBits calleeSlots entry bs0 = case rmSP rm of
  Nothing -> Frame bs0 [] M.empty M.empty Nothing
  Just sp -> let bs = framePointer rm sp entry bs0 in
    case spOffsets bs sp of
      Left why  -> Frame bs [] M.empty M.empty (Just why)
      Right offs -> finish (map (rewriteSP sp offs) bs)
  where
    sp0 = RegE "sp0"
    at k = simplifyE (Bin Add sp0 (Const k))

    spOffsets bs sp = go (M.singleton entry 0) [entry]
      where
        byA = M.fromList [ (bStart b, b) | b <- bs ]
        go m [] = Right m
        go m (a : w) = case M.lookup a byA of
          Nothing -> go m w
          Just b  -> case walk (m M.! a) (bStmts b) of
            Nothing -> Left "stack pointer not a constant offset"
            Just o  -> push m w o (succsOf (bTerm b))
        push m w _ [] = go m w
        push m w o (s : ss) = case M.lookup s m of
          Nothing -> push (M.insert s o m) (w ++ [s]) o ss
          Just o' | o' == o   -> push m w o ss
                  | otherwise -> Left "stack depth differs between paths"
        walk o [] = Just o
        walk o (Set r e : rest) | r == sp = spVal o e >>= \o' -> walk o' rest
        walk o (_ : rest) = walk o rest
        spVal o e = slotOff (simplifyE (subst (M.singleton sp (at o)) e))

    rewriteSP sp offs b = case M.lookup (bStart b) offs of
      Nothing -> b
      Just o0 ->
        let go o [] = ([], o)
            go o (s : rest) =
              let s'  = mapStmtExprs (subst (M.singleton sp (at o))) s
                  -- remember the stack depth at each call (for stack arguments)
                  s'' = case s' of
                    Call t ks args res -> Call t ks (args ++ [("@sp", Const o)]) res
                    _ -> s'
              in case s of
                   Set r e | r == sp ->
                     let o' = fromMaybe o (slotOff (simplifyE (subst (M.singleton sp (at o)) e)))
                     in go o' rest
                   _ -> let (more, o') = go o rest in (s'' : more, o')
            (ss, oEnd) = go o0 (bStmts b)
            env = M.singleton sp (at oEnd)
            t' = case bTerm b of
                   TIf c x y    -> TIf (subst env c) x y
                   TSwitch e ts -> TSwitch (subst env e) ts
                   t            -> t
        in b { bStmts = ss, bTerm = t' }

    finish bs1 =
      let accesses = concat [ accs (bStart b) i s | b <- bs1, (i, s) <- zip [0 :: Int ..] (bStmts b) ]
          escaped  = any escapes (concatMap bStmts bs1) || any (termEscapes . bTerm) bs1
          span' (c, n) = (c, c + toInteger (max 1 (n `div` unitBits)))
          overlap x y = let (a1, b1) = span' x; (a2, b2) = span' y in a1 < b2 && a2 < b1
          slots    = nub [ (c, n) | (c, n, _) <- accesses ]
          clashes x = any (\y -> y /= x && overlap x y) slots
          entryB   = M.lookup entry (M.fromList [ (bStart b, b) | b <- bs1 ])
          saves    = case entryB of
            Nothing -> []
            Just b  -> [ (c, n, x, i) | (i, Store a n (RegE x)) <- zip [0 :: Int ..] (bStmts b)
                                      , Just c <- [slotOff a]
                                      , not (x `elem` writtenBefore i (bStmts b))
                                      , x `notElem` rmCallerSave rm || Just x == rmLinkReg rm
                                      , Just x /= rmSP rm, not (rmVirtual rm x) ]
          retBlock a = case M.lookup a (M.fromList [ (bStart b, b) | b <- bs1 ]) of
            Just b | TRet _ <- bTerm b -> Just b
            _ -> Nothing
          isRestore x (blk, i, Load (Just y)) =
            y == x && isJust (retBlock blk)
            && maybe False (\b -> not (any (elem x . stmtReads) (drop (i + 1) (bStmts b)))
                                  && not (x `elem` termRegs (bTerm b))) (retBlock blk)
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
          bits r    = M.findWithDefault (rmRegBits rm r) r localBits
          byOff     = M.fromList [ (c, nm) | ((c, _), nm) <- M.toList locals ]
          wordBits  = if unitBits == 8 then 32 else unitBits
          stackArgs t o = [ ("stk", maybe (MemE (at k) wordBits) RegE (M.lookup k byOff))
                          | c <- calleeSlots t, let k = o + push + c ]
          -- the callee's entry sp: the call pushed its return address
          push = if rmStackDown rm then negate (rmCallPush rm) else rmCallPush rm
          rewrite s = case s of
            Call t ks args res ->
              let extra = concat [ stackArgs t k | ("@sp", Const k) <- args ]
              in [mapStmtExprs toLocal (Call t ks ([ a | a@(r, _) <- args, r /= "@sp" ] ++ extra) res)]
            Store a n (RegE x) | Just c <- slotOff a, (c, n, x) `elem` hidden -> []
            Set x (MemE a n)   | Just c <- slotOff a, (c, n, x) `elem` hidden -> []
            Store a n e | Just c <- slotOff a, Just nm <- M.lookup (c, n) locals ->
              [Set nm (fit bits n (toLocal e))]
            _ -> [mapStmtExprs toLocal s]
          toLocal = mapExpr (\e -> case e of
            MemE a n | Just c <- slotOff a, Just nm <- M.lookup (c, n) locals -> RegE nm
            _ -> e)
          bs2 = [ b { bStmts = concatMap rewrite (bStmts b)
                    , bTerm  = mapTerm toLocal (bTerm b) } | b <- bs1 ]
      in Frame bs2 (nub [ x | (_, _, x) <- hidden ]) localBits
               (M.fromList [ (nm, c) | ((c, _), nm) <- M.toList locals ])
               (if escaped then Just "frame address escapes: stack slots kept as memory" else Nothing)

    localName c
      | rmStackDown rm = if c < 0 then "local_" ++ hx (negate c) else "stk_" ++ hx c
      | otherwise      = if c >= 0 then "local_" ++ hx c else "stk_m" ++ hx (negate c)
    hx k = showHex k ""

    writtenBefore i ss = [ r | Set r _ <- take i ss ]

    accs blk i s = case s of
      Store a n e -> [ (c, n, (blk, i, Stored i)) | Just c <- [slotOff a] ] ++ loads e
      Set y (MemE a n) | Just c <- slotOff a -> [(c, n, (blk, i, Load (Just y)))]
      _ -> concatMap loads (stmtExprs s)
      where loads e = [ (c, n, (blk, i, Load Nothing)) | MemE a n <- subExprs e, Just c <- [slotOff a] ]

    escapes s = case s of
      -- flags (sub sp, #n sets them) only feed conditions
      Set r _ | rmVirtual rm r -> False
      Store a _ e | isJust (slotOff a) -> exprEscapes e
      _ -> any exprEscapes (stmtExprs s)
    termEscapes t = any exprEscapes (termExprs t)
    exprEscapes e = case e of
      MemE a _ | isJust (slotOff a) -> False
      RegE "sp0"  -> True
      MemE a _    -> exprEscapes a
      Bin _ a b   -> exprEscapes a || exprEscapes b
      Un _ a      -> exprEscapes a
      Sel c a b   -> exprEscapes c || exprEscapes a || exprEscapes b
      _           -> False

-- | Contains an unknown value (an honest hole): never copied around.
hasUnk :: Expr -> Bool
hasUnk e = case e of
  Unk _     -> True
  MemE a _  -> hasUnk a
  Bin _ a b -> hasUnk a || hasUnk b
  Un _ a    -> hasUnk a
  Sel c a b -> hasUnk c || hasUnk a || hasUnk b
  _         -> False

data Access = Stored Int | Load (Maybe String)
  deriving (Eq)

-- | @sp0 + k@ as k.
slotOff :: Expr -> Maybe Integer
slotOff (RegE "sp0")                   = Just 0
slotOff (Bin Add (RegE "sp0") (Const k)) = Just k
slotOff (Bin Sub (RegE "sp0") (Const k)) = Just (negate k)
slotOff _                              = Nothing

-- | A frame pointer: a register set once in the entry block to the stack
-- pointer plus a constant (@mov rbp, rsp@ after @push rbp@; @add r7, sp,
-- #0@) and otherwise only restored on the way out. Its reads are replaced
-- by the stack pointer expression it holds, so the frame pass sees its
-- slots as stack slots. Exact: the register holds that value at every
-- such read (the entry block runs first and nothing else writes it; calls
-- preserve it, being callee-saved).
framePointer :: RegModel -> String -> Word64 -> [Block] -> [Block]
framePointer rm sp entry bs = case M.lookup entry byA of
  Just eb | entry `notElem` concatMap (succsOf . bTerm) bs
          , Just (i, f, v) <- defn (bStmts eb)
          , f `notElem` (sp : rmCallerSave rm), not (rmVirtual rm f)
          , okBlock f eb { bStmts = drop (i + 1) (bStmts eb) }
          , all (okBlock f) [ b | b <- bs, bStart b /= entry ] ->
      [ if bStart b == entry then rewriteEntry i f v b else rewriteOther f v b | b <- bs ]
  _ -> bs
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    -- first write of some register with sp + k, tracking sp through the block
    defn ss = go (0 :: Integer) (zip [0 ..] ss)
      where
        go _ [] = Nothing
        go o ((i, Set r e) : rest)
          | r == sp = case slotOff (spAt o e) of
              Just o' -> go o' rest
              Nothing -> Nothing
          | Just _ <- slotOff (spAt o e), sp `elem` regsOf e = Just (i, r, spAt o e)
        go o (_ : rest) = go o rest
    spAt o e = simplifyE (subst (M.singleton sp (simplifyE (Bin Add (RegE "sp0") (Const o)))) e)
    -- in other blocks f is only restored, at the end of a returning block
    okBlock f b = case [ j | (j, Set g _) <- zip [0 :: Int ..] (bStmts b), g == f ] of
      [] -> True
      [j] | TRet _ <- bTerm b ->
              not (any (elem f . stmtReads) (drop (j + 1) (bStmts b))) && f `notElem` termRegs (bTerm b)
      _ -> False
    sub f v = subst (M.singleton f v)
    -- sp0 is not a real register: the value is expressed through sp again
    -- (sp0 + k = sp + (k - o) at each point) by the normal pass, which runs
    -- next; here f is replaced by sp0 + k directly, which that pass keeps.
    rewriteEntry i f v b =
      let (pre, rest) = splitAt i (bStmts b)
          b' = rewriteOther f v b { bStmts = drop 1 rest }
      in b' { bStmts = pre ++ bStmts b' }
    rewriteOther f v b =
      let (pre, post) = break isDef (bStmts b)
          isDef s = case s of { Set g _ -> g == f; _ -> False }
      in b { bStmts = map (mapStmtExprs (sub f v)) pre ++ post
           , bTerm = if null post then mapTerm (sub f v) (bTerm b) else bTerm b }

-- | Truncate a value stored to an n-bit slot, unless it already fits.
fit :: (String -> Int) -> Int -> Expr -> Expr
fit bits n e
  | fits e    = e
  | otherwise = Bin And e (Const (2 ^ n - 1))
  where
    fits (Const k)            = k >= 0 && k < 2 ^ n
    fits (RegE r)             = bits r <= n
    fits (MemE _ m)           = m <= n
    fits (Bin And _ (Const k)) = k >= 0 && k < 2 ^ n
    fits _                    = n >= 32

stmtExprs :: Stmt -> [Expr]
stmtExprs s = case s of
  Set _ e         -> [e]
  Store a _ e     -> [a, e]
  Call t _ args _ -> t : map snd args
  IfGoto c _      -> [c]
  Switch e _      -> [e]
  _               -> []

termExprs :: Term -> [Expr]
termExprs t = case t of
  TIf c _ _    -> [c]
  TSwitch e _  -> [e]
  TRet rs      -> map snd rs
  _            -> []

termRegs :: Term -> [String]
termRegs = concatMap regsOf . termExprs

mapTerm :: (Expr -> Expr) -> Term -> Term
mapTerm f t = case t of
  TIf c x y    -> TIf (f c) x y
  TSwitch e ts -> TSwitch (f e) ts
  TRet rs      -> TRet [ (r, f e) | (r, e) <- rs ]
  _            -> t

subExprs :: Expr -> [Expr]
subExprs e = e : case e of
  MemE a _  -> subExprs a
  Bin _ a b -> subExprs a ++ subExprs b
  Un _ a    -> subExprs a
  Sel c a b -> subExprs c ++ subExprs a ++ subExprs b
  _         -> []

-- ---------------------------------------------------------------------------
-- Propagation
--
-- Sound by construction: a binding is only kept while every register it
-- mentions is unchanged, memory reads are never duplicated or moved (a
-- real register loaded from memory stays a named register), and a call
-- keeps only what the calling convention says it preserves.
-- ---------------------------------------------------------------------------

propagateBlock :: RegModel -> Env -> Block -> (Block, Env)
propagateBlock rm seed0 (Block a ss t) =
  let (out, env) = foldl step ([], seed) ss
      (outEnd, env') = keepAll out env
      -- the flag copies written at the end reassign their variables: a
      -- binding that reads one is stale for the branch and the blocks that
      -- follow, which get its value after the copies instead. The others
      -- (the flags' own expressions) stay, so a branch tests the compare
      -- itself and the copy is dead unless a later block reads it.
      copied = [ v | Set v _ <- take (length outEnd - length out) outEnd ]
      envOut = M.union (M.filter (\v -> not (any (`mentions` v) copied)) env) env'
  in (Block a (reverse outEnd) (mapTerm (subst (withSplits rm envOut)) t), envOut)
  where
    -- flags read here before being set come from the previous block's copy
    seed = M.union seed0 (M.fromList [ (k, RegE (flagVar k)) | k <- blockFlags ])
    blockFlags = nub [ r | r <- concatMap stmtReads ss ++ termRegs t ++ [ r' | Set r' _ <- ss ], keptFlag rm r ]
    -- Each statement is substituted with the environment left after the
    -- flag copies emitted in front of it: a copy may reassign a variable
    -- that the older bindings read.
    step (out, env0) s = case s of
      Set r e ->
        let (out0, envK) = keep out env0 (invalidate rm r env0)
            e'   = subst (withSplits rm envK) e
            env1 = invalidate rm r envK
            ok   = not (any (`mentions` e') (rmOverlaps rm r))
                   && (rmVirtual rm r || (not (hasMem e') && not (hasUnk e') && small e'))
            -- a value read twice per step (an unrolled CRC: crc << 1 ^
            -- (crc & 0x80 ? k : 0)) doubles at each substitution: past a
            -- size the register stays a variable (it is assigned anyway)
            small x = exprSize maxInline x <= maxInline
            env2 = if ok then M.insert r e' env1 else env1
            out' = if rmVirtual rm r then out0 else Set r e' : out0
        in (out', env2)
      Store ad n e ->
        let (out0, env1) = keep out env0 (M.filter (not . hasMem) env0)
            env = withSplits rm env1
        in (Store (subst env ad) n (subst env e) : out0, M.filter (not . hasMem) env1)
      Call tgt keeps args res ->
        let callerSave = S.fromList (callClobbers rm tgt)
            survive k v
              | not (null keeps) =
                  -- a helper with its own convention: only what it keeps
                  k `elem` keeps && null (regsOf v) && not (hasMem v)
              | otherwise =
                  -- the callee preserves every register it does not clobber
                  not (k `S.member` callerSave) && not (hasMem v)
                  && not (any (`S.member` callerSave) (regsOf v))
            (out0, env1) = keep out env0 (M.filterWithKey survive env0)
            env = withSplits rm env1
            -- flag copies are ordinary variables: they survive the call
            env' = M.filterWithKey (\k v -> survive k v || (keptFlag rm k && v == RegE (flagVar k))) env1
        in (Call (subst env tgt) keeps [ (r, subst env e) | (r, e) <- args ] res : out0, env')
      -- unknown effects: forget everything but the mode registers (Sem
      -- emits explicit clobbers when an instruction could change those)
      Todo _ _ -> let (out0, _) = keepAll out env0
                in (s : out0, M.filterWithKey (\k _ -> k `elem` rmModes rm) env0)
      _      -> (s : out, env0)

    -- A flag binding about to be dropped (a register it reads changes) is
    -- first copied into a real variable, which the flag then names: the
    -- flag keeps its value, exactly. @after@ is the environment the
    -- statement would leave.
    keep out env0 after =
      let lost = [ k | (k, v) <- M.toList env0, keptFlag rm k, v /= RegE (flagVar k)
                     , M.lookup k after /= Just v ]
      in foldl copyFlag (out, env0) lost
    keepAll out env0 =
      foldl copyFlag (out, env0) [ k | (k, v) <- M.toList env0, keptFlag rm k, v /= RegE (flagVar k) ]
    copyFlag (out, env) k = case M.lookup k env of
      Just v | v /= RegE (flagVar k), not (hasUnk v) ->
        let var = flagVar k
            -- other flags still reading the old copy go first
            deps = [ j | (j, w) <- M.toList env, j /= k, var `mentions` w ]
            (out1, env1) = foldl copyFlag (out, env) deps
            env2 = M.filter (not . mentions var) env1
        in (Set var v : out1, M.insert k (RegE var) env2)
      _ -> (out, env)

-- | Flag plumbing that is kept in a variable when it outlives the
-- registers it was computed from: virtual registers with a dotted name
-- (cc.b, cmp.lhs, sw.idx). Mode registers (DP, SXM) have their own
-- dataflow.
keptFlag :: RegModel -> String -> Bool
keptFlag rm r = rmVirtual rm r && '.' `elem` r

-- | The C variable holding a flag: cc.b -> cc_b.
flagVar :: String -> String
flagVar = map (\c -> if c == '.' then '_' else c)

-- | Constant halves make a constant whole and vice versa (C28x: AL = 8 and
-- AH = 1 give ACC = 0x10008; ACC = 0x10008 gives AL = 8). Only constants:
-- splitting a general expression would print worse than the register.
withSplits :: RegModel -> Env -> Env
withSplits rm env = M.union env (M.fromList (wholes ++ halves ++ lows))
  where
    -- a part that is not one of a split pair is the low bits (C28x ARn of XARn)
    lows   = [ (p, Const (v `mod` (2 ^ rmRegBits rm p)))
             | (w, Const v) <- M.toList env, null (rmSplit rm w)
             , p <- rmParts rm w, p /= w, not (M.member p env) ]
    wholes = [ (w, Const (combine (zip hs vs)))
             | (h, _) <- M.toList env, w <- rmOverlaps rm h, w /= h
             , let hs = rmSplit rm w, not (null hs), not (M.member w env)
             , Just vs <- [mapM constOf hs] ]
    halves = [ (h, Const ((v `div` (2 ^ sh)) `mod` (2 ^ rmRegBits rm h)))
             | (w, Const v) <- M.toList env, let hs = rmSplit rm w, not (null hs)
             , (h, sh) <- zip hs (scanl (+) 0 (map (rmRegBits rm) hs)), not (M.member h env) ]
    constOf h = case M.lookup h env of { Just (Const v) -> Just v; _ -> Nothing }
    combine parts = sum [ (v `mod` (2 ^ rmRegBits rm h)) * 2 ^ sh
                        | ((h, v), sh) <- zip parts (scanl (+) 0 [ rmRegBits rm h | (h, _) <- parts ]) ]

-- | Propagate every block, in address order. A block whose predecessors
-- all lie earlier starts from the bindings their final environments agree
-- on: the state on entry is the state at the end of whichever predecessor
-- ran, so a fact true at the end of all of them holds (this is what lets
-- a compare feed a chain of conditional branches, including a shared
-- one). Other blocks (loop heads, the entry) start from the mode-register
-- dataflow only.
propagateAll :: RegModel -> Word64 -> M.Map Word64 Env -> [Block] -> [Block]
propagateAll rm entry seeds bs = go M.empty bs
  where
    preds = predMap bs
    go _ [] = []
    go ends (b:rest) =
      let a     = bStart b
          modes = M.findWithDefault M.empty a seeds
          seed  = case M.findWithDefault [] a preds of
                    ps@(_ : _) | a /= entry, all (< a) ps, Just es <- mapM (`M.lookup` ends) ps ->
                      M.union modes (foldr1 agree es)
                    _ -> modes
          (b', env) = propagateBlock rm seed b
      in b' : go (M.insert a env ends) rest
    agree x y = M.mapMaybe id (M.intersectionWith (\u v -> if u == v then Just u else Nothing) x y)

predMap :: [Block] -> M.Map Word64 [Word64]
predMap bs = M.map nub (M.fromListWith (++) [ (s, [bStart b]) | b <- bs, s <- succsOf (bTerm b) ])

-- | Global forward dataflow for the mode registers (DP, SXM, ...): the
-- constant each holds on entry to every block, when all predecessors
-- agree. Unknown predecessors (the function entry) contribute nothing.
modeDataflow :: RegModel -> Word64 -> [Block] -> M.Map Word64 Env
modeDataflow rm entry bs = go (M.singleton entry M.empty) [entry]
  where
    byAddr = M.fromList [ (bStart b, b) | b <- bs ]
    go ins [] = ins
    go ins (a:work) = case M.lookup a byAddr of
      Nothing -> go ins work
      Just b  ->
        let inA  = M.findWithDefault M.empty a ins
            out  = M.filterWithKey (\k v -> k `elem` rmModes rm && isConst v)
                                   (snd (propagateBlock rm inA b))
            (ins', changed) = foldl (push out) (ins, []) (succsOf (bTerm b))
        in go ins' (work ++ changed)
    push out (ins, ch) s = case M.lookup s ins of
      Nothing -> (M.insert s out ins, s : ch)
      Just old -> let new = M.filterWithKey (\k v -> M.lookup k out == Just v) old
                  in if M.size new /= M.size old then (M.insert s new ins, s : ch) else (ins, ch)
    isConst (Const _) = True
    isConst _         = False

-- | Drop every binding for r (and overlapping regs) and every binding
-- whose value reads any of them.
invalidate :: RegModel -> String -> Env -> Env
invalidate rm r = M.filterWithKey (\k v -> k `notElem` ov && not (any (`mentions` v) ov))
  where ov = rmOverlaps rm r ++ concatMap (rmOverlaps rm) (rmParts rm r)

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
  , lcAtRet   :: [(String, Expr)] -> S.Set String   -- ^ live at a return
  , lcCallRd  :: Expr -> S.Set String        -- ^ extra regs a call to this target reads
                                             --   (stack slots holding its stack arguments)
  , lcResults :: Expr -> S.Set String -> [String]   -- ^ results of a call used afterwards
  , lcKeep    :: Expr -> Bool                -- ^ keep a dead write of this value (I/O read)
  }

-- | Live registers at the end of each block's statements.
liveness :: LiveCfg -> [Block] -> M.Map Word64 (S.Set String)
liveness cfg bs = go (M.fromList [ (bStart b, S.empty) | b <- bs ])
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
    go m = let m' = M.fromList [ (bStart b, outOf m b) | b <- bs ]
           in if m' == m then m else go m'
    outOf m b = expandLive (lcRm cfg) $ case bTerm b of
      TRet rs -> lcAtRet cfg rs
      TEnd    -> lcAll cfg
      t       -> S.unions (S.fromList (termRegs t) : [ inOf m s | s <- succsOf t ])
    inOf m a = case M.lookup a byA of
      Nothing -> lcAll cfg
      Just b  -> snd (backBlock cfg (M.findWithDefault S.empty a m) (bStmts b))

-- | Registers live on entry to the function.
liveIn :: LiveCfg -> Word64 -> [Block] -> S.Set String
liveIn cfg entry bs = case [ b | b <- bs, bStart b == entry ] of
  (b : _) -> snd (backBlock cfg (M.findWithDefault S.empty entry (liveness cfg bs)) (bStmts b))
  []      -> S.empty

-- | Drop dead register writes and record which call results are used.
dse :: LiveCfg -> [Block] -> [Block]
dse cfg bs = [ b { bStmts = fst (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) (bStmts b)) } | b <- bs ]
  where lv = liveness cfg bs

backBlock :: LiveCfg -> S.Set String -> [Stmt] -> ([Stmt], S.Set String)
backBlock cfg liveEnd ss = foldr step ([], expandLive (lcRm cfg) liveEnd) ss
  where
    rm = lcRm cfg
    killAll live rs = foldr (\r l -> foldr S.delete l (rmParts rm r)) live rs
    reads es = expandLive rm (S.fromList (concatMap regsOf es))
    step s (acc, live) = case s of
      Set r e
        | not (any (`S.member` live) (rmOverlaps rm r)) && not (lcKeep cfg e) && not (rmIO rm r) -> (acc, live)
        | otherwise -> (s : acc, S.union (reads [e]) (killAll live [r]))
      Call t ks args _
        | not (null ks) -> (s : acc, expandLive rm (lcAll cfg))
        | otherwise ->
            let res   = lcResults cfg t live
                live1 = killAll live (callClobbers rm t)
            in ( Call t ks args res : acc
               , S.unions [live1, reads (t : map snd args), expandLive rm (lcCallRd cfg t)] )
      -- an unlifted instruction reads what its plugin says; it may write
      -- anything, so it kills nothing
      Todo _ (ReadsRegs rs) -> (s : acc, S.union live (expandLive rm (S.fromList rs)))
      Todo _ ReadsAny       -> (s : acc, expandLive rm (lcAll cfg))
      _      -> (s : acc, S.union live (expandLive rm (S.fromList (stmtReads s))))

-- | A register that is exactly a pair of halves is live as its halves, so
-- writing both halves kills it (C28x: MOV AL; MOV AH; then reading ACC).
expandLive :: RegModel -> S.Set String -> S.Set String
expandLive rm = S.fromList . concatMap go . S.toList
  where go r = case rmSplit rm r of
                 [] -> [r]
                 hs -> concatMap go hs

-- | Live registers on entry to each block.
liveIns :: LiveCfg -> [Block] -> M.Map Word64 (S.Set String)
liveIns cfg bs = M.fromList [ (bStart b, snd (backBlock cfg (M.findWithDefault S.empty (bStart b) lv) (bStmts b))) | b <- bs ]
  where lv = liveness cfg bs

-- | Fold a temporary into its only use: @r = e; ...; x = f(r)@ becomes
-- @x = f(e)@ when r is read exactly once and is dead afterwards. This is
-- what turns @r0 = RCC->CR; r0 = r0 | 1; RCC->CR = r0@ into
-- @RCC->CR = RCC->CR | 1@. It never changes the order of memory accesses:
-- when e reads memory, only register-only statements may lie between the
-- definition and the use; nothing in between may write r or anything e
-- reads; the use may not read r twice (a load is never duplicated).
foldTemps :: LiveCfg -> [Block] -> [Block]
foldTemps cfg bs = [ foldBlock b | b <- bs ]
  where
    rm   = lcRm cfg
    ins  = liveIns cfg bs
    ov r = rmOverlaps rm r
    readsR r s = any (`elem` ov r) (stmtReads s)
    foldBlock b =
      let succIn = S.unions [ M.findWithDefault (lcAll cfg) x ins | x <- succsOf (bTerm b) ]
          outLive = case bTerm b of
            TRet _ -> lcAtRet cfg []
            TEnd   -> lcAll cfg
            _      -> succIn
          (ss, t) = go outLive (bStmts b) (bTerm b)
      in b { bStmts = ss, bTerm = t }
    go _ [] t = ([], t)
    go out (s@(Set r e) : rest) t
      | not (rmVirtual rm r), Just (rest', t') <- tryFold out r e rest t = go out rest' t'
      | otherwise = let (more, t') = go out rest t in (s : more, t')
    go out (s : rest) t = let (more, t') = go out rest t in (s : more, t')

    tryFold out r e rest t =
      let (between, after) = break (readsR r) rest
          okBetween = all okMid between
          okMid s = case s of
            Set w e' -> not (any (`elem` ov w) (r : regsOf e)) && not (any (`elem` ov w) (concatMap ov (regsOf e)))
                        && not (hasMem e && hasMem e')
            Store{}  -> not (hasMem e)
            Comment _ -> True
            _        -> False
          once s = length (filter (`elem` ov r) (stmtReads s)) == 1 && r `elem` stmtReads s
          sub = subst (M.singleton r e)
      in if not okBetween then Nothing else case after of
           (u : rest2)
             | once u, deadAfter out r u rest2 t ->
                 Just (between ++ [mapStmtExprs sub u] ++ rest2, t)
             | otherwise -> Nothing
           [] | termUses r t == 1, not (any (`elem` ov r) (S.toList out)) ->
                 Just (between, mapTerm sub t)
              | otherwise -> Nothing

    termUses r t = length (filter (== r) (termRegs t)) + length (filter (\x -> x /= r && x `elem` ov r) (termRegs t)) * 100
    -- r is dead after statement u (followed by rest, then the terminator)
    deadAfter out r u rest t
      | writesAll u = True
      | otherwise = walk rest
      where
        writesAll (Set w _) = r `elem` rmParts rm w
        writesAll _         = False
        walk [] = not (any (`elem` ov r) (termRegs t)) && not (any (`elem` ov r) (S.toList out))
        walk (s : more)
          | readsR r s = False
          | writesAll s = True
          | Call ct ks _ _ <- s, null ks, r `elem` callClobbers rm ct = True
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
foldConds :: Word64 -> [Block] -> [Block]
foldConds entry = go
  where
    go bs = case merge (predMap bs) bs of
      Just bs' -> go bs'
      Nothing  -> bs
    merge preds (a : b : rest)
      | TIf c1 t1 n1 <- bTerm a, n1 == bStart b, t1 /= n1
      , null (bStmts b), bStart b /= entry
      , M.lookup (bStart b) preds == Just [bStart a]
      , TIf c2 t2 n2 <- bTerm b
      , Just t' <- combine c1 t1 c2 t2 n2
      = Just (a { bTerm = t' } : rest)
      | otherwise = (a :) <$> merge preds (b : rest)
    merge _ _ = Nothing
    combine c1 t1 c2 t2 n2
      | t2 == t1  = Just (TIf (Bin LOr c1 c2) t1 n2)
      | n2 == t1  = Just (TIf (Bin LAnd (neg c1) c2) t2 n2)
      | otherwise = Nothing

-- ---------------------------------------------------------------------------
-- Jump tables and reachability
-- ---------------------------------------------------------------------------

-- | A jump table's length is not always visible next to it (the bounds
-- check can sit in another block that then jumps to the table). Every
-- path into the switch passes a guard @if (idx >= n) goto default@ on the
-- same index (through empty jump-only blocks): cases from n on are
-- unreachable and are dropped. Exact: those entries can never be taken.
boundSwitches :: [Block] -> [Block]
boundSwitches bs = map trim bs
  where
    preds = predMap bs
    byA   = M.fromList [ (bStart b, b) | b <- bs ]
    trim b = case bTerm b of
      TSwitch e ts | Just k <- bound (3 :: Int) e (bStart b), k < toInteger (length ts) ->
        b { bTerm = TSwitch e (take (fromInteger k) ts) }
      _ -> b
    bound d e s = case M.findWithDefault [] s preds of
      [] -> Nothing
      ps -> maximum <$> mapM (\p -> via d e s p) ps
    via d e s p = case M.lookup p byA of
      Nothing -> Nothing
      Just pb -> case bTerm pb of
        TIf c t n
          | n == s, t /= s -> guardOut c
          | t == s, n /= s -> guardIn c
        TGoto _ | null (bStmts pb), d > 0 -> bound (d - 1) e p
        TFall _ | null (bStmts pb), d > 0 -> bound (d - 1) e p
        _ -> Nothing
      where
        -- taken edge leaves the switch: the switch runs when c is false
        guardOut (Bin UGe x (Const k)) | x == e = Just k
        guardOut (Bin UGt x (Const k)) | x == e = Just (k + 1)
        guardOut _ = Nothing
        -- taken edge enters the switch: it runs when c is true
        guardIn (Bin ULt x (Const k)) | x == e = Just k
        guardIn (Bin ULe x (Const k)) | x == e = Just (k + 1)
        guardIn _ = Nothing

-- | Drop blocks no path from the entry reaches.
pruneUnreachable :: Word64 -> [Block] -> [Block]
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

-- | The largest value (in expression nodes) propagation substitutes into
-- later statements.
maxInline :: Int
maxInline = 60
