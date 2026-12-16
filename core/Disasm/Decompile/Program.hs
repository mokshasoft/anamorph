-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Whole-image facts the per-function decompiler needs: which addresses
-- are functions, each function's parameters, and whether its callers use
-- a return value.
--
--  * Functions: a sweep decodes at every aligned address of the image and
--    keeps direct call targets. A sweep also decodes data and, on a
--    byte-aligned CPU, instructions at misaligned offsets, so spurious
--    targets exist, and one inside a real function would turn that
--    function's own jump to it into a "tail call" (dropping code). So the
--    functions are: the roots (requested entries, code pointers), closed
--    under calls in code lifted from them by recursive descent; plus the
--    target of each swept call that is not a misaligned decode inside that
--    known code.
--  * Parameters (callee side): the argument registers live on entry,
--    where a call inside reads its callee's parameters. Iterated over the
--    call graph to a fixpoint.
--  * Return values (caller side): a return register counts when some
--    caller reads it after the call before overwriting it. A function
--    whose callers are not all known (an interrupt handler, or one whose
--    address is taken) may also return what it leaves in the first result
--    register. 'sigRets' is the one answer: the function's own C and every
--    call to it use that.
module Disasm.Decompile.Program
  ( Program(..)
  , Sig(..)
  , sigOf
  , buildProgram
  , paramsOf
  ) where

import           Data.List (nub, sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image(imgBase, imgSize)
  , Instruction(insnUnits)
  , Isa(isaAlign, isaDecode, isaUnit)
  , Semantics
  , semLift
  , semRegs
  )
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , TTerm(TTRet)
  , functionBlocks
  , liftFunction
  , linkReturns
  )
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcKeep, lcResults, lcRm)
  , annotateCalls
  , liveIn
  , stmtNames
  , termRegs
  )
import           Disasm.Decompile.Frame (Frame(frBlocks, frIncoming, frLocals, frSlots), framePass)
import           Disasm.IR
  ( RegModel(rmArgRegs, rmArgsPositional, rmCallerSave, rmCodePtr, rmModes, rmRetRegs)
  , callClobbers
  , rmOverlaps
  , rmParts
  , rmSplit
  , usualArgs
  )
import           Disasm.IR.Typed
  ( Conv(Std)
  , Expr(Const)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , SomeExpr(SomeExpr)
  , Stmt(Call, Comment, Intrinsic, Set, Store, Todo)
  , regsOf
  , someName
  )

-- | The functions of an image, each with its signature: what its callers
-- and its own text agree on (its C header, every call's arguments, keeps
-- and results).
data Program = Program
  { pFuncs :: S.Set Word64
  , pSigs  :: M.Map Word64 Sig
  }

data Sig = Sig
  { sigParams   :: [String]        -- ^ argument registers, in order
  , sigStack    :: [(Integer, Int)] -- ^ stack arguments it reads: offsets from
                                   --   its entry stack pointer, sizes in bits
  , sigRets     :: [String]        -- ^ result registers
  , sigCalled   :: Bool            -- ^ whether anything calls it directly (else the
                                   --   results are a guess)
  , sigClobbers :: [String]        -- ^ the caller-save registers a call may change
                                   --   (as 'callClobbers' gives them)
  , sigLeaves   :: [(String, Integer)] -- ^ mode registers (the data page) it always
                                   --   returns with one constant in. A compiler that
                                   --   sees both functions does not set them again
  }

-- | Which reads count when looking for parameters and results: those an
-- instruction makes, or also those that code which is not lifted, and
-- callers that are not known, might make.
data Evidence = Seen | Possible

-- | A function's signature, if it is one of the program's.
sigOf :: Program -> Word64 -> Maybe Sig
sigOf p f = M.lookup f (pSigs p)

buildProgram :: Isa -> Semantics -> Image -> [Word64] -> Program
buildProgram isa sem img extra = Program funcs sigs
  where
    sigs = M.fromList [ (f, Sig (M.findWithDefault [] f params) (M.findWithDefault [] f stackSlots)
                                (results f) (f `M.member` rets) (M.findWithDefault [] f clobbers) (leavesOf f))
                      | f <- S.toList funcs ]

    rm0   = semRegs sem
    rm    = rm0
    -- what a call may change: a direct call with the usual convention to a
    -- function of the image, its summary
    changedBy t c = case (t, c) of
      (Const g, Std _) | Just cs <- M.lookup (fromInteger g) clobbers -> cs
      _ -> callClobbers rm c

    -- the caller-save registers each function may change: those it
    -- writes, and those its direct callees may change (fixpoint). An
    -- indirect call, a helper with its own convention or an unlifted
    -- instruction may change any. Compilers use this for functions they
    -- can see (gcc's IPA-RA keeps a value in a caller-save register
    -- across a call to a function that leaves it alone).
    clobbers = fixc (0 :: Int) (M.map (const S.empty) blocksOf)
    fixc k m | k >= 32 || m' == m = M.map S.toList m'
             | otherwise          = fixc (k + 1) m'
      where m' = M.map (S.fromList . clobbersOf m) blocksOf
    allSave = rmCallerSave rm0
    clobbersOf m bs = direct ++ [ c | c <- allSave, c `notElem` direct, hs@(_ : _) <- [rmSplit rm0 c], all (`elem` direct) hs ]
      where direct = [ c | c <- allSave, or [ hit m c s | b <- bs, s <- bStmts b ] ]
    hit m c s = case s of
      Set w _ -> c `elem` rmParts rm0 (regName w)
      Call (Const g) (Std _) _ _ | Just cs <- M.lookup (fromInteger g) m -> c `S.member` cs
      Call{}  -> True
      Todo{}  -> True
      _       -> False

    -- The mode registers each function returns with a constant in, whatever
    -- path it took: forward over its blocks, the greatest solution of "every
    -- path agrees"; a call leaves what its callee does (fixpoint over the
    -- call graph, starting from nothing known).
    leavesOf f = M.toList (M.findWithDefault M.empty f leaves)
    leaves = fixl (0 :: Int) (M.map (const M.empty) blocksOf)
    fixl n m | n >= 8 || m' == m = m
             | otherwise         = fixl (n + 1) m'
      where m' = M.mapWithKey (leavesWith m) blocksOf
    leavesWith m f bs = case [ foldl (modeStep m) e (bStmts b) | b <- bs, TTRet _ <- [bTerm b], Just e <- [M.lookup (bStart b) ins] ] of
      []       -> M.empty
      e : more -> foldr agreeing e more
      where
        byS = M.fromList [ (bStart b, b) | b <- bs ]
        ins = flow (M.singleton f M.empty) [f]
        flow seen [] = seen
        flow seen (a : work) = case (M.lookup a byS, M.lookup a seen) of
          (Just b, Just e) ->
            let out = foldl (modeStep m) e (bStmts b)
                (seen', more) = foldl (reach out) (seen, []) (succsOf (bTerm b))
            in flow seen' (more ++ work)
          _ -> flow seen work
        reach out (seen, more) s = case M.lookup s seen of
          Nothing -> (M.insert s out seen, s : more)
          Just e | e' /= e   -> (M.insert s e' seen, s : more)
                 | otherwise -> (seen, more)
            where e' = agreeing out e
    agreeing a b = M.mapMaybe id (M.intersectionWith (\x y -> if x == y then Just x else Nothing) a b)
    modeStep m e s = case s of
      Set r v | regName r `elem` rmModes rm0 -> case v of
        Const k -> M.insert (regName r) k e
        _       -> M.delete (regName r) e
      Call t c _ _ -> M.union (case (t, c) of
                                 (Const g, Std _) -> M.findWithDefault M.empty (fromInteger g) m
                                 _ -> M.empty)
                              (foldr M.delete e (changedBy t c))
      Todo{} -> M.empty
      _      -> e
    lift  = semLift sem
    step  = fromIntegral (max 1 (isaAlign isa))
    end   = imgBase img + imgSize img
    sites0 = [ (a, a + fromIntegral (insnUnits insn), fromInteger t)
            | a <- [imgBase img, imgBase img + step .. end - 1]
            , Right insn <- [isaDecode isa img a]
            , Call (Const t) _ _ _ <- lift insn
            , t >= toInteger (imgBase img), t < toInteger end ]
    -- functions only reached through pointers (callbacks, Reset_Handler's
    -- targets): constants the plugin recognises as code pointers
    ptrs  = [ p | a <- [imgBase img, imgBase img + step .. end - 1]
                , Right insn <- [isaDecode isa img a]
                , Set _ (Const v) <- lift insn
                , Just p <- [rmCodePtr rm v], p >= imgBase img, p < end ]
    inImg t = t >= toInteger (imgBase img) && t < toInteger end
    -- recursive descent with no function boundaries but the entry itself
    bodyOf f = liftFunction isa lift S.empty img f
    callsIn f = S.fromList [ fromInteger t | (_, ss) <- bodyOf f, Call (Const t) _ _ _ <- ss, inImg t ]
    trusted = close (S.fromList (ptrs ++ extra)) (S.fromList (ptrs ++ extra))
    close acc frontier
      | S.null frontier = acc
      | otherwise = let new = S.unions (map callsIn (S.toList frontier)) `S.difference` acc
                    in close (S.union acc new) new
    -- the code the trusted functions are made of: instruction starts, and
    -- every unit their instructions cover
    known  = S.fromList [ a | f <- S.toList trusted, (a, _) <- bodyOf f ]
    covers = S.fromList [ u | a <- S.toList known, Right insn <- [isaDecode isa img a]
                            , u <- [a .. a + fromIntegral (max 1 (insnUnits insn)) - 1] ]
    -- a swept call decoded in the middle of known code is a misaligned
    -- decode, not a call (sites in code nothing known reaches still count:
    -- interrupt handlers, code only reached through pointers)
    sites = [ (r, t) | (a, r, t) <- sites0, a `S.member` known || a `S.notMember` covers ]
    funcs = S.union trusted (S.fromList (map snd sites))

    unitBits = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }
    blocksOf = M.fromList [ (f, linkReturns rm (functionBlocks isa lift funcs img f)) | f <- S.toList funcs ]
    frameWith (ps, ss) f = framePass rm unitBits (calleeSlots ss) f
                       (map (annotateCalls rm (`M.lookup` ps) (`M.lookup` clobbers) leavesOf) (M.findWithDefault [] f blocksOf))

    calleeSlots ss (SomeExpr t) = case t of
      Const g -> M.findWithDefault [] (fromInteger g) ss
      _       -> []

    -- parameters are found after the frame pass: "push {r2, r3, lr}" only
    -- reserves stack space, and the dead stores it becomes do not count
    --
    -- Parameters and results are one question. What a function returns is
    -- what its callers read after the call, and passing a register on to the
    -- next call is such a read; what it takes includes what reaches its
    -- return unwritten, if a caller reads that. So both are found together,
    -- as the least solution, starting from none: a register is a parameter
    -- or a result only when some code reads it, never because two functions
    -- each assume the other does.
    --
    -- What might be read (by code that is not lifted, by callers nobody
    -- knows) is no evidence: followed through every caller and callee it
    -- makes most of the program pass registers around that no instruction
    -- looks at. It counts once, at the end, for the function concerned.
    --
    -- What a function takes ('Taken') is its argument registers and its
    -- stack arguments, always both: a register can reach a callee through
    -- the stack, and the other way round.
    taken@(params, stackSlots) = takenStep Possible tk us
    usedRets = retsStep Possible (fst tk) us
    (tk, us) = fixp (0 :: Int) ((M.fromList [ (f, []) | f <- S.toList funcs ], M.empty)
                               , M.map (const S.empty) (retsStep Seen M.empty M.empty))
    fixp n now@(t@(_, ss), u)
      | next == now = now
      | otherwise   = fixp (n + 1) next
      where
        (ps', ss') = takenStep Seen t u
        -- It only grows, so it ends; except that a function which pops its
        -- stack and jumps to itself (data read as code) takes one more slot
        -- each round, so after enough rounds the slots stay as they are.
        next = ((ps', if n < 64 then M.unionWith widest ss ss' else ss), M.unionWith S.union u (retsStep Seen (fst t) u))
    widest a b = sortOn (abs . fst) (M.toList (M.fromListWith max (a ++ b)))
    takenStep ev t u = (M.map fst new, M.filter (not . null) (M.map snd new))
      where new = M.mapWithKey (\f _ -> takenBy ev t u f) blocksOf
    takenBy ev t u f = (paramsOf cfg f bs, slots)
      where
        fr  = frameWith t f
        bs  = frBlocks fr
        cfg = paramCfg ev rm (f `S.member` pointedTo) (S.filter (\r -> mayChange f r && isResult r) . halves . S.toList <$> M.lookup f u) bs
        -- incoming stack slots read before being written ("stk_*"
        -- variables), or read at all when the frame is kept as memory
        slots = sortOn (abs . fst) $ frIncoming fr ++
          [ (c, n) | r <- S.toList (liveIn cfg f bs), take 3 r == "stk"
                   , Just c <- [M.lookup r (frSlots fr)], Just n <- [M.lookup r (frLocals fr)] ]

    -- a register results come in: a caller that reads another one after the
    -- call is not reading something the function returned
    isResult r = any (`elem` concatMap (rmParts rm) (rmRetRegs rm)) (rmOverlaps rm r)

    -- the registers callers read after a call to each function, along every
    -- path until overwritten; reaching a caller's return reads what that
    -- caller itself returns. Code no known function contains is scanned
    -- straight on from the call. (One step of 'fixp'; a function nothing
    -- calls directly has no entry.)
    retsStep :: Evidence -> M.Map Word64 [String] -> M.Map Word64 (S.Set String) -> M.Map Word64 (S.Set String)
    retsStep ev ps us = M.unionWith S.union
      (M.fromListWith S.union
         [ (fromInteger t, readsAfter ev ps us g byS b j)
         | (g, bs) <- M.toList blocksOf
         , let byS = M.fromList [ (bStart b', b') | b' <- bs ]
         , b <- bs, (j, Call (Const t) _ _ _) <- zip [0 :: Int ..] (bStmts b) ])
      (M.fromListWith S.union [ (t, usedAfter ev ps after) | (after, t) <- sites ])

    -- What a function returns: what its callers read, and when they are not
    -- all known, the first result register if the function writes it or
    -- leaves in it its own argument or what a call returned (a caller through a pointer may read
    -- it; returning it is never wrong).
    results f = case M.findWithDefault [] f rets of
      rs | callersKnown f -> rs
         | otherwise -> [ r | r <- take 1 (rmRetRegs rm), not (any (`elem` rmOverlaps rm r) rs), leaves r ] ++ rs
      where
        leaves r = or [ regName w `elem` rmOverlaps rm r | b <- bs, Set w _ <- bStmts b ] || returnsArgument rm bs
                   || or [ True | b <- bs, Call t _ _ _ <- bStmts b, returns r t ]
        returns r t = case t of
          Const g | Just rs <- M.lookup (fromInteger g) rets -> any (`elem` rmOverlaps rm r) rs
          _ -> True
        bs = frBlocks (frameWith taken f)
    pointedTo = S.fromList ptrs
    called = S.fromList ([ fromInteger t | bs <- M.elems blocksOf, b <- bs, Call (Const t) _ _ _ <- bStmts b ] ++ map snd sites)
    callersKnown f = f `S.member` called && f `S.notMember` pointedTo

    -- a register the callee leaves alone still holds the caller's value
    -- after the call: only what the callee may change can be returned
    rets = M.mapWithKey (\f us -> normRets rm (S.filter (mayChange f) us)) usedRets
    mayChange f r = case M.lookup f clobbers of
      Nothing -> True
      Just cs -> any (`elem` cs) (rmOverlaps rm r)

    readsAfter ev ps us g byS b0 j0 = go (300 :: Int) S.empty [(drop (j0 + 1) (bStmts b0), bTerm b0, S.empty)] S.empty
      where
        -- exactly what the caller returns: a caller returning AL reads AL,
        -- not the ACC around it
        -- (and one whose callers are not all known may return the first
        -- result register, so what it called last may have set it)
        callerRets = M.findWithDefault S.empty g us `S.union`
                     (if callersKnown g then S.empty else halves (take 1 (rmRetRegs rm)))
        go _ _ [] acc = acc
        go n seen ((ss, t, k) : work) acc
          | n <= 0 = acc
          | otherwise =
              let (acc', k', stop) = stmts ss k acc
              in if stop then go (n - 1) seen work acc'
                 else let rdT = newReads k' (termRegs t)
                          acc2 = S.union acc' rdT
                          nexts = [ (bStmts b, bTerm b, k') | s' <- succsOf t, not ((s', k') `S.member` seen)
                                                            , Just b <- [M.lookup s' byS] ]
                          seen' = foldr S.insert seen [ (s', k') | s' <- succsOf t ]
                          atRet = case t of { TTRet _ -> newReads k' (S.toList callerRets); _ -> S.empty }
                      in go (n - 1) seen' (nexts ++ work) (S.unions [acc2, atRet])
        stmts [] k acc = (acc, k, False)
        stmts (s : rest) k acc =
          let rd = newReads k
          in case s of
               Set r e -> stmts rest (S.union k (S.fromList (rmParts rm (regName r)))) (S.union acc (rd (names e)))
               Call t@(Const g') c _ _ ->
                 stmts rest (S.union k (S.fromList (changedBy t c)))
                       (S.union acc (rd (M.findWithDefault [] (fromInteger g') ps)))
               Call t c _ _ -> stmts rest (S.union k (S.fromList (changedBy t c))) (S.union acc (rd (names t ++ passedOn ev)))
               -- what it reads counts; past it nothing is known
               Todo _ (ReadsRegs rs) -> (S.union acc (rd (map someName rs)), k, True)
               Todo _ ReadsAny       -> (S.union acc (rd (unseen ev)), k, True)
               _ -> stmts rest k (S.union acc (rd (stmtNames s)))

    -- a register that is exactly a pair of halves is read as its halves:
    -- after MOVB AH,#0 and MOVB AL,#0 a read of ACC reads nothing older
    halves = S.fromList . concatMap split
      where split r = case rmSplit rm r of { [] -> [r]; hs -> concatMap split hs }

    -- of the registers read here, those not overwritten (k) since the call
    newReads k rs = halves rs `S.difference` k

    -- what code that is not lifted reads of a call's results
    unseen ev = case ev of { Seen -> []; Possible -> rmRetRegs rm }

    -- what a call through a pointer reads of them: its arguments are not
    -- known, so the first result may be one. (The second result register
    -- is not considered: hardly any function has one, and every function
    -- called before such a call would seem to.)
    passedOn ev = case ev of { Seen -> []; Possible -> filter (`elem` rmArgRegs rm) (take 1 (rmRetRegs rm)) }

    -- registers read after a call site, before being overwritten:
    -- straight-line, up to 16 instructions, stopping at control flow
    usedAfter ev ps a0 = go a0 (0 :: Int) S.empty S.empty
      where
        go a n killed acc
          | n >= 16 = acc
          | otherwise = case isaDecode isa img a of
              Left _ -> acc
              Right insn -> walk (lift insn) killed acc
                              (\k' acc' -> go (a + fromIntegral (max 1 (insnUnits insn))) (n + 1) k' acc')
        walk [] k acc cont = cont k acc
        walk (s : rest) k acc cont =
          let rd = newReads k
          in case s of
               Set r e   -> walk rest (S.union k (S.fromList (rmParts rm (regName r)))) (S.union acc (rd (names e))) cont
               Store{}   -> walk rest k (S.union acc (rd (stmtNames s))) cont
               Call (Const g) _ _ _ -> S.union acc (rd (M.findWithDefault [] (fromInteger g) ps))
               Call t _ _ _ -> S.union acc (rd (names t ++ passedOn ev))
               Todo _ (ReadsRegs rs) -> S.union acc (rd (map someName rs))
               Todo _ ReadsAny       -> S.union acc (rd (unseen ev))
               Intrinsic _ -> walk rest k acc cont
               Comment _ -> walk rest k acc cont
               _         -> S.union acc (rd (stmtNames s))   -- branches, return: stop

-- | Parameters: argument registers live on entry. With positional
-- arguments (AAPCS), using argument k means arguments 0..k-1 exist too.
paramsOf :: LiveCfg -> Word64 -> [TBlock] -> [String]
paramsOf cfg entry bs =
  let rm   = lcRm cfg
      live = liveIn cfg entry bs
      picked = pick [] (rmArgRegs rm)
        where isLive a = a `S.member` live || (not (null (rmSplit rm a)) && all (`S.member` live) (rmSplit rm a))
              pick acc [] = reverse acc
              pick acc (a : as)
                | isLive a, not (any (\p -> a `elem` rmOverlaps rm p) acc) = pick (a : acc) as
                | otherwise = pick acc as
  in if rmArgsPositional rm
       then case [ i | (i, a) <- zip [0 :: Int ..] (rmArgRegs rm), a `elem` picked ] of
              [] -> []
              is -> take (maximum is + 1) (rmArgRegs rm)
       else picked

-- | Liveness for parameter discovery: at a return, what the callers read is
-- live. When the callers are unknown, the parts of the first return
-- register that the function writes somewhere are (a
-- parameter may only flow into the result; a function that writes only
-- AL returns at most AL, so this does not make ACC a parameter). An
-- unlifted instruction reads what its plugin says; one that may read
-- anything, and unknown code past the lifted region, may read every
-- usual argument register (inventing a parameter is harmless, losing one is
-- not).
paramCfg :: Evidence -> RegModel -> Bool -> Maybe (S.Set String) -> [TBlock] -> LiveCfg
paramCfg ev rm pointed callersRead bs = LiveCfg
  { lcRm = rm, lcAll = possibly (S.fromList (usualArgs rm)), lcAtRet = const atReturn, lcCallRd = const S.empty
  , lcResults = \_ _ -> [], lcKeep = const False }
  where
    atReturn = case callersRead of
      Just rs | pointed   -> S.union rs (possibly atRet)
              | otherwise -> rs
      Nothing             -> possibly atRet
    possibly rs = case ev of { Seen -> S.empty; Possible -> rs }
    written = S.fromList (concat [ concatMap (rmParts rm) (writes s) | b <- bs, s <- bStmts b ])
    writes s = case s of
      Set r _ -> [regName r]
      Call{}  -> rmCallerSave rm          -- the result may be the callee's
      _       -> []
    atRet = S.fromList [ p | c <- take 1 (rmRetRegs rm), p <- rmParts rm c
                           , p `S.member` written || returnsArgument rm bs ]

-- | Whether a function may return its argument as it came: the first result
-- register is also an argument register, and nothing in the function
-- changes it (@int f(int a) { return a; }@ is a lone return). Code that
-- never returns, or an address with no code at all, returns nothing.
returnsArgument :: RegModel -> [TBlock] -> Bool
returnsArgument rm bs = case rmRetRegs rm of
  r : _ -> r `elem` rmArgRegs rm && or [ True | TTRet _ <- map bTerm bs ]
             && null [ () | b <- bs, s <- bStmts b, changes r s ]
  []    -> False
  where
    changes r s = case s of
      Set w _      -> regName w `elem` rmOverlaps rm r
      Call _ c _ _ -> any (`elem` rmOverlaps rm r) (callClobbers rm c)
      Todo _ _     -> True
      _            -> False

-- | Which return registers callers read, by the narrowest name: callers
-- that only ever read AL get AL, not ACC.
normRets :: RegModel -> S.Set String -> [String]
normRets rm used = nub
  [ name
  | c <- rmRetRegs rm
  , let rs = [ r | r <- S.toList used, r `elem` rmOverlaps rm c ]
  , not (null rs)
  , let name = case nub rs of
                 [p] | p /= c, p `elem` rmParts rm c -> p
                 _ -> c ]

names :: Expr w -> [String]
names = map someName . regsOf
