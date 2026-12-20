-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | Copy and constant propagation, on the typed IR.
--
-- Sound by construction: a binding is only kept while every register it
-- mentions is unchanged, memory reads are never duplicated or moved (a
-- real register loaded from memory stays a named register), and a call
-- keeps only what the calling convention says it preserves.
module Disasm.Decompile.Propagate
  ( Env
  , Bind(..)
  , modeDataflow
  , selectRegisters
  , propagateAll
  , propagateBlock
  , maxInline
  , exprSize
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(Block, bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , mapTTerm
  , ttermExprs
  )
import           Disasm.Decompile.Flow (someRegOf)
import           Disasm.IR
  ( RegModel(rmModes, rmModesAtCalls, rmVirtual)
  , callChanges
  , rmIO
  , rmOverlaps
  , rmParts
  , rmSplit
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Expr(Const, RegE, Rel, Sel, SExt, Trunc, ZExt)
  , Reg(Reg, regName, regW)
  , RelOp(Eq)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Set, Store, Todo)
  , alwaysUnk
  , children
  , cnst
  , eqE
  , hasMem
  , hasUnk
  , mapStmtExprs
  , regsOf
  , someBits
  , someName
  , stmtExprs
  , stmtReads
  , subExprs
  , substWith
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (simplifyT)

-- | A register and the value it holds.
data Bind = forall w. Bind !(Reg w) !(Expr w)

instance Eq Bind where
  Bind r e == Bind r' e' = regName r == regName r' && eqE e e'

instance Show Bind where
  show (Bind r e) = regName r ++ " = " ++ show e

-- | Bindings by register name.
type Env = M.Map String Bind

-- | The value bound to a register, at its width.
lookupE :: Reg w -> Env -> Maybe (Expr w)
lookupE r env = case M.lookup (regName r) env of
  Just (Bind r' e) | Just Refl <- testEquality (regW r) (regW r') -> Just e
  _ -> Nothing

bind :: Reg w -> Expr w -> Env -> Env
bind r e = M.insert (regName r) (Bind r e)

-- | One level of substitution: binding values are already in terms of
-- current register values, so they are inserted as-is.
subst :: Env -> Expr w -> Expr w
subst env = simplifyT . substWith (`lookupE` env)

mentions :: String -> Expr w -> Bool
mentions n e = n `elem` map someName (regsOf e)

bindMentions :: String -> Bind -> Bool
bindMentions n (Bind _ e) = mentions n e

isFlagCopy :: String -> Bind -> Bool
isFlagCopy k (Bind _ (RegE v)) = regName v == flagVar k
isFlagCopy _ _ = False

-- | Number of nodes, counted up to a bound; widenings and narrowings are
-- free (a value read twice per step still doubles).
exprSize :: Int -> Expr w -> Int
exprSize lim e0 = go (SomeExpr e0) 0
  where
    go _ n | n > lim = n
    go (SomeExpr e) n =
      let here = case e of { ZExt _ -> 0; SExt _ -> 0; Trunc _ -> 0; _ -> 1 }
      in foldr go (n + here) (children e)

maxInline :: Int
maxInline = 60

propagateBlock :: RegModel -> Env -> TBlock -> (TBlock, Env)
propagateBlock rm seed0 (Block a ss t) =
  let (out, env) = foldl step ([], seed) ss
      (outEnd, env') = keepAll out env
      -- the flag copies written at the end reassign their variables: a
      -- binding that reads one is stale for the branch and the blocks that
      -- follow, which get its value after the copies instead. The others
      -- (the flags' own expressions) stay, so a branch tests the compare
      -- itself and the copy is dead unless a later block reads it.
      copied = [ regName v | Set v _ <- take (length outEnd - length out) outEnd ]
      envOut = M.union (M.filter (\v -> not (any (`bindMentions` v) copied)) env) env'
  in (Block a (reverse outEnd) (mapTTerm (subst (withSplits rm envOut)) t), envOut)
  where
    -- flags read here before being set come from the previous block's copy
    seed = M.union seed0 (M.fromList [ (regName k, Bind k (RegE (flagReg k))) | SomeReg k <- blockFlags ])
    blockFlags = nub [ r | r <- concatMap stmtReads ss ++ concat [ regsOf e | SomeExpr e <- ttermExprs t ]
                                ++ [ SomeReg r' | Set r' _ <- ss ]
                         , keptFlag rm (someName r) ]
    -- Each statement is substituted with the environment left after the
    -- flag copies emitted in front of it: a copy may reassign a variable
    -- that the older bindings read.
    step (out, env0) s = case s of
      -- (a register set to itself, once the modes are known, is no read)
      Set r e | RegE r' <- subst (withSplits rm env0) e, regName r' == regName r, not (rmIO rm (regName r)), not (rmVirtual rm (regName r)) -> (out, env0)
      Set r e ->
        let -- (the flag that is set needs no copy of its old value: where the
            -- new one reads it, it is put in)
            (out0, envK) = keepBut (regName r) out env0 (invalidate rm (regName r) env0)
            e'   = subst (withSplits rm envK) e
            env1 = invalidate rm (regName r) envK
            -- (a CPU control register is read each time: an interrupt, a
            -- callee or the CPU itself may have changed it)
            ok   = not (rmIO rm (regName r)) && not (any (`mentions` e') (rmOverlaps rm (regName r)))
                   && (rmVirtual rm (regName r) || (not (hasMem e') && not (hasUnk e') && small e'))
            -- a value read twice per step (an unrolled CRC: crc << 1 ^
            -- (crc & 0x80 ? k : 0)) doubles at each substitution: past a
            -- size the register stays a variable (it is assigned anyway)
            small x = exprSize maxInline x <= maxInline
            env2 = if ok then bind r e' env1 else env1
            out' = if rmVirtual rm (regName r) then out0 else Set r e' : out0
        -- A flag read from memory is read here, into its variable, and
        -- nowhere else: substituted, the read would be in every use and
        -- every copy, and an I/O register must be read exactly once.
        -- ('foldTemps' puts a variable with one use back in its place.) So
        -- is a flag whose value has grown past the size a register's may:
        -- flags computed from flags double too (a run of conditional moves).
        in if keptFlag rm (regName r) && (not (small e') || hasMem e') then copyFlag (out', env2) (regName r) else (out', env2)
      Store ad e ->
        let (out0, env1) = keep out env0 (M.filter (not . bindHasMem) env0)
            env = withSplits rm env1
        in (Store (subst env ad) (subst env e) : out0, M.filter (not . bindHasMem) env1)
      Call tgt conv args res ->
        let changed = S.fromList (concatMap (rmOverlaps rm) (callChanges rm conv res))
            -- what the call may change, and memory, is forgotten
            survive k (Bind _ v) =
              not (k `S.member` changed) && not (hasMem v)
              && not (any ((`S.member` changed) . someName) (regsOf v))
            (out0, env1) = keep out env0 (M.filterWithKey survive env0)
            env = withSplits rm env1
            -- flag copies are ordinary variables: they survive the call
            -- (what the convention fixes holds after a helper with its own
            -- registers too: the caller's code relies on it all the same)
            env' = M.union (modesAtCalls rm)
                           (M.filterWithKey (\k v -> survive k v || (keptFlag rm k && isFlagCopy k v)) env1)
        in (Call (subst env tgt) conv [ Arg r (subst env e) | Arg r e <- args ] res : out0, env')
      -- unknown effects: forget everything, the mode registers included (a
      -- lifter cannot be relied on to say which its unlifted ones change)
      Todo _ _ -> (s : fst (keepAll out env0), M.empty)
      _      -> (s : out, env0)

    bindHasMem (Bind _ v) = hasMem v

    -- A flag binding about to be dropped (a register it reads changes) is
    -- first copied into a real variable, which the flag then names: the
    -- flag keeps its value, exactly. @after@ is the environment the
    -- statement would leave.
    keep = keepBut ""
    keepBut r out env0 after =
      let lost = [ k | (k, v) <- M.toList env0, k /= r, keptFlag rm k, not (isFlagCopy k v)
                     , M.lookup k after /= Just v ]
      in foldl copyFlag (out, env0) lost
    keepAll out env0 =
      foldl copyFlag (out, env0) [ k | (k, v) <- M.toList env0, keptFlag rm k, not (isFlagCopy k v) ]
    --
    -- The flags that still read the variable's old value go first. They may
    -- do so in a circle (the condition of an IT block is read from a flag
    -- that an instruction in an IT block set), as any parallel assignment
    -- may: then the value of the one being copied is saved first.
    copyFlag = copyFlagIn S.empty
    copyFlagIn busy (out, env) k = case M.lookup k env of
      Just b@(Bind f v0) | not (isFlagCopy k b), not (alwaysUnk v0) ->
        let var = flagReg f
            deps = [ j | (j, w) <- M.toList env, j /= k, bindMentions (regName var) w ]
            before st j | j `S.member` busy = save st j
                        | otherwise         = copyFlagIn (S.insert k busy) st j
            (out1, env1) = foldl before (out, env) deps
            v    = fromMaybe v0 (lookupE f env1)      -- (it may have been saved)
            env2 = M.filter (not . bindMentions (regName var)) env1
        in (Set var v : out1, bind f (RegE var) env2)
      _ -> (out, env)
    save (out, env) j = case M.lookup j env of
      Just (Bind f v) | not (alwaysUnk v) ->
        let old = Reg (flagVar (regName f) ++ "_was") (regW f)
        in (Set old v : out, bind f (RegE old) env)
      _ -> (out, env)

-- | Flag plumbing that is kept in a variable when it outlives the
-- registers it was computed from: every virtual register (they are in no
-- statement that is left, so one that is not kept is lost), but the mode
-- registers (DP, SXM), which have their own dataflow.
keptFlag :: RegModel -> String -> Bool
keptFlag rm r = rmVirtual rm r && r `notElem` rmModes rm

-- | The C variable holding a flag: cc.b -> cc_b. Never the flag's own name.
flagVar :: String -> String
flagVar r
  | '.' `elem` r = map (\c -> if c == '.' then '_' else c) r
  | otherwise    = r ++ "_"

flagReg :: Reg w -> Reg w
flagReg r = Reg (flagVar (regName r)) (regW r)

-- | Constant halves make a constant whole and vice versa (C28x: AL = 8 and
-- AH = 1 give ACC = 0x10008; ACC = 0x10008 gives AL = 8). Only constants:
-- splitting a general expression would print worse than the register.
withSplits :: RegModel -> Env -> Env
withSplits rm env = M.union env (M.fromList (wholes ++ halves ++ lows))
  where
    bits = someBits . someRegOf rm
    constB n v = case someRegOf rm n of
      SomeReg r -> (n, Bind r (withKnown (regW r) (cnst v)))
    -- a part that is not one of a split pair is the low bits (C28x ARn of XARn)
    lows   = [ constB p (v `mod` (2 ^ bits p))
             | (w, v) <- consts, null (rmSplit rm w)
             , p <- rmParts rm w, p /= w, not (M.member p env) ]
    wholes = [ constB w (combine (zip hs vs))
             | h <- M.keys env, w <- rmOverlaps rm h, w /= h
             , let hs = rmSplit rm w, not (null hs), not (M.member w env)
             , Just vs <- [mapM (`lookup` consts) hs] ]
    halves = [ constB h ((v `div` (2 ^ sh)) `mod` (2 ^ bits h))
             | (w, v) <- consts, let hs = rmSplit rm w, not (null hs)
             , (h, sh) <- zip hs (scanl (+) 0 (map bits hs)), not (M.member h env) ]
    consts = [ (k, v) | (k, Bind _ (Const v)) <- M.toList env ]
    combine parts = sum [ (v `mod` (2 ^ bits h)) * 2 ^ sh
                        | ((h, v), sh) <- zip parts (scanl (+) 0 [ bits h | (h, _) <- parts ]) ]

-- | Propagate every block, in address order. A block whose predecessors
-- all lie earlier starts from the bindings their final environments agree
-- on: the state on entry is the state at the end of whichever predecessor
-- ran, so a fact true at the end of all of them holds (this is what lets
-- a compare feed a chain of conditional branches, including a shared
-- one). Other blocks (loop heads, the entry) start from the mode-register
-- dataflow only.
propagateAll :: RegModel -> Word64 -> M.Map Word64 Env -> [TBlock] -> [TBlock]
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

predMap :: [TBlock] -> M.Map Word64 [Word64]
predMap bs = M.map nub (M.fromListWith (++) [ (s, [bStart b]) | b <- bs, s <- succsOf (bTerm b) ])

-- | The mode registers the calling convention fixes, on entry to a function
-- and after a call.
modesAtCalls :: RegModel -> Env
modesAtCalls rm = M.fromList [ (regName r, Bind r (cnstOf r v)) | (n, v) <- rmModesAtCalls rm, SomeReg r <- [someRegOf rm n] ]
  where
    cnstOf :: Reg w -> Integer -> Expr w
    cnstOf r v = withKnown (regW r) (cnst v)

-- | Global forward dataflow for the mode registers (DP, SXM, ...): the
-- constant each holds on entry to every block, when all predecessors
-- agree. The function's entry has what the calling convention promises
-- ('rmModesAtCalls'), and nothing else.
modeDataflow :: RegModel -> Word64 -> [TBlock] -> M.Map Word64 Env
modeDataflow rm entry bs = go (M.singleton entry (modesAtCalls rm)) [entry]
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
    isConst (Bind _ (Const _)) = True
    isConst _                  = False

-- | Where a mode register says which register is meant (the C28x's ARP), the
-- lifted code reads and sets all it could be. Put the mode's value in
-- wherever it is known, so that only the one is left, before anything asks
-- what a function reads, changes or takes as parameters. Other code stays as
-- it is.
selectRegisters :: RegModel -> Word64 -> [TBlock] -> [TBlock]
selectRegisters rm entry bs
  | not (any selects (concatMap blockExprs bs)) = bs
  | otherwise = [ b { bStmts = reverse ss, bTerm = mapTTerm (subst out) (bTerm b) }
                | b <- bs, let (ss, out) = foldl step ([], M.findWithDefault M.empty (bStart b) ins) (bStmts b) ]
  where
    ins = modeDataflow rm entry bs
    isMode r = r `elem` rmModes rm
    blockExprs b = concatMap stmtExprs (bStmts b) ++ ttermExprs (bTerm b)
    selects (SomeExpr e) = or [ isMode (regName m) | SomeExpr (Sel (Rel Eq (RegE m) (Const _)) (RegE _) _) <- subExprs e ]
    step (ss, env) s = case mapStmtExprs (subst env) s of
      Set r (RegE r') | regName r == regName r', not (rmIO rm (regName r)) -> (ss, env)
      s'@(Set r e) | isMode (regName r) -> (s' : ss, case e of { Const _ -> bind r e env; _ -> M.delete (regName r) env })
      s'@(Call _ conv _ res) -> (s' : ss, M.union (modesAtCalls rm) (foldr M.delete env (callChanges rm conv res)))
      s'@(Todo _ _) -> (s' : ss, M.empty)
      s' -> (s' : ss, env)

-- | Drop every binding for r (and overlapping regs) and every binding
-- whose value reads any of them.
invalidate :: RegModel -> String -> Env -> Env
invalidate rm r = M.filterWithKey (\k v -> k `notElem` ov && not (any (`bindMentions` v) ov))
  where ov = rmOverlaps rm r ++ concatMap (rmOverlaps rm) (rmParts rm r)
