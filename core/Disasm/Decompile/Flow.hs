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
  , liveCfgA
  , rowsOkA
  , rowsOkOf
  , spPartOk
  , keptOkOf
  , modelCfgA
  , fnCfgA
  , foldCfgOf
  , inOrderA
  , clobFlatDiff
  , foldCfgA
  , widthsOneOf
  , widthsTwo
  , askedAfterCalls
  , askedAtEntry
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

import qualified Anamorph.Flow.Bits as FB (Ask(Only))
import qualified Anamorph.Flow.Bits.Live as LB (backB, endB, liveBits)
import qualified Anamorph.Flow.Control as C
import qualified Anamorph.Flow.Fold as FT
import qualified Anamorph.Flow.Live as A
import qualified Anamorph.Flow.Model as AM
import qualified Anamorph.Flow.Model.Cfg as AC
import qualified Anamorph.Flow.Target as TG
import qualified Anamorph.IR.EvalI as EI (bitsI)
import qualified Anamorph.IR.Expr as UE
import qualified Anamorph.IR.Stmt as U
import qualified Anamorph.Prim.Containers as PC (toListNM)
import           Data.List (nub, tails)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, isNothing)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.Access (ioRead)
import           Disasm.Decompile.Bridge
  ( argB
  , blocksBack
  , blocksFrom
  , blockU
  , controlBack
  , exprB
  , regU
  , stmtB
  )
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(bStart, bStmts, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , Term(TIf, TRet, TSwitch)
  , TTerm
  , lowerBlock
  , ttermExprs
  )
import           Disasm.IR
  ( RegModel(rmArgOrder, rmFloatReg, rmRareArgs, rmRegs, rmSP, rmViews, rmVirtual)
  , atDevice
  , byLink
  , callClobbers
  , keptNames
  , linked
  , rmCallerSave
  , rmIO
  , rmOverlaps
  , rmParts
  , rmSplit
  , usualArgs
  , viewMach
  , viewRows
  )
import qualified Disasm.IR as L
import qualified Disasm.IR.Lower as Lo
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, Sub)
  , Conv(Std)
  , Expr(Bin, Const, Logic, MemE, RegE, Sel, ZExt)
  , Reg(regName, regW)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Set, Store)
  , W(W64)
  , children
  , cnst
  , eqE
  , regsOf
  , signedAt
  , someName
  , stmtReads
  , subExprs
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (machine)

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
annotateCalls :: RegModel -> (Word64 -> Maybe [String]) -> (Word64 -> Maybe [String]) -> (Word64 -> [(String, Integer)]) -> (Word64 -> [String]) -> [TBlock] -> [TBlock]
annotateCalls rm params clobbers leaves rets bs =
  [ b { bStmts = concat [ ann (rs ++ fs) s : modesAfter s | (rs, (fs, s)) <- zip (leftForCall rm rets bs b) (floatsSet rm bs b) ] } | b <- bs ]
  where
    ann fs s = case s of
      Call t c _ res ->
        let rs = case t of
              Const g | Just ps <- params (fromInteger g) -> ps
              _ -> [ r | r <- usualArgs rm, not (any (\w -> w /= r && r `elem` rmParts rm w) (usualArgs rm)) ] ++ fs
            c' = case (t, c) of
              (Const g, Std _) | Just cs <- clobbers (fromInteger g) ->
                Std ([ byLink | linked c ] ++ [ someRegOf rm r | r <- rmCallerSave rm, r `notElem` cs ])
              _ -> c
        in Call t c' [ Arg r (RegE r) | n <- rs, SomeReg r <- [someRegOf rm n] ] res
      _ -> s
    -- the constants the callee leaves in mode registers
    modesAfter s = case s of
      Call (Const g) (Std _) _ _ -> [ Set r (withKnown (regW r) (cnst v)) | (n, v) <- leaves (fromInteger g), SomeReg r <- [someRegOf rm n] ]
      _ -> []

-- | For each statement of the block, the rare argument registers written
-- (somewhere on the way there since the last call, or by that call: given
-- what each function returns) and not read since.
leftForCall :: RegModel -> (Word64 -> [String]) -> [TBlock] -> TBlock -> [[String]]
leftForCall rm rets bs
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
      Call (Const g) _ _ _ -> S.fromList [ x | x <- rare, r <- rets (fromInteger g), r `elem` rmOverlaps rm x ]
      Call {} -> S.empty
      _       -> unread s k
    unread s = case s of
      Set f _ | rmVirtual rm (regName f) -> id
      -- (a copy of all of it keeps it for later: it is still what was set
      -- for the call, as a 64-bit argument's low half in P)
      Set _ (RegE r) | regName r `elem` rare -> id
      -- (nor is keeping it in the frame)
      Store a (RegE r) | regName r `elem` rare, or [ Just (regName x) == rmSP rm | SomeReg x <- regsOf a ] -> id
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
  , lcSigs    :: [(Integer, [UE.Reg])]       -- ^ each target's parameters
  }

-- | The register model and the 'LiveCfg', as the liveness compiled from
-- Agda takes them (formal/Anamorph/Flow/Live.agda, where it is proved). Each
-- field is the function of the same name here.
liveCfgA :: LiveCfg -> TG.LiveCfg
liveCfgA cfg = AC.liveCfgOf (modelCfgA (lcRm cfg) (lcUnit cfg)) (fnCfgA cfg)

-- | What of a configuration is the function's.
fnCfgA :: LiveCfg -> AC.FnCfg
fnCfgA cfg = AC.MkFnCfg
  { AC.fnAll     = lcAll cfg
  , AC.fnAtRet   = lcAtRet cfg . map argB
  , AC.fnCallRd  = lcCallRd cfg . exprB
  , AC.fnSigs    = lcSigs cfg
  , AC.fnResults = \u live -> [ regU r | SomeReg r <- lcResults cfg (exprB u) live ]
  }

-- | What of a configuration is the register model's
-- (formal/Anamorph/Flow/Model/Cfg.agda): the same for every function, so
-- every pass's configuration names the registers as the semantics'.
modelCfgA :: RegModel -> Int -> AC.ModelCfg
modelCfgA rm unit = AC.MkModelCfg
  { AC.mdRows    = viewRows (rmViews rm)
  , AC.mdMach    = viewMach (rmViews rm)
  , AC.mdRegAt   = regAtA rm
  , AC.mdIO      = rmIO rm
  , AC.mdIoRead  = \u -> case exprB u of SomeExpr e -> ioRead rm unit (Lo.exact e)
  , AC.mdKept    = keptNames rm
  , AC.mdSave    = rmCallerSave rm
  , AC.mdRegs    = M.keys (rmRegs rm)
  , AC.mdMachine = machine
  }

-- | A machine register by name, as the compiled code takes it.
regAtA :: RegModel -> String -> Maybe UE.Reg
regAtA rm n = fmap (\(SomeReg r) -> regU r) (M.lookup n (rmRegs rm))

-- | The register model's rows well formed (Anamorph.Flow.Model.rowsOk): the
-- register file the passes are proved against is built from them
-- (formal/Anamorph/Flow/Model/RegFile.agda), so the passes run only where
-- they pass.
rowsOkA :: LiveCfg -> Bool
rowsOkA cfg = rowsOkOf (lcRm cfg) (viewRows (rmViews (lcRm cfg)))

-- | Rows well formed, of the register model's machine registers.
rowsOkOf :: RegModel -> [(String, [String])] -> Bool
rowsOkOf rm = AM.rowsOk (regAtA rm)

-- | The stack pointer, if a part of a register, is of one its parts make
-- exactly, neither it nor sp0 among them: the frame pass's spCanon
-- (formal/Anamorph/Flow/Model/RegFile.agda, sp-canon's PartOK) holds of
-- the model so.
spPartOk :: RegModel -> Bool
spPartOk rm = and [ not (null sp') && w `notElem` sp' && "sp0" `notElem` sp'
                  | Just sp <- [L.rmSP rm], (w, ps) <- rows, sp `elem` ps, w /= sp
                  , let sp' = AM.splitOf rows (regAtA rm) w ]
  where rows = viewRows (rmViews rm)

-- | No caller-save register meets the stack pointer or sp0: with the
-- clobbers 'Anamorph.Flow.Model.clobbersOf' gives, no call's writes reach
-- them (formal/Anamorph/Flow/Model/Conv.agda, kept-touch: framePass's
-- spKept and sp0Kept).
keptOkOf :: RegModel -> Bool
keptOkOf rm = AM.keptOk (viewRows (rmViews rm)) (keptNames rm) (rmCallerSave rm)

-- | The registers a call of its own convention clobbers with the model's
-- rows and not with flatModel's, or the other way: none, the clobbers are
-- of the machine's rows ('viewMach'), so the passes before storage and
-- after it agree on what a call changes (formal/Anamorph/Flow/Pipeline/
-- Model.agda, clobOF). (With the rows of each, Hexagon's r29_r28, which
-- meets the stack pointer r29, was kept by one and changed by the other.)
clobFlatDiff :: RegModel -> [String]
clobFlatDiff rm = filter (\n -> (n `elem` own rm) /= (n `elem` own (L.flatModel rm))) (M.keys (rmRegs rm))
  where own m = TG.lcClobbers (liveCfgA (LiveCfg m S.empty (const S.empty) (const S.empty) (\_ _ -> []) 8 [])) (U.Own [])

-- | One width per name over a function's versions and the names propagation
-- may make of their registers and the machine's, the machine's registers
-- at the model's (Anamorph.Flow.Model.widthsOne): the function's register
-- file gives each name its width (formal/Anamorph/Flow/Model/Widths.agda),
-- so the passes' proofs hold only where it passes.
widthsOneOf :: RegModel -> [[U.Block]] -> [(String, String)] -> Bool
widthsOneOf rm vs bases = AM.widthsOne (regAtA rm) machs vs && AM.basesOk (regAtA rm) machs vs bases
  where machs = [ regU r | SomeReg r <- M.elems (rmRegs rm) ]

-- | The names that fail 'widthsOneOf', each with its widths and the
-- versions that have them (the machine's are in each), for the error.
widthsTwo :: RegModel -> [[U.Block]] -> [(String, String)] -> [String]
widthsTwo rm vs bases = [ n ++ " " ++ show (M.toList (M.map S.toList ws)) | (n, ws) <- M.toList table, M.size ws > 1 ]
                        ++ [ n ++ " not as " ++ b | (n, b) <- bases, fmap M.keys (M.lookup n table) /= fmap M.keys (M.lookup b table) ]
  where
    table = M.fromListWith (M.unionWith S.union) [ (UE.regName r, M.singleton (EI.bitsI (UE.regW r)) (S.singleton i)) | (i, v) <- zip [0 :: Int ..] vs, r <- AM.entriesOf machs [v] ]
    machs = [ regU r | SomeReg r <- M.elems (rmRegs rm) ]

-- | Live registers at the end of each block's statements.
liveness :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveness cfg bs = M.mapKeysMonotonic fromInteger (A.liveness (liveCfgA cfg) (map blockU bs))

-- | Registers live on entry to the function.
liveIn :: LiveCfg -> Word64 -> [TBlock] -> S.Set String
liveIn cfg entry bs = A.liveIn (liveCfgA cfg) (toInteger entry) (map blockU bs)

-- | Drop dead register writes and record which call results are used.
dse :: LiveCfg -> [TBlock] -> [TBlock]
dse cfg bs = blocksBack bs (A.dse (liveCfgA cfg) (map blockU bs))

-- | A register that is exactly a pair of halves is live as its halves, so
-- writing both halves kills it (C28x: MOV AL; MOV AH; then reading ACC).
expandLive :: RegModel -> S.Set String -> S.Set String
expandLive rm = A.expandLive (liveCfgA (LiveCfg rm S.empty (const S.empty) (const S.empty) (\_ _ -> []) 8 []))

-- | Each call, with the registers live right after it.
liveAfterCalls :: LiveCfg -> [TBlock] -> [(Stmt, S.Set String)]
liveAfterCalls cfg bs = [ (stmtB s, l) | (s, l) <- A.liveAfterCalls (liveCfgA cfg) (map blockU bs) ]

-- | What is asked after the calls to each address: the registers of which
-- some bit matters there ('LB.liveBits', proved of a file where no two
-- registers overlap). Of one that overlaps another nothing is said of bits:
-- a write of it is taken to need all it reads, and it is left to
-- 'liveAfterCalls', which knows of overlaps.
askedAfterCalls :: LiveCfg -> [TBlock] -> M.Map Integer (S.Set String)
askedAfterCalls cfg bs = M.fromListWith S.union
  [ (t, asked rest)
  | (b, asked) <- askedBefore cfg bs, (U.Call (UE.Const _ t) _ _ _, rest) <- zip (U.bStmts b) (drop 1 (tails (U.bStmts b))) ]

-- | The same where a function is entered: of its registers live there by
-- name ('liveIn'), those of which some bit matters. (`mov cx, dx` keeps the
-- upper bits of rcx, and is no reading of it where they reach nothing.)
askedAtEntry :: LiveCfg -> Word64 -> [TBlock] -> S.Set String
askedAtEntry cfg entry bs = S.filter (\r -> r `S.member` asked || rmOverlaps (lcRm cfg) r /= [r]) live
  where
    live  = liveIn cfg entry bs
    asked = S.unions [ before (U.bStmts b) | (b, before) <- askedBefore cfg bs, U.bStart b == toInteger entry ]

-- | Each block, and what is asked before a last part of its statements.
askedBefore :: LiveCfg -> [TBlock] -> [(U.Block, [U.Stmt] -> S.Set String)]
askedBefore cfg bs = [ (b, \ss -> S.fromList [ n | (n, q) <- PC.toListNM (snd (LB.backB cfgA (LB.endB ends b) ss)), asks q ]) | b <- us ]
  where
    cfgA = liveCfgA cfg
    us   = map (blockU . plain) bs
    ends = LB.liveBits cfgA us
    asks q = case q of { FB.Only 0 -> False; _ -> True }
    plain b = b { bStmts = map whole (bStmts b) }
    whole s = case s of
      Set r e | rmOverlaps (lcRm cfg) (regName r) /= [regName r] -> Store (Const 0 :: Expr 'W64) e
      _ -> s

-- | Live registers on entry to each block.
liveIns :: LiveCfg -> [TBlock] -> M.Map Word64 (S.Set String)
liveIns cfg bs = M.mapKeysMonotonic fromInteger (A.liveIns (liveCfgA cfg) (map blockU bs))

-- | Fold a temporary into its only use: @r = e; ...; x = f(r)@ becomes
-- @x = f(e)@ when r is read exactly once and is dead afterwards. This is
-- what turns @r0 = RCC->CR; r0 = r0 | 1; RCC->CR = r0@ into
-- @RCC->CR = RCC->CR | 1@. It never changes the order of memory accesses:
-- when e reads memory, only register-only statements may lie between the
-- definition and the use, and the use must still read in that order
-- ('inOrder'); nothing in between may write r or anything e
-- reads; the use may not read r twice (a load is never duplicated).
foldTemps :: LiveCfg -> [TBlock] -> [TBlock]
foldTemps cfg bs = blocksFrom bs (FT.foldTemps (foldCfgA cfg) (map blockU bs))

-- | foldTemps's configuration, as the compiled code takes it.
foldCfgA :: LiveCfg -> FT.FoldCfg
foldCfgA cfg = foldCfgOf (lcRm cfg) (liveCfgA cfg)

-- | foldTemps's configuration, of its liveness.
foldCfgOf :: RegModel -> TG.LiveCfg -> FT.FoldCfg
foldCfgOf rm live = FT.MkFoldCfg
  { FT.fcLive    = live
  , FT.fcVirtual = rmVirtual rm
  , FT.fcInOrder = inOrderA rm
  }

-- | 'inOrder', as the compiled code takes it.
inOrderA :: RegModel -> UE.Expr -> [[UE.Expr]] -> Bool
inOrderA rm u gs = case exprB u of
  SomeExpr e -> inOrder rm e [ map exprB g | g <- gs ]

-- | An address @sp0 + k@ (at any width: a 16-bit stack pointer is widened
-- to form a 32-bit address) as k.
slotOff :: Expr w -> Maybe Integer
slotOff e = case e of
  RegE r | regName r == "sp0" -> Just 0
  Bin Add a k@(Const v) -> (+ signedAt k v) <$> slotOff a
  Bin Sub a k@(Const v) -> subtract (signedAt k v) <$> slotOff a
  ZExt a -> slotOff a
  _ -> Nothing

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

-- The passes on the control flow run from the Agda, where they are proved
-- to keep what a function does (formal/Anamorph/Flow/Control.agda and
-- Control/Sim.agda).
controlPass :: ([U.Block] -> [U.Block]) -> [TBlock] -> [TBlock]
controlPass p bs = controlBack bs (p (map blockU bs))

-- | Merge a conditional branch into the one before it when the second is
-- reached only from the first and does nothing else:
--
-- > A: if (c1) goto T; B: if (c2) goto T; N:   =>  A: if (c1 || c2) goto T; N:
-- > A: if (c1) goto N; B: if (c2) goto T; N:   =>  A: if (!c1 && c2) goto T; N:
--
-- c2 was computed from the state at the end of A (B is empty and its only
-- predecessor is A), so evaluating it there is exact.
foldConds :: Word64 -> [TBlock] -> [TBlock]
foldConds entry = controlPass (C.foldConds (toInteger entry))

-- | A condition that became constant is no branch: what it never reaches
-- goes away.
constBranches :: Word64 -> [TBlock] -> [TBlock]
constBranches entry = controlPass (C.constBranches (toInteger entry))

-- ---------------------------------------------------------------------------
-- Reachability
-- ---------------------------------------------------------------------------

-- | A jump to a block that only jumps on goes where that one does (Thumb-2
-- reaches a far target by hops; a shared return is then out of sight).
threadJumps :: Word64 -> [TBlock] -> [TBlock]
threadJumps entry = controlPass (C.threadJumps (toInteger entry))

-- | For the order the blocks are in: what does not go on to the next block
-- is a jump; of a condition, the side that does is the fallthrough.
onward :: [TBlock] -> [TBlock]
onward = controlPass C.onward

-- | Drop blocks no path from the entry reaches.
pruneUnreachable :: Word64 -> [TBlock] -> [TBlock]
pruneUnreachable entry = controlPass (C.pruneUnreachable (toInteger entry))
