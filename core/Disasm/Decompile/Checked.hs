-- | The structurer's tree checked against the blocks it was made of:
-- formal/Anamorph/C/Check.agda's checkStruct,
-- extracted, judges the tree with a table of where each block's code
-- begins in it, which its collectB finds here. Where the check holds,
-- each run of the blocks is one of the tree (Anamorph.C.Check.Sound);
-- where it does not, the function is printed as its blocks, with gotos
-- ('plainC').
module Disasm.Decompile.Checked
  ( checked
  , plainC
  , treeU
  ) where

import qualified Anamorph.C.Check as K
import qualified Anamorph.C.Cont as K (Cont(Kstop), Pos(At, Cnd), findLabel, next, retArgs)
import           Anamorph.C.Equal (eqPos)
import qualified Anamorph.C.Tree as UT
import qualified Anamorph.Flow.Live as U (byAddr)
import           Anamorph.IR.Equal (eqE)
import qualified Anamorph.IR.Simplify as U (Fuel(Done, More))
import qualified Anamorph.IR.Stmt as U
import qualified Anamorph.Prim.Containers as U (lookupM)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.Bridge (argU, blockU, casesU, stmtU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , Label(Default, Is)
  , TBlock
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  )
import           Disasm.Decompile.Cond (Cond(After, Both, OneOf, Test))
import           Disasm.Decompile.Structure
  ( C
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CRetVal,
          CStmt, CSwitch, CSwitchS )
  , Condition
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Disasm.IR.Typed (Arg(Arg), Expr(RegE), SomeExpr(SomeExpr), Stmt(Set))
import           Disasm.IR.Typed.Simplify (toU)

condU :: Condition -> UT.Cond
condU c = case c of
  Test e    -> UT.Test (toU e)
  After s d -> UT.After (stmtU s) (condU d)
  Both a b  -> UT.Both (condU a) (condU b)
  OneOf a b -> UT.OneOf (condU a) (condU b)

loopU :: LoopKind -> UT.LoopKind
loopU k = case k of
  DoWhile c -> UT.DoWhile (condU c)
  Forever   -> UT.Forever
  While c   -> UT.While (condU c)
  For i c u -> UT.For (stmtU i) (condU c) (stmtU u)

labelU :: Label -> UT.Label
labelU l = case l of
  Is v    -> UT.Is v
  Default -> UT.Default

-- | The tree, as the formal model has it.
treeU :: C -> UT.CTree
treeU c = case c of
  CStmt s                 -> UT.CStmt (stmtU s)
  CIf e a b               -> UT.CIf (condU e) (map treeU a) (map treeU b)
  CLoop k b               -> UT.CLoop (loopU k) (map treeU b)
  CGoto l                 -> UT.CGoto (toInteger l)
  CIfGoto e l             -> UT.CIfGoto (condU e) (toInteger l)
  CBreak                  -> UT.CBreak
  CIfBreak e              -> UT.CIfBreak (condU e)
  CContinue               -> UT.CContinue
  CLabel l                -> UT.CLabel (toInteger l)
  CRet as                 -> UT.CRet (map argU as)
  CSwitch (SomeExpr e) cs -> UT.CSwitch (toU e) (casesU cs)
  CRetCall s              -> case stmtU s of
    u@(U.Call _ _ _ rs) -> UT.CRetOf u (K.retArgs rs)
    u                    -> UT.CRetOf u []
  CRetVal r v e           -> UT.CRetOf (stmtU (Set v e)) [argU (Arg r (RegE v))]
  CSwitchS (SomeExpr e) a -> UT.CSwitchS (toU e) [ (map labelU ls, map treeU b) | (ls, b) <- a ]

sizeT :: UT.CTree -> Int
sizeT c = 1 + case c of
  UT.CIf _ a b      -> sum (map sizeT a) + sum (map sizeT b)
  UT.CLoop _ b      -> sum (map sizeT b)
  UT.CSwitchS _ arms -> sum [ sum (map sizeT b) | (_, b) <- arms ]
  _                 -> 0

-- | Where each block reached from the entry begins: at its label, if the
-- tree has one, else where the first block found to go to it hands over
-- (from there, where its first statement is made).
tableOf :: U.Fuel -> [UT.CTree] -> [U.Block] -> Integer -> K.Tab
tableOf n body bs a0 = go M.empty S.empty [(a0, start a0 (seek a0 (K.At body K.Kstop)))]
  where
    bm = U.byAddr bs
    start a p = maybe p (uncurry K.At) (K.findLabel a body K.Kstop)
    -- the first position, by steps that read nothing or either way of a
    -- test, that makes the block's first statement (or, none, its end);
    -- for a block that only jumps, where it is handed over (it has no
    -- position: 'only'), or on a cycle of such blocks a step that goes
    -- nowhere else
    seek g q = case U.lookupM g bm of
      Just b | s : _ <- U.bStmts b -> fromMaybe q (bfs (K.headsWith s) [q] [] (256 :: Int))
             | only b -> q
             | isJust (jumpOnly b) -> fromMaybe (K.settle n body q) (bfs isFix [q] [] (256 :: Int))
             | Just ok <- endHead (U.bTerm b) -> fromMaybe q (bfs ok [q] [] (256 :: Int))
      _ -> K.settle n body q
    -- (a step that reads nothing and goes nowhere else: a loop of blocks
    -- that only jump)
    isFix p = maybe False (eqPos p) (K.next body p)
    -- (an empty block's end made at a position)
    endHead t = case t of
      U.TRet xs      -> Just (K.isRet xs)
      U.TEnd         -> Just K.isEnd
      U.TIf c _ _    -> Just (\p -> case p of
                           K.Cnd (UT.Test x) _ _ -> eqE c x || eqE (K.negT c) x
                           _                     -> False)
      U.TSwitch e _  -> Just (\p -> case p of
                           K.At (UT.CSwitch x _ : _) _  -> eqE e x
                           K.At (UT.CSwitchS x _ : _) _ -> eqE e x
                           _                            -> False)
      _              -> Nothing
    bfs _ [] _ _ = Nothing
    bfs _ _ _ 0 = Nothing
    bfs ok (p : ps) seen k
      | any (eqPos p) seen = bfs ok ps seen k
      | ok p               = Just p
      | otherwise          = bfs ok (ps ++ outs p) (p : seen) (k - 1)
    outs p = case p of
      K.Cnd (UT.Test _) t f -> [t, f]
      _                     -> maybe [] pure (K.nextC body p)
    -- (a block that only jumps (or tests to one target either way), with
    -- no label and on no cycle of such
    -- blocks, has no position of its own: a jump to it is checked to make
    -- its target's code)
    jumpOnly b = if null (U.bStmts b) then case U.bTerm b of
        U.TGoto g -> Just g
        U.TFall g -> Just g
        U.TIf _ g h | g == h -> Just g
        _         -> Nothing
      else Nothing
    only b = isJust (jumpOnly b) && not (onCycle (U.bStart b) (jumpOnly b) (64 :: Int))
    onCycle _ Nothing _ = False
    onCycle _ _ 0 = True
    onCycle a (Just g) k = g == a || onCycle a (U.lookupM g bm >>= jumpOnly) (k - 1)
    go tab _ [] = M.toList tab
    go tab done ((a, p) : rest)
      | S.member a done = go tab done rest
      | otherwise = case U.lookupM a bm of
          Nothing -> go tab done rest
          Just b ->
            let new = [ (g, start g (seek g q)) | (g, q) <- fromMaybe [] (K.collectB n body p (U.bStmts b) (U.bTerm b)) ]
                labelled = isJust (K.findLabel a body K.Kstop)
                tab' = if only b && not labelled && a /= a0 then tab else M.insert a p tab
            in go tab' (S.insert a done) (rest ++ new)

-- | The tree of the blocks entered at the entry, checked.
checked :: Word64 -> [TBlock] -> [C] -> Bool
checked entry bs cs = K.checkStruct n body us a0 (tableOf n body us a0)
  where
    body = map treeU cs
    us   = map blockU bs
    a0   = toInteger entry
    n    = iterate U.More U.Done !! (4 * (sum (map sizeT body) + sum (map (length . U.bStmts) us)) + 64)

-- | The blocks as they are: each its label, its statements and a goto
-- for its end (those that end the function last).
plainC :: [TBlock] -> [C]
plainC bs = concatMap one (filter (not . ends) bs ++ filter ends bs)
  where
    ends b = case bTerm b of
      TTEnd -> True
      _     -> False
    one b = CLabel (bStart b) : map CStmt (bStmts b) ++ case bTerm b of
      TTGoto g      -> [CGoto g]
      TTFall g      -> [CGoto g]
      TTIf e g h    -> [CIfGoto (Test e) g, CGoto h]
      TTRet as      -> [CRet as]
      TTSwitch e cs -> [CSwitch (SomeExpr e) cs]
      TTEnd         -> []
