-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE RankNTypes #-}
-- | The meaning of structured C, on the state of "Disasm.IR.Eval": what
-- the structurer's output must do to be the blocks it was made from.
--
-- The tree is compiled to flat code (labels and jumps), which gives gotos
-- into and out of nested statements their C meaning without a special
-- case for each shape.
module Disasm.Decompile.RunC
  ( runC
  ) where

import qualified Data.Map.Strict as M
import           Data.Word (Word64)
import           Disasm.Decompile.CFG (Label(Default, Is), labelled)
import           Disasm.Decompile.Structure
  ( C
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CStmt,
          CSwitch, CSwitchS )
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Disasm.IR (Expr(RegE), Stmt(Call, Set))
import           Disasm.IR.Eval
  ( Cfg(cfgClobber, cfgResults)
  , Outcome(Done, OutOfFuel, Undefined)
  , St
  , evalE
  , execStmt
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T

data Flat
  = FStmt Stmt
  | FLabel Lbl
  | FJump Lbl
  | FJumpIf Expr Bool Lbl              -- ^ jump when the condition is (non)zero
  | FRet [Expr]
  | FRetCall Stmt
  | FTable Expr [(Label, Lbl)]         -- ^ value, where each goes
  | FBad String                        -- ^ a statement with no meaning here

data Lbl = LAddr Word64 | LGen Int
  deriving (Eq, Ord, Show)

-- | The structured C (typed) as flat lowered code, as the printer lowers it.
flatten :: [C] -> [Flat]
flatten cs0 = fst (goList (Nothing, Nothing) cs0 0)
  where
    ls = Lo.lowerStmt
    lx :: T.Expr w -> Expr
    lx = Lo.exact
    retVal (T.Arg r e) = case ls (T.Set r e) of
      Set _ v -> v
      _       -> lx e
    -- (where a break goes, and a continue)
    goList brk cs n = foldl (\(acc, k) c -> let (f, k') = go brk c k in (acc ++ f, k')) ([], n) cs
    go brk c n = case c of
      CStmt s      -> ([FStmt (ls s)], n)
      CLabel a     -> ([FLabel (LAddr a)], n)
      CGoto a      -> ([FJump (LAddr a)], n)
      CIfGoto e a  -> ([FJumpIf (lx e) True (LAddr a)], n)
      CBreak       -> (maybe [FBad "break outside a loop"] (\b -> [FJump b]) (fst brk), n)
      CContinue    -> (maybe [FBad "continue outside a loop"] (\b -> [FJump b]) (snd brk), n)
      CIfBreak e   -> (maybe [FBad "break outside a loop"] (\b -> [FJumpIf (lx e) True b]) (fst brk), n)
      CRet rs      -> ([FRet (map retVal rs)], n)
      CRetCall s   -> ([FRetCall (ls s)], n)
      CSwitch (T.SomeExpr e) ts -> ([FTable (lx e) [ (l, LAddr t) | (ls', t) <- labelled ts, l <- ls' ]], n)
      CIf e th el ->
        let lElse = LGen n; lEnd = LGen (n + 1)
            (t, n1) = goList brk th (n + 2)
            (f, n2) = goList brk el n1
        in ([FJumpIf (lx e) False lElse] ++ t ++ [FJump lEnd, FLabel lElse] ++ f ++ [FLabel lEnd], n2)
      CLoop k body ->
        let top = LGen n; cont = LGen (n + 1); exit = LGen (n + 2)
            (b, n1) = goList (Just exit, Just cont) body (n + 3)
        in case k of
             Forever   -> ([FLabel top] ++ b ++ [FLabel cont, FJump top, FLabel exit], n1)
             DoWhile e -> ([FLabel top] ++ b ++ [FLabel cont, FJumpIf (lx e) True top, FLabel exit], n1)
             While e   -> ([FLabel top, FJumpIf (lx e) False exit] ++ b ++ [FLabel cont, FJump top, FLabel exit], n1)
             For i e u -> ([FStmt (ls i), FLabel top, FJumpIf (lx e) False exit] ++ b
                           ++ [FLabel cont, FStmt (ls u), FJump top, FLabel exit], n1)
      CSwitchS (T.SomeExpr e) arms ->
        let exit = LGen n
            lbls = [ LGen (n + 1 + k) | k <- [0 .. length arms - 1] ]
            (bodies, n1) = foldl (\(acc, k) (l, (_, body)) ->
                                    let (f, k') = goList (Just exit, snd brk) body k in (acc ++ [FLabel l] ++ f, k'))
                                 ([], n + 1 + length arms) (zip lbls arms)
            table = [ (i, l) | (l, (is, _)) <- zip lbls arms, i <- is ] ++ [(Default, exit)]
        in ([FTable (lx e) table] ++ bodies ++ [FLabel exit], n1)

-- | Run structured C. Falling off the end returns no value. A call means
-- what the printer makes of it: it assigns its results ('Call''s last
-- field), and every other register keeps its value. A register the call
-- destroys and the code reads is then a value the machine does not have
-- (no result in the reference run) or a result the call must name.
runC :: Cfg -> Int -> [C] -> St -> Outcome
runC cfg fuel0 cs st0 = go fuel0 0 st0 []
  where
    asPrinted s = case s of
      Call _ _ _ res -> cfg { cfgResults = res, cfgClobber = const [] }
      _              -> cfg
    code = flatten cs
    n = length code
    arr = M.fromList (zip [0 ..] code)
    labels = M.fromList [ (l, i) | (i, FLabel l) <- zip [0 :: Int ..] code ]
    jump fuel l st evs = case M.lookup l labels of
      Just i  -> go (fuel - 1) i st evs
      Nothing -> Undefined ("no label " ++ show l)
    go fuel pc st evs
      | fuel <= 0 = OutOfFuel
      | pc >= n   = Done st evs []
      | otherwise = case arr M.! pc of
          FStmt s -> case execStmt (asPrinted s) st s of
            Left err -> Undefined err
            Right (st', e) -> go fuel (pc + 1) st' (evs ++ e)
          FLabel _ -> go fuel (pc + 1) st evs
          FJump l  -> jump fuel l st evs
          FJumpIf e want l -> case evalE st e of
            Nothing -> Undefined "condition"
            Just v | (v /= 0) == want -> jump fuel l st evs
                   | otherwise        -> go fuel (pc + 1) st evs
          FRet es -> maybe (Undefined "return value") (Done st evs) (mapM (evalE st) es)
          FRetCall s@(Call _ _ _ res) -> case execStmt (asPrinted s) st s of
            Left err -> Undefined err
            Right (st', e) -> maybe (Undefined "return value") (Done st' (evs ++ e))
                                    (mapM (evalE st' . RegE) (take 1 res))
          FRetCall _ -> Undefined "return of a non-call"
          FBad why -> Undefined why
          FTable e ls -> case evalE st e of
            Just i | l : _ <- [ l | (k, l) <- ls, k == Is i ] ++ [ l | (Default, l) <- ls ] -> jump fuel l st evs
            _ -> Undefined "switch index"
