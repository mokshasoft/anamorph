-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The meaning of structured C, on the state of "Disasm.IR.Eval": what
-- the structurer's output must do to be the blocks it was made from.
--
-- The tree runs step by step on the positions of the formal model's C
-- (formal/Anamorph/C/Run.agda, extracted; its steps proved to be those of
-- Anamorph.C.Sem): gotos into and out of nested statements, loops,
-- switches and breaks as C2 has them. Each statement and value is
-- "Disasm.IR.Eval"'s, as the printer lowers it.
module Disasm.Decompile.RunC
  ( runC
  ) where

import qualified Anamorph.C.Cont as K (Cont(Kstop), Pos(At))
import qualified Anamorph.C.Run as K
import qualified Anamorph.IR.Expr as U
import qualified Anamorph.IR.Simplify as U (Fuel(Done, More))
import qualified Anamorph.IR.Stmt as U
import           Disasm.Decompile.Bridge (argB, exprB, stmtB)
import           Disasm.Decompile.Checked (treeU)
import           Disasm.Decompile.Structure (C)
import           Disasm.IR (Stmt(Call, Set))
import           Disasm.IR.Eval
  ( Cfg(cfgClobber, cfgResults)
  , Event
  , Outcome(Done, OutOfFuel, Undefined)
  , St
  , evalE
  , execStmt
  )
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T

-- | Run structured C, a step of the formal model's for each fuel. Falling
-- off the end returns no value. A call means what the printer makes of
-- it: it assigns its results ('Call''s last field), and every other
-- register keeps its value. A register the call destroys and the code
-- reads is then a value the machine does not have (no result in the
-- reference run) or a result the call must name.
runC :: Cfg -> Int -> [C] -> St -> Outcome
runC cfg fuel0 cs st0 = case K.runK (fuel fuel0) body exe val (K.At body K.Kstop) st0 of
  K.ERet xs st evs -> maybe (Undefined "return value") (Done st evs) (mapM (evalE st . retVal) xs)
  K.EEnd st evs    -> Done st evs []
  K.EOut l _ _     -> Undefined ("no label " ++ show l)
  K.EBad why       -> Undefined why
  K.EFuel          -> OutOfFuel
  where
    body = map treeU cs
    fuel :: Int -> U.Fuel
    fuel n = if n <= 0 then U.Done else U.More (fuel (n - 1))
    asPrinted s = case s of
      Call _ _ _ res -> cfg { cfgResults = res, cfgClobber = const [] }
      _              -> cfg
    exe :: U.Stmt -> St -> Either String (St, [Event])
    exe u st = let s = Lo.lowerStmt (stmtB u) in execStmt (asPrinted s) st s
    val :: U.Expr -> St -> Maybe Integer
    val u st = case exprB u of T.SomeExpr e -> evalE st (Lo.exact e)
    -- a returned value: the register's, as the printer assigns it
    retVal a = case argB a of
      T.Arg r e -> case Lo.lowerStmt (T.Set r e) of
        Set _ v -> v
        _       -> Lo.exact e
