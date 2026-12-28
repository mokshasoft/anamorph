module Anamorph.Flow.Frame.Slots.Room where

import           Anamorph.Flow.FixCall (isSlot)
import qualified Anamorph.Flow.Frame.Slots as S (callTargets, depthOf, lookupFn, progKeys)
import           Anamorph.Flow.Frame.Slots.Types (FrameIO(fiStk), ProgFn)
import           Anamorph.Flow.Model (entriesOf)
import           Anamorph.IR.EvalI (bitsI)
import           Anamorph.IR.Expr (Expr, Reg(regName, regW))
import           Anamorph.IR.Stmt
  ( Block(bStmts)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  )
import           Data.Maybe (isJust)

lookupS :: String -> [(String, Integer)] -> Maybe Integer
lookupS _ [] = Nothing
lookupS n ((m, w) : ts)
  = if (Prelude.==) m n then Just w else lookupS n ts

tabOf ::
      [(Integer, [(String, Integer)])] -> Integer -> [(String, Integer)]
tabOf [] _ = []
tabOf ((h, t) : ts) g = if (Prelude.==) h g then t else tabOf ts g

slotOk :: [(String, Integer)] -> Reg -> Bool
slotOk tab r
  = not (isSlot (regName r)) ||
      maybe False (\ x -> (==) x (bitsI (regW r)))
        (lookupS (regName r) tab)

frameTab :: [Reg] -> [[Block]] -> [(String, Integer)]
frameTab machs vs
  = map (\ r -> (regName r, bitsI (regW r)))
      (filter (\ r -> isSlot (regName r)) (entriesOf machs vs))

slotsAt :: [(String, Integer)] -> [Reg] -> [[Block]] -> Bool
slotsAt tab machs vs = all (slotOk tab) (entriesOf machs vs)

machsNS :: [Reg] -> Bool
machsNS machs = all (\ r -> not (isSlot (regName r))) machs

isC1Of :: Integer -> Bool -> [ProgFn] -> Integer -> Bool
isC1Of u down fs g
  = maybe False (\ p -> isJust (snd p)) (S.lookupFn u down g fs)

roomIn :: [(String, Integer)] -> Reg -> Bool
roomIn tab r
  = maybe True ((<=) (bitsI (regW r))) (lookupS (regName r) tab)

tabRoom ::
        Integer ->
          Bool ->
            [ProgFn] ->
              Expr -> [(Integer, Reg)] -> (Integer, [(String, Integer)]) -> Bool
tabRoom u down fs t crs gt
  = isC1Of u down fs (fst gt) &&
      not (elem (fst gt) (S.callTargets u down (S.progKeys u down fs) t))
      || all (\ cr -> roomIn (snd gt) (snd cr)) crs

stmtRoom ::
         Integer ->
           Bool ->
             [(Integer, [(String, Integer)])] ->
               [ProgFn] -> FrameIO -> Stmt -> Bool
stmtRoom u down ts fs so (Call t c xs _)
  = maybe True
      (\ kd ->
         all (\ cr -> isSlot (regName (snd cr))) (fiStk so t c kd) &&
           all (tabRoom u down fs t (fiStk so t c kd)) ts)
      (S.depthOf u down xs)
stmtRoom _ _ _ _ _ (Assign _ _) = True
stmtRoom _ _ _ _ _ (Store _ _) = True
stmtRoom _ _ _ _ _ (IfGoto _ _) = True
stmtRoom _ _ _ _ _ (Switch _ _) = True
stmtRoom _ _ _ _ _ Ret = True
stmtRoom _ _ _ _ _ (Goto _) = True
stmtRoom _ _ _ _ _ (Intrinsic _) = True
stmtRoom _ _ _ _ _ (Comment _) = True
stmtRoom _ _ _ _ _ (Todo _ _) = True

fnRoom ::
       Integer ->
         Bool ->
           [(Integer, [(String, Integer)])] -> [ProgFn] -> ProgFn -> Bool
fnRoom u down ts fs f
  = maybe True
      (\ gso ->
         all (\ b -> all (stmtRoom u down ts fs (snd gso)) (bStmts b))
           (fst (snd f)))
      (snd (snd f))

progRoomOk ::
           Integer ->
             Bool -> [(Integer, [(String, Integer)])] -> [ProgFn] -> Bool
progRoomOk u down ts fs = all (fnRoom u down ts fs) fs

