module Anamorph.C.Cont where

import           Anamorph.C.Tree
  ( Cond(After, Both, OneOf, Test)
  , CTree
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CStmt,
          CSwitch, CSwitchS )
  , Label(Default, Is)
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Anamorph.IR.Expr (Expr(RegE))
import           Anamorph.IR.Stmt (Arg(MkArg), Res(resReg, resVar))

data Cont = Kstop
          | Kseq [CTree] Cont
          | Kloop LoopKind [CTree] Cont
          | Kswitch Cont

firstJ :: Maybe a -> Maybe a -> Maybe a
firstJ (Just x) _ = Just x
firstJ Nothing m = m

armsK :: [([Label], [CTree])] -> Cont -> Cont
armsK [] k = k
armsK ((_, b) : arms) k = Kseq b (armsK arms k)

findLabel :: Integer -> [CTree] -> Cont -> Maybe ([CTree], Cont)
findLabel _ [] _ = Nothing
findLabel l (CLabel m : ss) k
  = if (Prelude.==) m l then Just (ss, k) else findLabel l ss k
findLabel l (CIf _ a b : ss) k
  = firstJ (findLabel l a (Kseq ss k))
      (firstJ (findLabel l b (Kseq ss k)) (findLabel l ss k))
findLabel l (CLoop lk body : ss) k
  = firstJ (findLabel l body (Kloop lk body (Kseq ss k)))
      (findLabel l ss k)
findLabel l (CSwitchS _ arms : ss) k
  = firstJ (findArms l arms (Kswitch (Kseq ss k))) (findLabel l ss k)
findLabel l (CStmt _ : ss) k = findLabel l ss k
findLabel l (CGoto _ : ss) k = findLabel l ss k
findLabel l (CIfGoto _ _ : ss) k = findLabel l ss k
findLabel l (CBreak : ss) k = findLabel l ss k
findLabel l (CIfBreak _ : ss) k = findLabel l ss k
findLabel l (CContinue : ss) k = findLabel l ss k
findLabel l (CRet _ : ss) k = findLabel l ss k
findLabel l (CSwitch _ _ : ss) k = findLabel l ss k
findLabel l (CRetCall _ : ss) k = findLabel l ss k

findArms ::
         Integer -> [([Label], [CTree])] -> Cont -> Maybe ([CTree], Cont)
findArms _ [] _ = Nothing
findArms l ((_, b) : arms) k
  = firstJ (findLabel l b (armsK arms k)) (findArms l arms k)

breakK :: Cont -> Maybe Cont
breakK Kstop = Nothing
breakK (Kseq _ k) = breakK k
breakK (Kloop _ _ k) = Just k
breakK (Kswitch k) = Just k

contK :: Cont -> Maybe Cont
contK Kstop = Nothing
contK (Kseq _ k) = contK k
contK (Kloop lk b k) = Just (Kloop lk b k)
contK (Kswitch k) = contK k

isLabel :: Integer -> Label -> Bool
isLabel v (Is w) = (Prelude.==) w v
isLabel _ Default = False

isDefault :: Label -> Bool
isDefault (Is _) = False
isDefault Default = True

pickBy ::
       ([Label] -> Bool) ->
         [([Label], [CTree])] -> Maybe ([CTree], [([Label], [CTree])])
pickBy _ [] = Nothing
pickBy p ((ls, b) : arms)
  = if p ls then Just (b, arms) else pickBy p arms

pickArm ::
        Integer ->
          [([Label], [CTree])] -> Maybe ([CTree], [([Label], [CTree])])
pickArm v arms
  = firstJ (pickBy (any (isLabel v)) arms)
      (pickBy (any isDefault) arms)

retArgs :: [Res] -> [Arg]
retArgs rs = map (\ r -> MkArg (resReg r) (RegE (resVar r))) rs

data Pos = At [CTree] Cont
         | Cnd Cond Pos Pos

next :: [CTree] -> Pos -> Maybe Pos
next _ (At [] Kstop) = Nothing
next _ (At [] (Kseq ss k)) = Just (At ss k)
next _ (At [] (Kswitch k)) = Just (At [] k)
next _ (At [] (Kloop (DoWhile c) b k))
  = Just (Cnd c (At b (Kloop (DoWhile c) b k)) (At [] k))
next _ (At [] (Kloop Forever b k))
  = Just (At b (Kloop Forever b k))
next _ (At [] (Kloop (While c) b k))
  = Just (Cnd c (At b (Kloop (While c) b k)) (At [] k))
next _ (At [] (Kloop (For _ _ _) _ _)) = Nothing
next _ (At (CStmt _ : _) _) = Nothing
next _ (At (CIf c a b : ss) k)
  = Just (Cnd c (At a (Kseq ss k)) (At b (Kseq ss k)))
next _ (At (CLoop (DoWhile c) b : ss) k)
  = Just (At b (Kloop (DoWhile c) b (Kseq ss k)))
next _ (At (CLoop Forever b : ss) k)
  = Just (At b (Kloop Forever b (Kseq ss k)))
next _ (At (CLoop (While c) b : ss) k)
  = Just
      (Cnd c (At b (Kloop (While c) b (Kseq ss k))) (At [] (Kseq ss k)))
next _ (At (CLoop (For _ _ _) _ : _) _) = Nothing
next body (At (CGoto l : _) _)
  = fmap (\ p -> At (fst p) (snd p)) (findLabel l body Kstop)
next _ (At (CIfGoto c l : ss) k)
  = Just (Cnd c (At [CGoto l] k) (At ss k))
next _ (At (CBreak : _) k) = fmap (At []) (breakK k)
next _ (At (CIfBreak c : ss) k)
  = Just (Cnd c (At [CBreak] k) (At ss k))
next _ (At (CContinue : _) k) = fmap (At []) (contK k)
next _ (At (CLabel _ : ss) k) = Just (At ss k)
next _ (At (CRet _ : _) _) = Nothing
next _ (At (CSwitch _ _ : _) _) = Nothing
next _ (At (CRetCall _ : _) _) = Nothing
next _ (At (CSwitchS _ _ : _) _) = Nothing
next _ (Cnd (Test _) _ _) = Nothing
next _ (Cnd (After _ _) _ _) = Nothing
next _ (Cnd (Both a d) t f) = Just (Cnd a (Cnd d t f) f)
next _ (Cnd (OneOf a d) t f) = Just (Cnd a t (Cnd d t f))

