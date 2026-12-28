module Anamorph.C.Run where

import           Anamorph.C.Cont
  ( Cont(Kloop, Kseq, Kstop, Kswitch)
  , Pos(At, Cnd)
  , armsK
  , findLabel
  , next
  , pickArm
  , retArgs
  )
import           Anamorph.C.Tree
  ( Cond(After, Both, OneOf, Test)
  , CTree
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetCall, CStmt,
          CSwitch, CSwitchS )
  , Label
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Anamorph.IR.Expr (Expr)
import           Anamorph.IR.Simplify (Fuel(Done, More))
import           Anamorph.IR.Stmt
  ( Arg
  , Cases
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , caseFor
  )

data Out s v = OGo Pos s [v]
             | ORet [Arg] s [v]
             | OEnd s
             | OOut Integer s
             | OBad String

afterX ::
       (s -> [v] -> Out s v) -> Either String (s, [v]) -> Out s v
afterX _ (Left w) = OBad w
afterX k (Right (σ, es)) = k σ es

testX :: Pos -> Pos -> s -> Maybe Integer -> Out s v
testX _ _ _ Nothing = OBad "condition"
testX t f σ (Just i)
  = if (Prelude.==) i 0 then OGo f σ [] else OGo t σ []

gotoX :: Integer -> Maybe ([CTree], Cont) -> s -> Out s v
gotoX l Nothing σ = OOut l σ
gotoX _ (Just (ss, k)) σ = OGo (At ss k) σ []

caseX :: [CTree] -> s -> Maybe Integer -> Out s v
caseX _ _ Nothing = OBad "switch index"
caseX body σ (Just a) = gotoX a (findLabel a body Kstop) σ

switchX :: [CTree] -> s -> Cases -> Maybe Integer -> Out s v
switchX _ _ _ Nothing = OBad "switch index"
switchX body σ cs (Just i) = caseX body σ (caseFor cs i)

armX ::
     [CTree] ->
       Cont -> s -> Maybe ([CTree], [([Label], [CTree])]) -> Out s v
armX ss k σ Nothing = OGo (At ss k) σ []
armX ss k σ (Just (b, later))
  = OGo (At b (armsK later (Kswitch (Kseq ss k)))) σ []

switchSX ::
         [CTree] ->
           Cont -> s -> [([Label], [CTree])] -> Maybe Integer -> Out s v
switchSX _ _ _ _ Nothing = OBad "switch index"
switchSX ss k σ arms (Just i) = armX ss k σ (pickArm i arms)

retCallX :: Stmt -> Either String (s, [v]) -> Out s v
retCallX (Call _ _ _ rs) (Right (σ, es)) = ORet (retArgs rs) σ es
retCallX (Call _ _ _ _) (Left w) = OBad w
retCallX (Assign _ _) _ = OBad "return of a non-call"
retCallX (Store _ _) _ = OBad "return of a non-call"
retCallX Ret _ = OBad "return of a non-call"
retCallX (Goto _) _ = OBad "return of a non-call"
retCallX (IfGoto _ _) _ = OBad "return of a non-call"
retCallX (Switch _ _) _ = OBad "return of a non-call"
retCallX (Intrinsic _) _ = OBad "return of a non-call"
retCallX (Comment _) _ = OBad "return of a non-call"
retCallX (Todo _ _) _ = OBad "return of a non-call"

stepAt ::
       [CTree] ->
         (Stmt -> s -> Either String (s, [v])) ->
           (Expr -> s -> Maybe Integer) -> Pos -> s -> Out s v
stepAt _ _ _ (At [] Kstop) σ = OEnd σ
stepAt _ _ _ (At [] (Kseq _ _)) _ = OBad "stuck"
stepAt _ _ _ (At [] (Kswitch _)) _ = OBad "stuck"
stepAt _ _ _ (At [] (Kloop (DoWhile _) _ _)) _ = OBad "stuck"
stepAt _ _ _ (At [] (Kloop Forever _ _)) _ = OBad "stuck"
stepAt _ _ _ (At [] (Kloop (While _) _ _)) _ = OBad "stuck"
stepAt _ exe _ (At [] (Kloop (For i c u) b k)) σ
  = afterX (OGo (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)))
      (exe u σ)
stepAt _ exe _ (At (CStmt x : ss) k) σ
  = afterX (OGo (At ss k)) (exe x σ)
stepAt _ _ _ (At (CIf _ _ _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CLoop (DoWhile _) _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CLoop Forever _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CLoop (While _) _ : _) _) _ = OBad "stuck"
stepAt _ exe _ (At (CLoop (For i c u) b : ss) k) σ
  = afterX
      (OGo
         (Cnd c (At b (Kloop (For i c u) b (Kseq ss k)))
            (At [] (Kseq ss k))))
      (exe i σ)
stepAt body _ _ (At (CGoto l : _) _) σ
  = gotoX l (findLabel l body Kstop) σ
stepAt _ _ _ (At (CIfGoto _ _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CBreak : _) _) _ = OBad "break outside a loop"
stepAt _ _ _ (At (CIfBreak _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CContinue : _) _) _
  = OBad "continue outside a loop"
stepAt _ _ _ (At (CLabel _ : _) _) _ = OBad "stuck"
stepAt _ _ _ (At (CRet xs : _) _) σ = ORet xs σ []
stepAt body _ val (At (CSwitch x cs : _) _) σ
  = switchX body σ cs (val x σ)
stepAt _ exe _ (At (CRetCall x : _) _) σ = retCallX x (exe x σ)
stepAt _ _ val (At (CSwitchS x arms : ss) k) σ
  = switchSX ss k σ arms (val x σ)
stepAt _ _ val (Cnd (Test x) t f) σ = testX t f σ (val x σ)
stepAt _ exe _ (Cnd (After x d) t f) σ
  = afterX (OGo (Cnd d t f)) (exe x σ)
stepAt _ _ _ (Cnd (Both _ _) _ _) _ = OBad "stuck"
stepAt _ _ _ (Cnd (OneOf _ _) _ _) _ = OBad "stuck"

stepOr ::
       [CTree] ->
         (Stmt -> s -> Either String (s, [v])) ->
           (Expr -> s -> Maybe Integer) -> Pos -> s -> Maybe Pos -> Out s v
stepOr _ _ _ _ σ (Just p2) = OGo p2 σ []
stepOr body exe val p σ Nothing = stepAt body exe val p σ

stepK ::
      [CTree] ->
        (Stmt -> s -> Either String (s, [v])) ->
          (Expr -> s -> Maybe Integer) -> Pos -> s -> Out s v
stepK body exe val p σ = stepOr body exe val p σ (next body p)

data Ends s v = ERet [Arg] s [v]
              | EEnd s [v]
              | EOut Integer s [v]
              | EBad String
              | EFuel

before :: [v] -> Ends s v -> Ends s v
before es (ERet xs σ evs) = ERet xs σ (es ++ evs)
before es (EEnd σ evs) = EEnd σ (es ++ evs)
before es (EOut l σ evs) = EOut l σ (es ++ evs)
before _ (EBad w) = EBad w
before _ EFuel = EFuel

runK ::
     Fuel ->
       [CTree] ->
         (Stmt -> s -> Either String (s, [v])) ->
           (Expr -> s -> Maybe Integer) -> Pos -> s -> Ends s v
runK Done _ _ _ _ _ = EFuel
runK (More n) body exe val p σ
  = runOut n body exe val (stepK body exe val p σ)

runOut ::
       Fuel ->
         [CTree] ->
           (Stmt -> s -> Either String (s, [v])) ->
             (Expr -> s -> Maybe Integer) -> Out s v -> Ends s v
runOut n body exe val (OGo p2 σ2 es)
  = before es (runK n body exe val p2 σ2)
runOut _ _ _ _ (ORet xs σ es) = ERet xs σ es
runOut _ _ _ _ (OEnd σ) = EEnd σ []
runOut _ _ _ _ (OOut l σ) = EOut l σ []
runOut _ _ _ _ (OBad w) = EBad w

