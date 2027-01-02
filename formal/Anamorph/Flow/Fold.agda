-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Folding a temporary into its only use: Flow.hs's
-- foldTemps, ported close to it and compiled. @r = e; ...; x = f(r)@ becomes
-- @x = f(e)@ where r is read there once and is dead after. What the proof
-- (Fold/Sim) needs and the Haskell did not check is checked here too:
--
--  * The blocks are dse's of the liveness, which is checked to be a
--    solution (else nothing is folded): no write left in them is dead, so a
--    statement after a fold reads nothing the fold left unwritten.
--  * After the use, r is dead where every register overlapping it is
--    decided again: written wholly, or made of parts that are (the C28x's
--    ACC of AL and AH), not where r alone is written.
--  * No fold into a call of a helper with its own convention (it reads any
--    register), nor across one; nor where a call reads what overlaps r
--    through the slots of its stack arguments.
--  * The only register overlapping r that the use reads is r, at r's width.
module Anamorph.Flow.Fold where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Flow.Prop using (substWith; hasMem; mapTerm; mapStmtE; regsOf; lengthI)
open import Anamorph.Prim.Names

-- What folding asks of the register model, with the liveness's.
record FoldCfg : Set where
  no-eta-equality
  constructor MkFoldCfg
  field
    fcLive    : LiveCfg
    fcVirtual : String → Bool                     -- ^ rmVirtual
    fcInOrder : Expr → List (List Expr) → Bool    -- ^ inOrder: memory read in the machine's order
open FoldCfg public
{-# COMPILE AGDA2HS FoldCfg #-}

ovs : FoldCfg → String → List String
ovs fc n = lcOverlaps (fcLive fc) n
{-# COMPILE AGDA2HS ovs #-}

-- Does one of the names overlap rn?
hitsOv : FoldCfg → String → List String → Bool
hitsOv fc rn ns = any (λ n → elem n (ovs fc rn)) ns
{-# COMPILE AGDA2HS hitsOv #-}

readsR : FoldCfg → String → Stmt → Bool
readsR fc rn s = hitsOv fc rn (stmtNames s)
{-# COMPILE AGDA2HS readsR #-}

-- Of the names, those overlapping rn are rn.
onlyR : FoldCfg → String → List String → Bool
onlyR fc rn ns = all (λ n → not (elem n (ovs fc rn)) || n == rn) ns
{-# COMPILE AGDA2HS onlyR #-}

-- Every read of rn is at r's width.
widthsAt : Reg → List Expr → Bool
widthsAt r xs = all (λ q → not (regName q == regName r) || eqW (regW q) (regW r)) (concatMap regsOf xs)
{-# COMPILE AGDA2HS widthsAt #-}

-- ---------------------------------------------------------------------------
-- Substituted, simplified, and the reads of e first

substReg : Reg → Expr → Expr → Expr
substReg r e = substWith (λ x → if regName x == regName r && eqW (regW x) (regW r) then Just e else Nothing)
{-# COMPILE AGDA2HS substReg #-}

-- The addresses of the loads inside.
loadsOf : Expr → List Expr
loadsOf (Const _ _)   = []
loadsOf (RegE _)      = []
loadsOf (MemE _ a)    = a ∷ loadsOf a
loadsOf (Bin _ a b)   = loadsOf a ++ loadsOf b
loadsOf (Shift _ a b) = loadsOf a ++ loadsOf b
loadsOf (Rel _ a b)   = loadsOf a ++ loadsOf b
loadsOf (Logic _ a b) = loadsOf a ++ loadsOf b
loadsOf (Not a)       = loadsOf a
loadsOf (Un _ a)      = loadsOf a
loadsOf (ZExt _ a)    = loadsOf a
loadsOf (SExt _ a)    = loadsOf a
loadsOf (Trunc _ a)   = loadsOf a
loadsOf (Sel c a b)   = loadsOf c ++ loadsOf a ++ loadsOf b
loadsOf (Unk _ _)     = []
{-# COMPILE AGDA2HS loadsOf #-}

sharesLoad : Expr → Expr → Bool
sharesLoad e x = any (λ a → any (λ b → eqE a b) (loadsOf x)) (loadsOf e)
{-# COMPILE AGDA2HS sharesLoad #-}

commOp : BinOp → Bool
commOp Add    = True
commOp Sub    = False
commOp Mul    = True
commOp And    = True
commOp Or     = True
commOp Xor    = True
commOp UDiv   = False
commOp UMod   = False
commOp SDiv   = False
commOp SMod   = False
commOp UMulHi = False
commOp SMulHi = False
commOp (Fp _) = False
{-# COMPILE AGDA2HS commOp #-}

swapB : Expr → BinOp → Expr → Expr → Expr
swapB e o a b =
  if commOp o && hasMem a && not (sharesLoad e a) && sharesLoad e b && eqW (widthOf a) (widthOf b)
  then Bin o b a else Bin o a b
{-# COMPILE AGDA2HS swapB #-}

-- Flow.hs's firstRead: the operand with the reads of e first, where the
-- order makes no difference to the value.
firstRead : Expr → Expr → Expr
firstRead _ (Const w k)   = Const w k
firstRead _ (RegE r)      = RegE r
firstRead e (MemE w a)    = MemE w (firstRead e a)
firstRead e (Bin o a b)   = swapB e o (firstRead e a) (firstRead e b)
firstRead e (Shift o a b) = Shift o (firstRead e a) (firstRead e b)
firstRead e (Rel o a b)   = Rel o (firstRead e a) (firstRead e b)
firstRead e (Logic o a b) = Logic o (firstRead e a) (firstRead e b)
firstRead e (Not a)       = Not (firstRead e a)
firstRead e (Un o a)      = Un o (firstRead e a)
firstRead e (ZExt w a)    = ZExt w (firstRead e a)
firstRead e (SExt w a)    = SExt w (firstRead e a)
firstRead e (Trunc w a)   = Trunc w (firstRead e a)
firstRead e (Sel c a b)   = Sel (firstRead e c) (firstRead e a) (firstRead e b)
firstRead _ (Unk w t)     = Unk w t
{-# COMPILE AGDA2HS firstRead #-}

subF : FoldCfg → Reg → Expr → Expr → Expr
subF fc r e x =
  if hasMem e then firstRead e (simplifyT (lcMachine (fcLive fc)) (substReg r e x))
  else simplifyT (lcMachine (fcLive fc)) (substReg r e x)
{-# COMPILE AGDA2HS subF #-}

-- ---------------------------------------------------------------------------
-- Between the write and the use

-- Writes nothing e reads nor r, and keeps the loads in order.
okMid : FoldCfg → Reg → Expr → Stmt → Bool
okMid fc r e (Assign w e2) =
  not (any (λ n → elem n (ovs fc (regName w))) (regName r ∷ namesE e))
  && not (any (λ n → elem n (ovs fc (regName w))) (concatMap (ovs fc) (namesE e)))
  && not (hasMem e && hasMem e2)
okMid _  _ e (Store _ _)      = not (hasMem e)
okMid _  _ _ (Comment _)      = True
okMid _  _ _ Ret              = False
okMid _  _ _ (Call _ _ _ _)   = False
okMid _  _ _ (Goto _)         = False
okMid _  _ _ (IfGoto _ _)     = False
okMid _  _ _ (Switch _ _)     = False
okMid _  _ _ (Intrinsic _)    = False
okMid _  _ _ (Todo _ _)       = False
{-# COMPILE AGDA2HS okMid #-}

-- ---------------------------------------------------------------------------
-- After the use: r dead

-- A part of every register overlapping rn is decided by writing w: it is
-- one of w's parts, or made of parts that are, or that rn does not overlap.
splitBack : FoldCfg → String → Reg → String → Bool
splitBack fc rn w n =
  not (null (lcSplit (fcLive fc) n))
  && all (λ p → elem p (lcParts (fcLive fc) (regName w)) || not (elem p (ovs fc rn))) (lcSplit (fcLive fc) n)
{-# COMPILE AGDA2HS splitBack #-}

fullW : FoldCfg → String → Reg → Bool
fullW fc rn w =
  elem rn (lcParts (fcLive fc) (regName w))
  && all (λ n → elem n (lcParts (fcLive fc) (regName w)) || splitBack fc rn w n) (ovs fc rn)
{-# COMPILE AGDA2HS fullW #-}

-- A call by the convention changes every register overlapping rn.
killsAll : FoldCfg → String → Conv → Bool
killsAll fc rn c =
  elem rn (lcClobbers (fcLive fc) c)
  && all (λ n → any (λ k → elem n (lcParts (fcLive fc) k)) (lcClobbers (fcLive fc) c)) (ovs fc rn)
{-# COMPILE AGDA2HS killsAll #-}

mutual
  walkDead : FoldCfg → NameSet → String → List Stmt → Term → Bool
  walkDead fc out rn []         t = not (hitsOv fc rn (termNames t)) && not (anyLive out (ovs fc rn))
  walkDead fc out rn (s ∷ more) t = stepDead fc out rn s more t

  stepDead : FoldCfg → NameSet → String → Stmt → List Stmt → Term → Bool
  stepDead fc out rn (Assign w e) more t =
    if hitsOv fc rn (namesE e) then False
    else if fullW fc rn w then True
    else walkDead fc out rn more t
  stepDead fc out rn (Call g (Std ks) args was) more t =
    if readsR fc rn (Call g (Std ks) args was) || anyLive (callExtra (fcLive fc) g args) (ovs fc rn) then False
    else if killsAll fc rn (Std ks) then True
    else walkDead fc out rn more t
  stepDead _  _   _  (Call _ (Own _) _ _) _ _ = False
  stepDead _  _   _  (Todo _ _) _ _ = False
  stepDead fc out rn (Store a e) more t =
    if readsR fc rn (Store a e) then False else walkDead fc out rn more t
  stepDead fc out rn (Comment _) more t = walkDead fc out rn more t
  stepDead fc out rn (Intrinsic _) more t = walkDead fc out rn more t
  stepDead fc out rn Ret more t = walkDead fc out rn more t
  stepDead fc out rn (Goto _) more t = walkDead fc out rn more t
  stepDead fc out rn (IfGoto c g) more t =
    if readsR fc rn (IfGoto c g) then False else walkDead fc out rn more t
  stepDead fc out rn (Switch e ts) more t =
    if readsR fc rn (Switch e ts) then False else walkDead fc out rn more t
{-# COMPILE AGDA2HS walkDead #-}
{-# COMPILE AGDA2HS stepDead #-}

-- r is dead after the use u (then more, then the end).
deadAfter : FoldCfg → NameSet → String → Stmt → List Stmt → Term → Bool
deadAfter fc out rn (Assign w _) more t = if fullW fc rn w then True else walkDead fc out rn more t
deadAfter fc out rn (Store _ _) more t = walkDead fc out rn more t
deadAfter fc out rn (Call _ _ _ _) more t = walkDead fc out rn more t
deadAfter _  _   _  Ret _ _ = False
deadAfter _  _   _  (Goto _) _ _ = False
deadAfter _  _   _  (IfGoto _ _) _ _ = False
deadAfter _  _   _  (Switch _ _) _ _ = False
deadAfter _  _   _  (Intrinsic _) _ _ = False
deadAfter _  _   _  (Comment _) _ _ = False
deadAfter _  _   _  (Todo _ _) _ _ = False
{-# COMPILE AGDA2HS deadAfter #-}

-- ---------------------------------------------------------------------------
-- The use

-- Read once (Flow.hs), and only r of what overlaps it, at its width.
readOnce : FoldCfg → Reg → List String → Bool
readOnce fc r ns =
  lengthI (filter (λ n → elem n (ovs fc (regName r))) ns) == 1 && elem (regName r) ns
  && elem (regName r) (ovs fc (regName r)) && onlyR fc (regName r) ns
{-# COMPILE AGDA2HS readOnce #-}

-- What a call that is the use asks: no helper with its own convention, and
-- the slots of its stack arguments (by the target folded) overlap no r.
callUse : FoldCfg → Reg → Expr → Stmt → Bool
callUse fc r e (Call g (Std _) args _) = not (anyLive (callExtra (fcLive fc) (subF fc r e g) args) (ovs fc (regName r)))
callUse _  _ _ (Call _ (Own _) _ _) = False
callUse _  _ _ (Assign _ _)  = True
callUse _  _ _ (Store _ _)   = True
callUse _  _ _ Ret           = True
callUse _  _ _ (Goto _)      = True
callUse _  _ _ (IfGoto _ _)  = True
callUse _  _ _ (Switch _ _)  = True
callUse _  _ _ (Intrinsic _) = True
callUse _  _ _ (Comment _)   = True
callUse _  _ _ (Todo _ _)    = True
{-# COMPILE AGDA2HS callUse #-}

useOK : FoldCfg → Reg → Expr → Stmt → Bool
useOK fc r e u = readOnce fc r (stmtNames u) && widthsAt r (stmtExprs u) && callUse fc r e u
{-# COMPILE AGDA2HS useOK #-}

termOK : FoldCfg → Reg → Term → Bool
termOK fc r t =
  lengthI (filter (λ n → n == regName r) (termNames t)) == 1
  && not (any (λ x → not (x == regName r) && elem x (ovs fc (regName r))) (termNames t))
  && elem (regName r) (ovs fc (regName r)) && onlyR fc (regName r) (termNames t)
  && widthsAt r (termExprs t)
{-# COMPILE AGDA2HS termOK #-}

single : Expr → List Expr
single x = x ∷ []
{-# COMPILE AGDA2HS single #-}

afterFold : FoldCfg → NameSet → Reg → Expr → List Stmt → List Stmt → Term → Maybe (List Stmt × Term)
afterFold fc out r e between (u ∷ rest) t =
  if useOK fc r e u && deadAfter fc out (regName r) u rest t
     && fcInOrder fc e (map single (stmtExprs (mapStmtE (subF fc r e) u)))
  then Just (between ++ (mapStmtE (subF fc r e) u ∷ rest) , t)
  else Nothing
afterFold fc out r e between [] t =
  if termOK fc r t && not (anyLive out (ovs fc (regName r)))
     && fcInOrder fc e (map single (termExprs (mapTerm (subF fc r e) t)))
  then Just (between , mapTerm (subF fc r e) t)
  else Nothing
{-# COMPILE AGDA2HS afterFold #-}

consFst : Stmt → List Stmt × List Stmt → List Stmt × List Stmt
consFst x (xs , ys) = (x ∷ xs , ys)
{-# COMPILE AGDA2HS consFst #-}

-- The statements up to the first that p holds of, and from it.
cutAt : (Stmt → Bool) → List Stmt → List Stmt × List Stmt
cutAt _ []       = ([] , [])
cutAt p (s ∷ ss) = if p s then ([] , s ∷ ss) else consFst s (cutAt p ss)
{-# COMPILE AGDA2HS cutAt #-}

foldCut : FoldCfg → NameSet → Reg → Expr → List Stmt × List Stmt → Term → Maybe (List Stmt × Term)
foldCut fc out r e (between , after) t =
  if all (okMid fc r e) between then afterFold fc out r e between after t else Nothing
{-# COMPILE AGDA2HS foldCut #-}

tryFold : FoldCfg → NameSet → Reg → Expr → List Stmt → Term → Maybe (List Stmt × Term)
tryFold fc out r e rest t = foldCut fc out r e (cutAt (readsR fc (regName r)) rest) t
{-# COMPILE AGDA2HS tryFold #-}

-- ---------------------------------------------------------------------------
-- A block, its statements in order

consS : Stmt → List Stmt × Term → List Stmt × Term
consS s (ss , t) = (s ∷ ss , t)
{-# COMPILE AGDA2HS consS #-}

mutual
  goF : FoldCfg → NameSet → Fuel → List Stmt → Term → List Stmt × Term
  goF _  _   Done     ss         t = (ss , t)
  goF _  _   (More _) []         t = ([] , t)
  goF fc out (More n) (s ∷ rest) t = goS fc out n s rest t

  goS : FoldCfg → NameSet → Fuel → Stmt → List Stmt → Term → List Stmt × Term
  goS fc out n (Assign r e) rest t =
    if fcVirtual fc (regName r) then consS (Assign r e) (goF fc out n rest t)
    else goTry fc out n (Assign r e) rest t (tryFold fc out r e rest t)
  goS fc out n (Store a e) rest t = consS (Store a e) (goF fc out n rest t)
  goS fc out n Ret rest t = consS Ret (goF fc out n rest t)
  goS fc out n (Call g c args was) rest t = consS (Call g c args was) (goF fc out n rest t)
  goS fc out n (Goto g) rest t = consS (Goto g) (goF fc out n rest t)
  goS fc out n (IfGoto c g) rest t = consS (IfGoto c g) (goF fc out n rest t)
  goS fc out n (Switch e ts) rest t = consS (Switch e ts) (goF fc out n rest t)
  goS fc out n (Intrinsic x) rest t = consS (Intrinsic x) (goF fc out n rest t)
  goS fc out n (Comment x) rest t = consS (Comment x) (goF fc out n rest t)
  goS fc out n (Todo x rd) rest t = consS (Todo x rd) (goF fc out n rest t)

  goTry : FoldCfg → NameSet → Fuel → Stmt → List Stmt → Term → Maybe (List Stmt × Term) → List Stmt × Term
  goTry fc out n s rest t Nothing            = consS s (goF fc out n rest t)
  goTry fc out n _ _    _ (Just (ss , t2))   = goF fc out n ss t2
{-# COMPILE AGDA2HS goF #-}
{-# COMPILE AGDA2HS goS #-}
{-# COMPILE AGDA2HS goTry #-}

-- What the end of a block needs, the end's own reads apart (Flow.hs: a
-- return keeps what it keeps, the values it returns are its reads).
outFor : LiveCfg → AddrMap Block → AddrMap NameSet → Term → NameSet
outFor cfg _   _      (TRet _)       = lcAtRet cfg []
outFor cfg _   _      TEnd           = lcAll cfg
outFor cfg byA starts (TFall n)      = unionsN (map (succNeeds cfg byA starts) (succsOf (TFall n)))
outFor cfg byA starts (TGoto g)      = unionsN (map (succNeeds cfg byA starts) (succsOf (TGoto g)))
outFor cfg byA starts (TIf c g n)    = unionsN (map (succNeeds cfg byA starts) (succsOf (TIf c g n)))
outFor cfg byA starts (TSwitch e ts) = unionsN (map (succNeeds cfg byA starts) (succsOf (TSwitch e ts)))
{-# COMPILE AGDA2HS outFor #-}

mkBlock : Integer → List Stmt × Term → Block
mkBlock a (ss , t) = MkBlock a ss t
{-# COMPILE AGDA2HS mkBlock #-}

-- A block: dse's statements of it, folded.
foldBlock : FoldCfg → AddrMap Block → AddrMap NameSet → AddrMap NameSet → Block → Block
foldBlock fc byA starts lv b =
  mkBlock (bStart b)
    (goF fc (outFor (fcLive fc) byA starts (bTerm b)) (fuelL (bStmts (dseWith (fcLive fc) lv b)) (More Done))
         (bStmts (dseWith (fcLive fc) lv b)) (bTerm b))
{-# COMPILE AGDA2HS foldBlock #-}

foldWith : FoldCfg → List Block → AddrMap NameSet → List Block
foldWith fc bs lv =
  if validLive (fcLive fc) bs lv
  then map (foldBlock fc (byAddr bs) (startsOf (fcLive fc) lv bs) lv) bs
  else bs
{-# COMPILE AGDA2HS foldWith #-}

foldOnce : FoldCfg → List Block → List Block
foldOnce fc bs = foldWith fc bs (liveness (fcLive fc) bs)
{-# COMPILE AGDA2HS foldOnce #-}

countS : List Block → Integer
countS bs = sum (map (λ b → lengthI (bStmts b)) bs)
{-# COMPILE AGDA2HS countS #-}

-- Again while it folds: a fold can leave another temporary with one use.
mutual
  foldIter : FoldCfg → Fuel → List Block → List Block
  foldIter _  Done     bs = bs
  foldIter fc (More n) bs = foldNext fc n bs (foldOnce fc bs)

  foldNext : FoldCfg → Fuel → List Block → List Block → List Block
  foldNext fc n bs next = if countS next < countS bs then foldIter fc n next else next
{-# COMPILE AGDA2HS foldIter #-}
{-# COMPILE AGDA2HS foldNext #-}

foldTemps : FoldCfg → List Block → List Block
foldTemps fc bs = foldIter fc (fuelL (concatMap bStmts bs) (More Done)) bs
{-# COMPILE AGDA2HS foldTemps #-}
