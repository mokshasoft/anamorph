module Anamorph.C.Check where

import           Anamorph.C.Cont
  ( Cont(Kloop, Kseq, Kstop, Kswitch)
  , Pos(At, Cnd)
  , armsK
  , findLabel
  , isDefault
  , next
  , pickArm
  , pickBy
  , retArgs
  )
import           Anamorph.C.Equal (eqArgs, eqCases, eqPos, eqStmt)
import           Anamorph.C.Tree
  ( Cond(After, Test)
  , CTree(CGoto, CLoop, CRet, CRetCall, CStmt, CSwitch, CSwitchS)
  , Label(Default, Is)
  , LoopKind(For)
  )
import           Anamorph.Flow.Live (byAddr)
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  )
import           Anamorph.IR.Simplify (Fuel(Done, More))
import           Anamorph.IR.Stmt
  ( Arg
  , Block(bStmts, bTerm)
  , Cases(MkCases)
  , Stmt(Call)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , caseFor
  , caseTargets
  )
import           Anamorph.Prim.Containers (AddrMap, lookupM)
import           Data.Maybe (isNothing)

type Tab = [(Integer, Pos)]

lookupT :: Integer -> Tab -> Maybe Pos
lookupT _ [] = Nothing
lookupT a ((b, p) : t)
  = if (Prelude.==) b a then Just p else lookupT a t

flipRel :: RelOp -> Maybe RelOp
flipRel Eq = Just Ne
flipRel Ne = Just Eq
flipRel Lt = Just Ge
flipRel Ge = Just Lt
flipRel Gt = Just Le
flipRel Le = Just Gt
flipRel ULt = Just UGe
flipRel UGe = Just ULt
flipRel UGt = Just ULe
flipRel ULe = Just UGt
flipRel (FpIs _) = Nothing

negT :: Expr -> Expr
negT (Rel o a b)
  = maybe (Not (Rel o a b)) (\ o2 -> Rel o2 a b) (flipRel o)
negT (Logic LAnd a b) = Logic LOr (negT a) (negT b)
negT (Logic LOr a b) = Logic LAnd (negT a) (negT b)
negT (Not a) = a
negT (Const w k) = Not (Const w k)
negT (RegE r) = Not (RegE r)
negT (MemE w a) = Not (MemE w a)
negT (Bin o a b) = Not (Bin o a b)
negT (Shift o a b) = Not (Shift o a b)
negT (Un o a) = Not (Un o a)
negT (ZExt w a) = Not (ZExt w a)
negT (SExt w a) = Not (SExt w a)
negT (Trunc w a) = Not (Trunc w a)
negT (Sel c a b) = Not (Sel c a b)
negT (Unk w x) = Not (Unk w x)

condNext :: Pos -> Maybe Pos
condNext (Cnd (Test (Logic LAnd a b)) t f)
  = Just (Cnd (Test a) (Cnd (Test b) t f) f)
condNext (Cnd (Test (Logic LOr a b)) t f)
  = Just (Cnd (Test a) t (Cnd (Test b) t f))
condNext (Cnd (Test (Not a)) t f) = Just (Cnd (Test a) f t)
condNext _ = Nothing

nextC :: [CTree] -> Pos -> Maybe Pos
nextC body p = maybe (condNext p) Just (next body p)

reachP :: Fuel -> [CTree] -> (Pos -> Bool) -> Pos -> Bool
reachP Done _ _ _ = False
reachP (More n) body ok p
  = ok p || maybe False (reachP n body ok) (nextC body p)

isOutT :: [CTree] -> Integer -> CTree -> Bool
isOutT body g (CGoto l)
  = (Prelude.==) l g && isNothing (findLabel l body Kstop)
isOutT _ _ _ = False

isOut :: [CTree] -> Integer -> Pos -> Bool
isOut body g (At (x : _) _) = isOutT body g x
isOut _ _ _ = False

isEnd :: Pos -> Bool
isEnd (At [] Kstop) = True
isEnd _ = False

isRetT :: [Arg] -> CTree -> Bool
isRetT xs (CRet ys) = eqArgs xs ys
isRetT _ _ = False

isRet :: [Arg] -> Pos -> Bool
isRet xs (At (x : _) _) = isRetT xs x
isRet _ _ = False

armPos ::
       [CTree] -> Cont -> Maybe ([CTree], [([Label], [CTree])]) -> Pos
armPos ss k Nothing = At ss k
armPos ss k (Just (b, later))
  = At b (armsK later (Kswitch (Kseq ss k)))

labelKey :: Label -> [Integer]
labelKey (Is v) = [v]
labelKey Default = []

labelKeys :: [Label] -> [Integer]
labelKeys [] = []
labelKeys (l : ls) = labelKey l ++ labelKeys ls

armKeys :: [([Label], [CTree])] -> [Integer]
armKeys [] = []
armKeys ((ls, _) : arms) = labelKeys ls ++ armKeys arms

keysOf :: [([Integer], Integer)] -> [Integer]
keysOf [] = []
keysOf ((ks, _) : arms) = ks ++ keysOf arms

caseKeys :: Cases -> [Integer]
caseKeys (MkCases arms _) = keysOf arms

caseOther :: Cases -> Maybe Integer
caseOther (MkCases _ other) = other

retEnds :: Fuel -> AddrMap Block -> Term -> Maybe [Arg]
retEnds _ _ (TRet xs) = Just xs
retEnds Done _ _ = Nothing
retEnds (More n) bm (TGoto g)
  = maybe Nothing
      (\ b ->
         if null (bStmts b) then retEnds n bm (bTerm b) else Nothing)
      (lookupM g bm)
retEnds (More n) bm (TFall g)
  = maybe Nothing
      (\ b ->
         if null (bStmts b) then retEnds n bm (bTerm b) else Nothing)
      (lookupM g bm)
retEnds (More n) bm (TIf _ g h)
  = if (Prelude.==) g h then
      maybe Nothing
        (\ b ->
           if null (bStmts b) then retEnds n bm (bTerm b) else Nothing)
        (lookupM g bm)
      else Nothing
retEnds _ _ _ = Nothing

retCallOk :: Fuel -> AddrMap Block -> Stmt -> Term -> Bool
retCallOk n bm (Call _ _ _ rs) t
  = maybe False (\ xs -> eqArgs xs (retArgs rs)) (retEnds n bm t)
retCallOk _ _ _ _ = False

tgtOk ::
      Fuel ->
        Fuel ->
          Fuel -> [CTree] -> AddrMap Block -> Tab -> Integer -> Pos -> Bool
tgtOk _ _ Done _ _ _ _ _ = False
tgtOk _ Done (More n) body bm tab g p
  = if isNothing (lookupM g bm) then reachP n body (isOut body g) p
      else maybe False (\ q -> reachP n body (eqPos q) p) (lookupT g tab)
tgtOk nn (More d) (More n) body bm tab g p
  = if isNothing (lookupM g bm) then reachP n body (isOut body g) p
      else
      maybe False (\ q -> reachP n body (eqPos q) p) (lookupT g tab) ||
        maybe False
          (\ b -> matchB nn d nn body bm tab p (bStmts b) (bTerm b))
          (lookupM g bm)

isTest ::
       Fuel ->
         Fuel ->
           Fuel ->
             [CTree] ->
               AddrMap Block -> Tab -> Expr -> Integer -> Integer -> Pos -> Bool
isTest nn d n body bm tab c g h (Cnd (Test x) t f)
  = eqE c x &&
      tgtOk nn d n body bm tab g t && tgtOk nn d n body bm tab h f
      ||
      eqE (negT c) x &&
        tgtOk nn d n body bm tab h t && tgtOk nn d n body bm tab g f
isTest _ _ _ _ _ _ _ _ _ _ = False

isSwitchT ::
          Fuel ->
            Fuel ->
              Fuel ->
                [CTree] -> AddrMap Block -> Tab -> Expr -> Cases -> CTree -> Bool
isSwitchT nn d n body bm tab e cs (CSwitch x ds)
  = eqE e x &&
      eqCases cs ds &&
        all (\ a -> tgtOk nn d n body bm tab a (At [CGoto a] Kstop))
          (caseTargets cs)
isSwitchT _ _ _ _ _ _ _ _ _ = False

isSwitch ::
         Fuel ->
           Fuel ->
             Fuel ->
               [CTree] -> AddrMap Block -> Tab -> Expr -> Cases -> Pos -> Bool
isSwitch nn d n body bm tab e cs (At (x : _) _)
  = isSwitchT nn d n body bm tab e cs x
isSwitch _ _ _ _ _ _ _ _ _ = False

isSwitchST ::
           Fuel ->
             Fuel ->
               Fuel ->
                 [CTree] ->
                   AddrMap Block ->
                     Tab -> Expr -> Cases -> [CTree] -> Cont -> CTree -> Bool
isSwitchST nn d n body bm tab e cs ss k (CSwitchS x arms)
  = eqE e x &&
      all
        (\ v ->
           maybe False
             (\ a -> tgtOk nn d n body bm tab a (armPos ss k (pickArm v arms)))
             (caseFor cs v))
        (caseKeys cs)
        &&
        maybe True
          (\ g ->
             all (\ v -> elem v (caseKeys cs)) (armKeys arms) &&
               tgtOk nn d n body bm tab g
                 (armPos ss k (pickBy (any isDefault) arms)))
          (caseOther cs)
isSwitchST _ _ _ _ _ _ _ _ _ _ _ = False

isSwitchS ::
          Fuel ->
            Fuel ->
              Fuel ->
                [CTree] -> AddrMap Block -> Tab -> Expr -> Cases -> Pos -> Bool
isSwitchS nn d n body bm tab e cs (At (x : ss) k)
  = isSwitchST nn d n body bm tab e cs ss k x
isSwitchS _ _ _ _ _ _ _ _ _ = False

matchT ::
       Fuel ->
         Fuel ->
           Fuel -> [CTree] -> AddrMap Block -> Tab -> Pos -> Term -> Bool
matchT nn d n body bm tab p (TGoto g)
  = tgtOk nn d n body bm tab g p
matchT nn d n body bm tab p (TFall g)
  = tgtOk nn d n body bm tab g p
matchT _ _ n body _ _ p TEnd = reachP n body isEnd p
matchT _ _ n body _ _ p (TRet xs) = reachP n body (isRet xs) p
matchT nn d n body bm tab p (TIf c g h)
  = reachP n body (isTest nn d n body bm tab c g h) p ||
      tgtOk nn d n body bm tab g p && tgtOk nn d n body bm tab h p
matchT nn d n body bm tab p (TSwitch e cs)
  = reachP n body
      (\ q ->
         isSwitch nn d n body bm tab e cs q ||
           isSwitchS nn d n body bm tab e cs q)
      p

matchB ::
       Fuel ->
         Fuel ->
           Fuel ->
             [CTree] -> AddrMap Block -> Tab -> Pos -> [Stmt] -> Term -> Bool
matchB _ _ Done _ _ _ _ _ _ = False
matchB nn d (More n) body bm tab p [] t
  = matchT nn d n body bm tab p t
matchB nn d (More n) body bm tab p (s : ss) t
  = stmtAt nn d n body bm tab p s ss t ||
      maybe False (\ p2 -> matchB nn d n body bm tab p2 (s : ss) t)
        (nextC body p)

stmtAt ::
       Fuel ->
         Fuel ->
           Fuel ->
             [CTree] ->
               AddrMap Block -> Tab -> Pos -> Stmt -> [Stmt] -> Term -> Bool
stmtAt nn d n body bm tab (At (CStmt s2 : rest) k) s ss t
  = eqStmt s s2 && matchB nn d n body bm tab (At rest k) ss t
stmtAt nn d n body bm tab (Cnd (After s2 d2) u f) s ss t
  = eqStmt s s2 && matchB nn d n body bm tab (Cnd d2 u f) ss t
stmtAt nn d n body bm tab (At (CLoop (For i c u) b : rest) k) s ss
  t
  = eqStmt s i &&
      matchB nn d n body bm tab
        (Cnd c (At b (Kloop (For i c u) b (Kseq rest k)))
           (At [] (Kseq rest k)))
        ss
        t
stmtAt nn d n body bm tab (At [] (Kloop (For i c u) b k)) s ss t
  = eqStmt s u &&
      matchB nn d n body bm tab
        (Cnd c (At b (Kloop (For i c u) b k)) (At [] k))
        ss
        t
stmtAt _ _ n _ bm _ (At (CRetCall s2 : _) _) s ss t
  = null ss && eqStmt s s2 && retCallOk n bm s2 t
stmtAt _ _ _ _ _ _ _ _ _ _ = False

inlineDepth :: Fuel
inlineDepth = More (More (More (More Done)))

pairOk ::
       Fuel -> [CTree] -> AddrMap Block -> Tab -> (Integer, Pos) -> Bool
pairOk n body bm tab (a, p)
  = maybe False
      (\ b -> matchB n inlineDepth n body bm tab p (bStmts b) (bTerm b))
      (lookupM a bm)

checkStruct :: Fuel -> [CTree] -> [Block] -> Integer -> Tab -> Bool
checkStruct n body bs a0 tab
  = maybe False (\ q -> reachP n body (eqPos q) (At body Kstop))
      (lookupT a0 tab)
      && all (pairOk n body (byAddr bs) tab) tab

firstR :: Fuel -> [CTree] -> (Pos -> Maybe r) -> Pos -> Maybe r
firstR Done _ _ _ = Nothing
firstR (More n) body f p
  = maybe (maybe Nothing (firstR n body f) (nextC body p)) Just (f p)

atTest ::
       Expr -> Integer -> Integer -> Pos -> Maybe [(Integer, Pos)]
atTest c g h (Cnd (Test x) t f)
  = if eqE c x then Just [(g, t), (h, f)] else
      if eqE (negT c) x then Just [(h, t), (g, f)] else Nothing
atTest _ _ _ _ = Nothing

atSwitchT :: Cases -> CTree -> Maybe [(Integer, Pos)]
atSwitchT cs (CSwitch _ _)
  = Just (map (\ a -> (a, At [CGoto a] Kstop)) (caseTargets cs))
atSwitchT _ _ = Nothing

atSwitchST ::
           Cases -> [CTree] -> Cont -> CTree -> Maybe [(Integer, Pos)]
atSwitchST cs ss k (CSwitchS _ arms)
  = Just
      (concatMap
         (\ v ->
            maybe [] (\ a -> [(a, armPos ss k (pickArm v arms))])
              (caseFor cs v))
         (caseKeys cs)
         ++
         maybe [] (\ g -> [(g, armPos ss k (pickBy (any isDefault) arms))])
           (caseOther cs))
atSwitchST _ _ _ _ = Nothing

atSwitch :: Cases -> Pos -> Maybe [(Integer, Pos)]
atSwitch cs (At (x : ss) k)
  = maybe (atSwitchST cs ss k x) Just (atSwitchT cs x)
atSwitch _ _ = Nothing

collectT ::
         Fuel -> [CTree] -> Pos -> Term -> Maybe [(Integer, Pos)]
collectT _ _ p (TGoto g) = Just [(g, p)]
collectT _ _ p (TFall g) = Just [(g, p)]
collectT _ _ _ TEnd = Just []
collectT _ _ _ (TRet _) = Just []
collectT n body p (TIf c g h)
  = if (Prelude.==) g h then Just [(g, p)] else
      maybe (Just [(g, p), (h, p)]) Just (firstR n body (atTest c g h) p)
collectT n body p (TSwitch _ cs) = firstR n body (atSwitch cs) p

collectB ::
         Fuel -> [CTree] -> Pos -> [Stmt] -> Term -> Maybe [(Integer, Pos)]
collectB Done _ _ _ _ = Nothing
collectB (More n) body p [] t = collectT n body p t
collectB (More n) body p (s : ss) t
  = maybe
      (maybe Nothing (\ p2 -> collectB n body p2 (s : ss) t)
         (nextC body p))
      Just
      (collectAt n body p s ss t)

collectAt ::
          Fuel ->
            [CTree] -> Pos -> Stmt -> [Stmt] -> Term -> Maybe [(Integer, Pos)]
collectAt n body (At (CStmt s2 : rest) k) s ss t
  = if eqStmt s s2 then collectB n body (At rest k) ss t else Nothing
collectAt n body (Cnd (After s2 d) u f) s ss t
  = if eqStmt s s2 then collectB n body (Cnd d u f) ss t else Nothing
collectAt n body (At (CLoop (For i c u) b : rest) k) s ss t
  = if eqStmt s i then
      collectB n body
        (Cnd c (At b (Kloop (For i c u) b (Kseq rest k)))
           (At [] (Kseq rest k)))
        ss
        t
      else Nothing
collectAt n body (At [] (Kloop (For i c u) b k)) s ss t
  = if eqStmt s u then
      collectB n body (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) ss
        t
      else Nothing
collectAt _ _ (At (CRetCall _ : _) _) _ _ _ = Just []
collectAt _ _ _ _ _ _ = Nothing

settle :: Fuel -> [CTree] -> Pos -> Pos
settle Done _ p = p
settle (More n) body p
  = maybe p (\ p2 -> if eqPos p p2 then p else settle n body p2)
      (next body p)

headsWith :: Stmt -> Pos -> Bool
headsWith s (At (CStmt s2 : _) _) = eqStmt s s2
headsWith s (Cnd (After s2 _) _ _) = eqStmt s s2
headsWith s (At (CLoop (For i _ _) _ : _) _) = eqStmt s i
headsWith s (At [] (Kloop (For _ _ u) _ _)) = eqStmt s u
headsWith s (At (CRetCall s2 : _) _) = eqStmt s s2
headsWith _ _ = False

