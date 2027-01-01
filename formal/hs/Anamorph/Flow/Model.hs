module Anamorph.Flow.Model where

import           Anamorph.Flow.Prop (flagReg, regsOf, retReg, wasReg)
import           Anamorph.IR.EvalI (bitsI)
import           Anamorph.IR.Expr (Reg(regName, regW), W, eqW)
import           Anamorph.IR.Stmt
  ( Arg(argReg, argVal)
  , Block(bStmts, bTerm)
  , Conv(Own, Std)
  , Res(resReg, resVar)
  , Stmt(Assign, Call)
  , Term(TRet)
  , stmtExprs
  , termExprs
  )
import           Data.Maybe (isJust)

type Rows = [(String, [String])]

viewOf :: Rows -> String -> Maybe ([String], [String])
viewOf [] _ = Nothing
viewOf ((w, ps) : rs) r
  = if (Prelude.==) r w then Just (w : ps, ps) else
      if elem r ps then Just ([r, w], []) else viewOf rs r

rowNames :: Rows -> [String]
rowNames [] = []
rowNames ((w, ps) : rs) = w : (ps ++ rowNames rs)

overlapsOf :: Rows -> String -> [String]
overlapsOf rs n = maybe [n] (\ r -> fst r) (viewOf rs n)

viewParts :: Rows -> String -> [String]
viewParts rs n = maybe [] (\ r -> snd r) (viewOf rs n)

partsOf :: Rows -> String -> [String]
partsOf rs r = r : viewParts rs r

widthAt :: (String -> Maybe Reg) -> String -> Integer
widthAt regAt n = maybe 0 (\ q -> bitsI (regW q)) (regAt n)

sumWidths :: (String -> Maybe Reg) -> [String] -> Integer
sumWidths _ [] = 0
sumWidths regAt (p : ps)
  = (+) (widthAt regAt p) (sumWidths regAt ps)

splitBy :: (String -> Maybe Reg) -> String -> [String] -> [String]
splitBy _ _ [] = []
splitBy regAt r (p : ps)
  = if (==) (sumWidths regAt (p : ps)) (widthAt regAt r) then p : ps
      else []

splitOf :: Rows -> (String -> Maybe Reg) -> String -> [String]
splitOf rs regAt r = splitBy regAt r (viewParts rs r)

namesOf :: Rows -> [String]
namesOf [] = []
namesOf ((w, ps) : rs) = w : (ps ++ namesOf rs)

distinct :: [String] -> Bool
distinct [] = True
distinct (x : xs) = not (elem x xs) && distinct xs

namedAt :: (String -> Maybe Reg) -> String -> Bool
namedAt regAt q
  = maybe False (\ r -> (Prelude.==) (regName r) q) (regAt q)

single :: [String] -> Bool
single [] = False
single [_] = True
single (_ : (_ : _)) = False

rowOk :: (String -> Maybe Reg) -> (String, [String]) -> Bool
rowOk regAt (w, ps)
  = isJust (regAt w) &&
      all (namedAt regAt) ps &&
        (<=) (sumWidths regAt ps) (widthAt regAt w) &&
          (not (null (splitBy regAt w ps)) || single ps)

rowsOk :: (String -> Maybe Reg) -> Rows -> Bool
rowsOk regAt rs = distinct (namesOf rs) && all (rowOk regAt) rs

regsOfS :: Stmt -> [Reg]
regsOfS (Assign r e) = r : regsOf e
regsOfS (Call t _ args rs)
  = regsOf t ++
      concatMap (\ a -> argReg a : regsOf (argVal a)) args ++
        concatMap (\ x -> [resVar x, resReg x]) rs
regsOfS s = concatMap regsOf (stmtExprs s)

regsOfT :: Term -> [Reg]
regsOfT (TRet xs)
  = concatMap (\ a -> argReg a : regsOf (argVal a)) xs
regsOfT t = concatMap regsOf (termExprs t)

regsOfB :: Block -> [Reg]
regsOfB b = concatMap regsOfS (bStmts b) ++ regsOfT (bTerm b)

widthIn :: [Reg] -> String -> Maybe W
widthIn [] _ = Nothing
widthIn (r : rs) n
  = if (Prelude.==) (regName r) n then Just (regW r) else
      widthIn rs n

addAt :: [Reg] -> Reg -> Maybe W -> Maybe [Reg]
addAt t r Nothing = Just (r : t)
addAt t r (Just w) = if eqW w (regW r) then Just t else Nothing

addW :: Maybe [Reg] -> Reg -> Maybe [Reg]
addW Nothing _ = Nothing
addW (Just t) r = addAt t r (widthIn t (regName r))

tableFrom :: Maybe [Reg] -> [Reg] -> Maybe [Reg]
tableFrom m [] = m
tableFrom m (r : rs) = tableFrom (addW m r) rs

widthTable :: [Reg] -> Maybe [Reg]
widthTable rs = tableFrom (Just []) rs

machAt :: (String -> Maybe Reg) -> Reg -> Bool
machAt regAt r
  = maybe True (\ m -> eqW (regW m) (regW r)) (regAt (regName r))

derivedOf :: Reg -> [Reg]
derivedOf r = [flagReg r, wasReg r, retReg r]

allRegs :: [[Block]] -> [Reg]
allRegs vs = concatMap (concatMap regsOfB) vs

entriesOf :: [Reg] -> [[Block]] -> [Reg]
entriesOf machs vs
  = allRegs vs ++ concatMap derivedOf (allRegs vs ++ machs)

widthsOne :: (String -> Maybe Reg) -> [Reg] -> [[Block]] -> Bool
widthsOne regAt machs vs
  = isJust (widthTable (entriesOf machs vs)) &&
      all (machAt regAt) (entriesOf machs vs)

tableOf :: [Reg] -> [[Block]] -> [Reg]
tableOf machs vs
  = maybe [] (\ t -> t) (widthTable (entriesOf machs vs))

nameWidth :: (String -> Maybe Reg) -> [Reg] -> String -> Maybe W
nameWidth regAt t n
  = maybe (widthIn t n) (\ q -> Just (regW q)) (regAt n)

eqMW :: Maybe W -> Maybe W -> Bool
eqMW Nothing Nothing = True
eqMW (Just u) (Just v) = eqW u v
eqMW _ _ = False

basesOk ::
        (String -> Maybe Reg) ->
          [Reg] -> [[Block]] -> [(String, String)] -> Bool
basesOk regAt machs vs bases
  = all
      (\ p ->
         eqMW (nameWidth regAt (tableOf machs vs) (fst p))
           (nameWidth regAt (tableOf machs vs) (snd p)))
      bases

guardDef ::
         [(String, String)] ->
           (Integer -> Integer -> String -> String) ->
             Integer -> Integer -> String -> String
guardDef bases f a i v
  = if
      any
        (\ p -> (Prelude.==) (fst p) (f a i v) && (Prelude.==) (snd p) v)
        bases
      then f a i v else v

meets :: Rows -> [String] -> String -> Bool
meets _ [] _ = False
meets rs (k : ks) n = elem k (overlapsOf rs n) || meets rs ks n

keepOne :: Bool -> String -> [String] -> [String]
keepOne True x r = x : r
keepOne False _ r = r

without :: [String] -> [String] -> [String]
without _ [] = []
without ks (n : ns) = keepOne (not (elem n ks)) n (without ks ns)

apart :: Rows -> [String] -> [String] -> [String]
apart _ _ [] = []
apart rs kept (n : ns)
  = keepOne (not (meets rs kept n)) n (apart rs kept ns)

clobbersOf ::
           Rows ->
             [String] -> [String] -> [String] -> Bool -> [String] -> [String]
clobbersOf _ _ save _ False ks = without ks save
clobbersOf rs kept _ regs True ks = without ks (apart rs kept regs)

convOwn :: Conv -> Bool
convOwn (Std _) = False
convOwn (Own _) = True

convKeeps :: Conv -> [String]
convKeeps (Std ks) = map (\ r -> regName r) ks
convKeeps (Own ks) = map (\ r -> regName r) ks

keptOk :: Rows -> [String] -> [String] -> Bool
keptOk _ _ [] = True
keptOk rs kept (n : ns)
  = not (meets rs kept n) && keptOk rs kept ns

