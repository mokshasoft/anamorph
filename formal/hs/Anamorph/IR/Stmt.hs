module Anamorph.IR.Stmt where

import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName)
  )

data Conv = Std [Reg]
          | Own [Reg]

data Reads = ReadsRegs [Reg]
           | ReadsAny

data Arg = MkArg{argReg :: Reg, argVal :: Expr}

data Res = MkRes{resReg :: Reg, resVar :: Reg}

data Stmt = Assign Reg Expr
          | Store Expr Expr
          | Ret
          | Call Expr Conv [Arg] [Res]
          | Goto Integer
          | IfGoto Expr Integer
          | Switch Expr [Integer]
          | Intrinsic String
          | Comment String
          | Todo String Reads

data Cases = MkCases [([Integer], Integer)] (Maybe Integer)

armFor :: [([Integer], Integer)] -> Integer -> Maybe Integer
armFor [] _ = Nothing
armFor ((ks, t) : arms) k
  = if elem k ks then Just t else armFor arms k

orElse :: Maybe Integer -> Maybe Integer -> Maybe Integer
orElse (Just t) _ = Just t
orElse Nothing o = o

caseFor :: Cases -> Integer -> Maybe Integer
caseFor (MkCases arms other) k = orElse (armFor arms k) other

targetsOnce :: [Integer] -> [Integer]
targetsOnce [] = []
targetsOnce (x : xs)
  = x : filter (\ y -> not ((Prelude.==) y x)) (targetsOnce xs)

maybeL :: Maybe Integer -> [Integer]
maybeL Nothing = []
maybeL (Just t) = [t]

caseTargets :: Cases -> [Integer]
caseTargets (MkCases arms other)
  = targetsOnce (map (\ r -> snd r) arms ++ maybeL other)

mapCases :: (Integer -> Integer) -> Cases -> Cases
mapCases h (MkCases arms other)
  = MkCases (map (\ a -> (fst a, h (snd a))) arms) (fmap h other)

data Term = TRet [Arg]
          | TFall Integer
          | TGoto Integer
          | TIf Expr Integer Integer
          | TSwitch Expr Cases
          | TEnd

data Block = MkBlock{bStart :: Integer, bStmts :: [Stmt],
                     bTerm :: Term}

namesE :: Expr -> [String]
namesE (RegE r) = [regName r]
namesE (MemE _ a) = namesE a
namesE (Bin _ a b) = namesE a ++ namesE b
namesE (Shift _ a b) = namesE a ++ namesE b
namesE (Rel _ a b) = namesE a ++ namesE b
namesE (Logic _ a b) = namesE a ++ namesE b
namesE (Not a) = namesE a
namesE (Un _ a) = namesE a
namesE (ZExt _ a) = namesE a
namesE (SExt _ a) = namesE a
namesE (Trunc _ a) = namesE a
namesE (Sel c a b) = namesE c ++ namesE a ++ namesE b
namesE (Const _ _) = []
namesE (Unk _ _) = []

stmtExprs :: Stmt -> [Expr]
stmtExprs (Assign _ e) = [e]
stmtExprs (Store a e) = [a, e]
stmtExprs (Call t _ args _) = t : map (\ r -> argVal r) args
stmtExprs (IfGoto c _) = [c]
stmtExprs (Switch e _) = [e]
stmtExprs Ret = []
stmtExprs (Goto _) = []
stmtExprs (Intrinsic _) = []
stmtExprs (Comment _) = []
stmtExprs (Todo _ _) = []

stmtNames :: Stmt -> [String]
stmtNames s = concatMap namesE (stmtExprs s)

termExprs :: Term -> [Expr]
termExprs (TRet xs) = map (\ r -> argVal r) xs
termExprs (TIf c _ _) = [c]
termExprs (TSwitch e _) = [e]
termExprs (TFall _) = []
termExprs (TGoto _) = []
termExprs TEnd = []

termNames :: Term -> [String]
termNames t = concatMap namesE (termExprs t)

succsOf :: Term -> [Integer]
succsOf (TFall n) = [n]
succsOf (TGoto g) = [g]
succsOf (TIf _ g n) = [g, n]
succsOf (TSwitch _ cs) = caseTargets cs
succsOf (TRet _) = []
succsOf TEnd = []

