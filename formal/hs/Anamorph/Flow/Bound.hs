module Anamorph.Flow.Bound where

import           Anamorph.Flow.Cases (inRange, knownAll, setsR, substR, typedE)
import           Anamorph.Flow.Prop (Env, substWith)
import           Anamorph.Flow.Target (LiveCfg(lcMachine))
import           Anamorph.IR.EvalI (MachineI, bitsI, mod2I, nonzeroI)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName, regW)
  , eqW
  )
import           Anamorph.IR.Simplify (simplifyT)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Cases(MkCases)
  , Stmt
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , succsOf
  )
import           Anamorph.Prim.Containers (AddrMap, emptyNM, lookupM)

regOf :: Expr -> Maybe Reg
regOf (RegE r) = Just r
regOf (Const _ _) = Nothing
regOf (MemE _ _) = Nothing
regOf (Bin _ _ _) = Nothing
regOf (Shift _ _ _) = Nothing
regOf (Rel _ _ _) = Nothing
regOf (Logic _ _ _) = Nothing
regOf (Not _) = Nothing
regOf (Un _ _) = Nothing
regOf (ZExt _ _) = Nothing
regOf (SExt _ _) = Nothing
regOf (Trunc _ _) = Nothing
regOf (Sel _ _ _) = Nothing
regOf (Unk _ _) = Nothing

baseOf :: Expr -> Maybe Reg
baseOf (RegE r) = Just r
baseOf (ZExt _ a) = regOf a
baseOf (Const _ _) = Nothing
baseOf (MemE _ _) = Nothing
baseOf (Bin _ _ _) = Nothing
baseOf (Shift _ _ _) = Nothing
baseOf (Rel _ _ _) = Nothing
baseOf (Logic _ _ _) = Nothing
baseOf (Not _) = Nothing
baseOf (Un _ _) = Nothing
baseOf (SExt _ _) = Nothing
baseOf (Trunc _ _) = Nothing
baseOf (Sel _ _ _) = Nothing
baseOf (Unk _ _) = Nothing

litOf :: Expr -> Maybe Integer
litOf (Const w k) = Just (mod2I (bitsI w) k)
litOf (RegE _) = Nothing
litOf (MemE _ _) = Nothing
litOf (Bin _ _ _) = Nothing
litOf (Shift _ _ _) = Nothing
litOf (Rel _ _ _) = Nothing
litOf (Logic _ _ _) = Nothing
litOf (Not _) = Nothing
litOf (Un _ _) = Nothing
litOf (ZExt _ _) = Nothing
litOf (SExt _ _) = Nothing
litOf (Trunc _ _) = Nothing
litOf (Sel _ _ _) = Nothing
litOf (Unk _ _) = Nothing

isReg :: Reg -> Reg -> Bool
isReg r q
  = (Prelude.==) (regName q) (regName r) && eqW (regW q) (regW r)

atKey :: Reg -> Integer -> Reg -> Maybe Expr
atKey r k q
  = if isReg r q then Just (Const (regW r) k) else Nothing

awayVal :: Integer -> Integer -> Integer -> Maybe Integer -> Bool
awayVal _ _ _ Nothing = False
awayVal s t n (Just b)
  = if nonzeroI b then not ((Prelude.==) t s) else
      not ((Prelude.==) n s)

awayReg ::
        MachineI ->
          Integer ->
            Integer -> Integer -> Integer -> Maybe Expr -> Maybe Reg -> Bool
awayReg _ _ _ _ _ Nothing _ = False
awayReg _ _ _ _ _ (Just _) Nothing = False
awayReg mi s k t n (Just c2) (Just r)
  = typedE (substWith (atKey r k) c2) &&
      awayVal s t n (litOf (simplifyT mi (substWith (atKey r k) c2)))

awayIdx ::
        MachineI ->
          Integer ->
            Integer -> Expr -> Integer -> Integer -> Env -> Maybe Expr -> Bool
awayIdx _ _ _ _ _ _ _ Nothing = False
awayIdx mi s k c t n env (Just x2)
  = awayReg mi s k t n (substR mi env [] c) (baseOf x2)

awaySets ::
         LiveCfg ->
           Integer ->
             Integer ->
               Expr ->
                 Expr -> Integer -> Integer -> Env -> Maybe (Env, [String]) -> Bool
awaySets _ _ _ _ _ _ _ _ Nothing = False
awaySets cfg s k e c t n env (Just (env2, d2))
  = awayIdx (lcMachine cfg) s k c t n env
      (substR (lcMachine cfg) env2 d2 e)

awayTerm ::
         LiveCfg ->
           Integer -> Integer -> Expr -> [Stmt] -> [Stmt] -> Term -> Bool
awayTerm cfg s k e ss ssp (TIf c t n)
  = awaySets cfg s k e c t n (knownAll cfg emptyNM ssp)
      (setsR cfg (knownAll cfg emptyNM ssp) [] ss)
awayTerm _ _ _ _ _ _ (TRet _) = False
awayTerm _ _ _ _ _ _ (TFall _) = False
awayTerm _ _ _ _ _ _ (TGoto _) = False
awayTerm _ _ _ _ _ _ (TSwitch _ _) = False
awayTerm _ _ _ _ _ _ TEnd = False

noWay ::
      LiveCfg -> Integer -> Integer -> Expr -> [Stmt] -> Block -> Bool
noWay cfg s k e ss bp
  = not (elem s (succsOf (bTerm bp))) ||
      awayTerm cfg s k e ss (bStmts bp) (bTerm bp)

outRange :: Expr -> Integer -> Bool
outRange e k = typedE e && not (inRange e k)

never ::
      LiveCfg ->
        [Block] -> Integer -> Integer -> Expr -> [Stmt] -> Integer -> Bool
never cfg bs entry s e ss k
  = outRange e k ||
      not ((Prelude.==) s entry) && all (noWay cfg s k e ss) bs

dropK ::
      LiveCfg ->
        [Block] ->
          Integer ->
            Maybe [Integer] -> Integer -> Expr -> [Stmt] -> Integer -> Bool
dropK _ _ _ Nothing _ _ _ _ = False
dropK cfg bs entry (Just ks) s e ss k
  = not (elem k ks) && never cfg bs entry s e ss k

keepArm ::
        [Integer] ->
          Integer -> [([Integer], Integer)] -> [([Integer], Integer)]
keepArm [] _ rest = rest
keepArm (k : ks) t rest = (k : ks, t) : rest

trimArms ::
         (Integer -> Bool) ->
           [([Integer], Integer)] -> [([Integer], Integer)]
trimArms _ [] = []
trimArms dr ((ks, t) : arms)
  = keepArm (filter (\ k -> not (dr k)) ks) t (trimArms dr arms)

trimCases :: (Integer -> Bool) -> Cases -> Cases
trimCases dr (MkCases arms Nothing)
  = MkCases (trimArms dr arms) Nothing
trimCases _ (MkCases arms (Just d)) = MkCases arms (Just d)

trimTerm ::
         LiveCfg ->
           [Block] ->
             Integer -> Maybe [Integer] -> Integer -> [Stmt] -> Term -> Term
trimTerm cfg bs entry kept s ss (TSwitch e cs)
  = TSwitch e (trimCases (dropK cfg bs entry kept s e ss) cs)
trimTerm _ _ _ _ _ _ (TRet rs) = TRet rs
trimTerm _ _ _ _ _ _ (TFall m) = TFall m
trimTerm _ _ _ _ _ _ (TGoto m) = TGoto m
trimTerm _ _ _ _ _ _ (TIf c t n) = TIf c t n
trimTerm _ _ _ _ _ _ TEnd = TEnd

trimBlock ::
          LiveCfg ->
            [Block] -> Integer -> AddrMap [Integer] -> Block -> Block
trimBlock cfg bs entry kept b
  = MkBlock (bStart b) (bStmts b)
      (trimTerm cfg bs entry (lookupM (bStart b) kept) (bStart b)
         (bStmts b)
         (bTerm b))

boundStep ::
          LiveCfg -> Integer -> AddrMap [Integer] -> [Block] -> [Block]
boundStep cfg entry kept bs = map (trimBlock cfg bs entry kept) bs

