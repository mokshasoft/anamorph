module Anamorph.Flow.FixCall where

import           Anamorph.IR.EvalI (bitsI, mod2I)
import           Anamorph.IR.Expr (Expr(Const, RegE), Reg(regName, regW), W, eqW)
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Stmt(Call)
  )

isSlot :: String -> Bool
isSlot n = (Prelude.==) n "@sp" || (Prelude.==) (take 4 n) "stk."

hexDigit :: Char -> Maybe Integer
hexDigit '0' = Just 0
hexDigit '1' = Just 1
hexDigit '2' = Just 2
hexDigit '3' = Just 3
hexDigit '4' = Just 4
hexDigit '5' = Just 5
hexDigit '6' = Just 6
hexDigit '7' = Just 7
hexDigit '8' = Just 8
hexDigit '9' = Just 9
hexDigit 'a' = Just 10
hexDigit 'b' = Just 11
hexDigit 'c' = Just 12
hexDigit 'd' = Just 13
hexDigit 'e' = Just 14
hexDigit 'f' = Just 15
hexDigit _ = Nothing

hexNum :: Integer -> [Char] -> Maybe Integer
hexNum acc [] = Just acc
hexNum acc (c : cs)
  = maybe Nothing (\ d -> hexNum (acc * 16 + d) cs) (hexDigit c)

offOf :: [Char] -> Maybe Integer
offOf ('m' : (d : ds))
  = maybe Nothing (\ n -> Just (negate n)) (hexNum 0 (d : ds))
offOf (d : ds) = hexNum 0 (d : ds)
offOf [] = Nothing

nameOff :: String -> Maybe Integer
nameOff n
  = if (Prelude.==) (take 4 n) "stk." then offOf (drop 4 n) else
      Nothing

sameReg :: Reg -> Reg -> Bool
sameReg r s
  = (Prelude.==) (regName r) (regName s) && eqW (regW r) (regW s)

params :: [Reg] -> [Reg]
params ps = filter (\ p -> not (isSlot (regName p))) ps

argFor :: Reg -> [Arg] -> Arg
argFor p [] = MkArg p (RegE p)
argFor p (a : rest)
  = if sameReg (argReg a) p then MkArg p (argVal a) else
      argFor p rest

fixArgs :: [Reg] -> [Arg] -> [Arg]
fixArgs ps args
  = map (\ p -> argFor p args) (params ps) ++
      filter (\ a -> isSlot (regName (argReg a))) args

needsFix :: [Reg] -> [Arg] -> Bool
needsFix ps args
  = not
      (all
         (\ a ->
            elem (regName (argReg a)) (map (\ r -> regName r) (params ps)))
         args
         && (Prelude.==) (length (params ps)) (length args))

type Sigs = [(Integer, [Reg])]

sigLookup :: Integer -> Sigs -> Maybe [Reg]
sigLookup _ [] = Nothing
sigLookup k ((j, v) : rest)
  = if (Prelude.==) k j then Just v else sigLookup k rest

sigOfConst :: Sigs -> W -> Integer -> Maybe [Reg]
sigOfConst sigs w g = sigLookup (mod2I (bitsI w) g) sigs

missingRegs :: [Reg] -> [Arg] -> [Reg]
missingRegs ps args
  = filter (\ p -> not (any (\ a -> sameReg (argReg a) p) args))
      (params ps)

paramRegsRd :: Sigs -> Expr -> [Arg] -> [Reg]
paramRegsRd sigs (Const w g) args
  = maybe [] (\ ps -> missingRegs ps args) (sigOfConst sigs w g)
paramRegsRd sigs _ args
  = concatMap (\ kv -> missingRegs (snd kv) args) sigs

fixStmt :: Sigs -> Stmt -> Stmt
fixStmt sigs (Call (Const w g) c args rs)
  = maybe (Call (Const w g) c args rs)
      (\ ps ->
         if needsFix ps args then Call (Const w g) c (fixArgs ps args) rs
           else Call (Const w g) c args rs)
      (sigOfConst sigs w g)
fixStmt _ s = s

fixBlocks :: Sigs -> [Block] -> [Block]
fixBlocks sigs bs
  = map
      (\ b ->
         MkBlock (bStart b) (map (fixStmt sigs) (bStmts b)) (bTerm b))
      bs

