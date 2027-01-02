module Anamorph.Flow.Target where

import           Anamorph.IR.EvalI (MachineI, bitsI)
import           Anamorph.IR.Expr (Expr, Reg(regName, regW), eqW)
import           Anamorph.IR.Stmt (Arg, Block(bStart), Conv)
import           Anamorph.Prim.Containers (AddrMap, NameSet, fromListM)
import           Data.Maybe (mapMaybe)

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

type Sigs = [(Integer, [Reg])]

sigLookup :: Integer -> Sigs -> Maybe [Reg]
sigLookup _ [] = Nothing
sigLookup k ((j, v) : rest)
  = if (Prelude.==) k j then Just v else sigLookup k rest

data LiveCfg = MkLiveCfg{lcOverlaps :: String -> [String],
                         lcParts :: String -> [String], lcSplit :: String -> [String],
                         lcRows :: [String], lcRegAt :: String -> Maybe Reg,
                         lcIO :: String -> Bool, lcIoRead :: Expr -> Bool,
                         lcDrop :: Reg -> Expr -> Bool, lcClobbers :: Conv -> [String],
                         lcAll :: NameSet, lcAtRet :: [Arg] -> NameSet,
                         lcCallRd :: Expr -> NameSet, lcSigs :: Sigs,
                         lcResults :: Expr -> NameSet -> [Reg], lcMachine :: MachineI}

partRegs :: LiveCfg -> Reg -> [Reg]
partRegs cfg r = mapMaybe (lcRegAt cfg) (lcSplit cfg (regName r))

partsAt :: LiveCfg -> Reg -> [(Integer, Reg)]
partsAt cfg r
  = zip (scanl (+) 0 (map (\ p -> bitsI (regW p)) (partRegs cfg r)))
      (partRegs cfg r)

byAddr :: [Block] -> AddrMap Block
byAddr bs = fromListM (map (\ b -> (bStart b, b)) bs)

