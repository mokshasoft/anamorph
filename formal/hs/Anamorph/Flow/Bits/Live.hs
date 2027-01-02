module Anamorph.Flow.Bits.Live where

import           Anamorph.Flow.Bits (Ask(Every, Only), Need, atW, constAt, maskW, needs)
import           Anamorph.Flow.Live (callBefore, predMap, visits)
import           Anamorph.Flow.Target (LiveCfg(lcAll, lcAtRet, lcIO), byAddr)
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.Expr
  ( BinOp(And, Or)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName)
  , widthOf
  )
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Reads(ReadsAny, ReadsRegs)
  , Res(resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TRet)
  , succsOf
  , termExprs
  )
import           Anamorph.Prim.Containers
  ( AddrMap
  , AddrSet
  , NameMap
  , NameSet
  , deleteNM
  , differenceN
  , emptyM
  , emptyNM
  , findWithDefaultM
  , fromListA
  , fromListM
  , fromListN
  , fromSetNM
  , insertM
  , insertNM
  , keysNM
  , lookupM
  , lookupNM
  , maxViewA
  , memberM
  , toListNM
  , unionA
  )
import           Data.Bits ((.&.), (.|.))
import           Data.Maybe (fromMaybe, isJust)

type LiveB = NameMap Ask

noAsk :: Ask -> Bool
noAsk Every = False
noAsk (Only m) = (==) m 0

joinAsk :: Ask -> Ask -> Ask
joinAsk Every _ = Every
joinAsk (Only _) Every = Every
joinAsk (Only m) (Only k) = Only ((.|.) m k)

leAsk :: Ask -> Ask -> Bool
leAsk _ Every = True
leAsk Every (Only _) = False
leAsk (Only m) (Only k) = (==) ((.&.) m k) m

askAt :: String -> LiveB -> Ask
askAt n l = fromMaybe (Only 0) (lookupNM n l)

addAsk :: String -> Ask -> LiveB -> LiveB
addAsk n a l
  = if noAsk a then l else insertNM n (joinAsk a (askAt n l)) l

addNeed :: Need -> LiveB -> LiveB
addNeed ns l = foldr (\ q -> addAsk (fst q) (Only (snd q))) l ns

wholeS :: NameSet -> LiveB
wholeS s = fromSetNM Every s

joinB :: LiveB -> LiveB -> LiveB
joinB a b = foldr (\ q -> addAsk (fst q) (snd q)) b (toListNM a)

leB :: LiveB -> LiveB -> Bool
leB a b = all (\ q -> leAsk (snd q) (askAt (fst q) b)) (toListNM a)

noMem :: Expr -> Bool
noMem (Const _ _) = True
noMem (RegE _) = True
noMem (MemE _ _) = False
noMem (Bin _ a b) = noMem a && noMem b
noMem (Shift _ a b) = noMem a && noMem b
noMem (Rel _ a b) = noMem a && noMem b
noMem (Logic _ a b) = noMem a && noMem b
noMem (Not a) = noMem a
noMem (Un _ a) = noMem a
noMem (ZExt _ a) = noMem a
noMem (SExt _ a) = noMem a
noMem (Trunc _ a) = noMem a
noMem (Sel c a b) = noMem c && noMem a && noMem b
noMem (Unk _ _) = True

maskedBy :: Maybe Integer -> Integer -> Bool
maskedBy (Just k) m = (==) ((.&.) m k) 0
maskedBy Nothing _ = False

zeroOn :: Expr -> Integer -> Bool
zeroOn (Const w k) m = maskedBy (constAt (Const w k)) m
zeroOn (Bin And a b) m
  = maskedBy (constAt b) m || zeroOn a m || zeroOn b m
zeroOn (Bin Or a b) m = zeroOn a m && zeroOn b m
zeroOn (ZExt _ a) m = zeroOn a ((.&.) m (maskW (widthOf a)))
zeroOn _ _ = False

idle :: Expr -> Integer -> Bool
idle e m = zeroOn e m && noMem e

trimOr :: Integer -> Expr -> Expr -> Expr -> Expr -> Expr
trimOr m a b ta tb
  = if idle b m then ta else if idle a m then tb else Bin Or ta tb

trimAnd :: Integer -> Expr -> Maybe Integer -> Expr -> Expr
trimAnd m ta (Just k) b
  = if (==) ((.&.) m k) m then ta else Bin And ta b
trimAnd _ ta Nothing b = Bin And ta b

trim :: Expr -> Ask -> Expr
trim (Bin Or a b) ask
  = trimOr (atW (widthOf a) ask) a b
      (trim a (Only (atW (widthOf a) ask)))
      (trim b (Only (atW (widthOf a) ask)))
trim (Bin And a b) ask
  = trimAnd (atW (widthOf a) ask)
      (trim a (Only (atW (widthOf a) ask)))
      (constAt b)
      b
trim (ZExt w a) ask = ZExt w (trim a ask)
trim (Trunc w a) ask
  = Trunc w (trim a (Only ((.&.) (atW w ask) (maskW w))))
trim e _ = e

wholeE :: [Expr] -> LiveB -> LiveB
wholeE es l = foldr (\ e -> addNeed (needs e Every)) l es

maskAsk :: Ask -> Ask
maskAsk Every = Every
maskAsk (Only m) = if (<=) 0 m then Only m else Every

askSet :: LiveCfg -> Reg -> LiveB -> Ask
askSet cfg r l
  = if lcIO cfg (regName r) then Every else
      maskAsk (askAt (regName r) l)

setBits :: Reg -> Expr -> Ask -> ([Stmt], LiveB) -> ([Stmt], LiveB)
setBits r e ask (acc, l)
  = (Assign r e : acc,
     addNeed (needs e ask) (deleteNM (regName r) l))

stepB :: LiveCfg -> Stmt -> ([Stmt], LiveB) -> ([Stmt], LiveB)
stepB cfg (Assign r e) (acc, l)
  = setBits r (trim e (askSet cfg r l)) (askSet cfg r l) (acc, l)
stepB cfg (Call t c args rs) (acc, l)
  = (Call t c args rs : acc,
     wholeS
       (callBefore cfg c
          (differenceN (fromListN (keysNM l))
             (fromListN (map (\ x -> regName (resVar x)) rs)))
          t
          args))
stepB cfg (Todo x ReadsAny) (acc, l)
  = (Todo x ReadsAny : acc, joinB (wholeS (lcAll cfg)) l)
stepB _ (Todo x (ReadsRegs rs)) (acc, l)
  = (Todo x (ReadsRegs rs) : acc,
     joinB (wholeS (fromListN (map (\ r -> regName r) rs))) l)
stepB _ (Store a e) (acc, l) = (Store a e : acc, wholeE [a, e] l)
stepB _ (IfGoto c g) (acc, l) = (IfGoto c g : acc, wholeE [c] l)
stepB _ (Switch e ts) (acc, l) = (Switch e ts : acc, wholeE [e] l)
stepB _ Ret (acc, l) = (Ret : acc, l)
stepB _ (Goto g) (acc, l) = (Goto g : acc, l)
stepB _ (Intrinsic x) (acc, l) = (Intrinsic x : acc, l)
stepB _ (Comment x) (acc, l) = (Comment x : acc, l)

backB :: LiveCfg -> LiveB -> [Stmt] -> ([Stmt], LiveB)
backB _ end [] = ([], end)
backB cfg end (s : ss) = stepB cfg s (backB cfg end ss)

succB ::
      LiveCfg -> AddrMap Block -> AddrMap LiveB -> Integer -> LiveB
succB cfg byA starts s
  = if memberM s byA then findWithDefaultM emptyNM s starts else
      wholeS (lcAll cfg)

outB :: LiveCfg -> AddrMap Block -> AddrMap LiveB -> Term -> LiveB
outB cfg _ _ (TRet xs) = wholeS (lcAtRet cfg xs)
outB cfg _ _ TEnd = wholeS (lcAll cfg)
outB cfg byA starts t
  = wholeE (termExprs t)
      (foldr (\ s -> joinB (succB cfg byA starts s)) emptyNM (succsOf t))

endB :: AddrMap LiveB -> Block -> LiveB
endB lv b = findWithDefaultM emptyNM (bStart b) lv

startB :: LiveCfg -> AddrMap LiveB -> Block -> LiveB
startB cfg lv b = snd (backB cfg (endB lv b) (bStmts b))

startsB :: LiveCfg -> AddrMap LiveB -> [Block] -> AddrMap LiveB
startsB cfg lv bs
  = fromListM (map (\ b -> (bStart b, startB cfg lv b)) bs)

known :: Maybe LiveB -> LiveB -> Bool
known (Just x) y = leB y x
known Nothing _ = False

goB ::
    LiveCfg ->
      AddrMap Block ->
        AddrMap [Integer] ->
          Fuel -> AddrMap LiveB -> AddrMap LiveB -> AddrSet -> AddrMap LiveB
goB _ _ _ Done ends _ _ = ends
goB cfg byA before (More n) ends starts todo
  = goNextB cfg byA before n ends starts (maxViewA todo)

goNextB ::
        LiveCfg ->
          AddrMap Block ->
            AddrMap [Integer] ->
              Fuel ->
                AddrMap LiveB ->
                  AddrMap LiveB -> Maybe (Integer, AddrSet) -> AddrMap LiveB
goNextB _ _ _ _ ends _ Nothing = ends
goNextB cfg byA before n ends starts (Just (a, rest))
  = goBlockB cfg byA before n ends starts a rest (lookupM a byA)

goBlockB ::
         LiveCfg ->
           AddrMap Block ->
             AddrMap [Integer] ->
               Fuel ->
                 AddrMap LiveB ->
                   AddrMap LiveB -> Integer -> AddrSet -> Maybe Block -> AddrMap LiveB
goBlockB cfg byA before n ends starts _ rest Nothing
  = goB cfg byA before n ends starts rest
goBlockB cfg byA before n ends starts a rest (Just b)
  = goEndB cfg byA before n ends starts a rest b
      (outB cfg byA starts (bTerm b))

goEndB ::
       LiveCfg ->
         AddrMap Block ->
           AddrMap [Integer] ->
             Fuel ->
               AddrMap LiveB ->
                 AddrMap LiveB ->
                   Integer -> AddrSet -> Block -> LiveB -> AddrMap LiveB
goEndB cfg byA before n ends starts a rest b end
  = if isJust (lookupM a starts) && known (lookupM a ends) end then
      goB cfg byA before n ends starts rest else
      goStartB cfg byA before n (insertM a end ends) starts a rest
        (snd (backB cfg end (bStmts b)))

goStartB ::
         LiveCfg ->
           AddrMap Block ->
             AddrMap [Integer] ->
               Fuel ->
                 AddrMap LiveB ->
                   AddrMap LiveB -> Integer -> AddrSet -> LiveB -> AddrMap LiveB
goStartB cfg byA before n ends starts a rest start
  = goB cfg byA before n ends (insertM a start starts)
      (if known (lookupM a starts) start then rest else
         unionA rest (fromListA (findWithDefaultM [] a before)))

liveBits :: LiveCfg -> [Block] -> AddrMap LiveB
liveBits cfg bs
  = goB cfg (byAddr bs) (predMap bs) visits emptyM emptyM
      (fromListA (map (\ r -> bStart r) bs))

validBits :: LiveCfg -> [Block] -> AddrMap LiveB -> Bool
validBits cfg bs lv
  = all
      (\ b ->
         leB (outB cfg (byAddr bs) (startsB cfg lv bs) (bTerm b))
           (endB lv b))
      bs

trimBlock :: LiveCfg -> AddrMap LiveB -> Block -> Block
trimBlock cfg lv b
  = MkBlock (bStart b) (fst (backB cfg (endB lv b) (bStmts b)))
      (bTerm b)

trimWith :: LiveCfg -> [Block] -> AddrMap LiveB -> [Block]
trimWith cfg bs lv
  = if validBits cfg bs lv then map (trimBlock cfg lv) bs else bs

trimBits :: LiveCfg -> [Block] -> [Block]
trimBits cfg bs = trimWith cfg bs (liveBits cfg bs)

