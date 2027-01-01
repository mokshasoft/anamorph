module Anamorph.Flow.Live where

import           Anamorph.Flow.FixCall (Sigs, paramRegsRd)
import           Anamorph.IR.EvalI (MachineI, bitsI)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName, regW)
  , ShOp(Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W8)
  , eqW
  )
import           Anamorph.IR.Simplify (Fuel(Done, More), cnst, dbl, resize, simplifyT)
import           Anamorph.IR.Stmt
  ( Arg(argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Conv(Own, Std)
  , Reads(ReadsAny, ReadsRegs)
  , Res(MkRes, resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , namesE
  , stmtNames
  , succsOf
  , termNames
  )
import           Anamorph.Prim.Containers
  ( AddrMap
  , AddrSet
  , NameSet
  , deleteN
  , differenceN
  , emptyM
  , emptyN
  , eqN
  , findWithDefaultM
  , fromListA
  , fromListM
  , fromListN
  , fromListWithM
  , insertM
  , lookupM
  , maxViewA
  , memberM
  , memberN
  , subsetN
  , unionA
  , unionN
  , unionsN
  )
import           Anamorph.Prim.GHC (divI, pow2)
import           Data.Maybe (isJust, isNothing, mapMaybe)

data LiveCfg = MkLiveCfg{lcOverlaps :: String -> [String],
                         lcParts :: String -> [String], lcSplit :: String -> [String],
                         lcRows :: [String], lcRegAt :: String -> Maybe Reg,
                         lcIO :: String -> Bool, lcIoRead :: Expr -> Bool,
                         lcDrop :: Reg -> Expr -> Bool, lcClobbers :: Conv -> [String],
                         lcAll :: NameSet, lcAtRet :: [Arg] -> NameSet,
                         lcCallRd :: Expr -> NameSet, lcSigs :: Sigs,
                         lcResults :: Expr -> NameSet -> [Reg], lcMachine :: MachineI}

countF :: [String] -> Fuel
countF [] = Done
countF (_ : xs) = More (countF xs)

depth :: LiveCfg -> Fuel
depth cfg = More (countF (lcRows cfg))

expandF :: LiveCfg -> Fuel -> NameSet -> NameSet
expandF _ Done live = live
expandF cfg (More n) live = foldl (wholeF cfg n) live (lcRows cfg)

wholeF :: LiveCfg -> Fuel -> NameSet -> String -> NameSet
wholeF cfg n l r = wholeOf cfg n l r (lcSplit cfg r)

wholeOf ::
        LiveCfg -> Fuel -> NameSet -> String -> [String] -> NameSet
wholeOf _ _ l _ [] = l
wholeOf cfg n l r (h : hs)
  = if memberN r l then
      unionN (deleteN r l) (expandF cfg n (fromListN (h : hs))) else l

expandLive :: LiveCfg -> NameSet -> NameSet
expandLive cfg live = expandF cfg (depth cfg) live

killAll :: LiveCfg -> NameSet -> [String] -> NameSet
killAll cfg live rs
  = foldr (\ r l -> foldr deleteN l (lcParts cfg r)) live rs

readsE :: LiveCfg -> [Expr] -> NameSet
readsE cfg es = expandLive cfg (fromListN (concatMap namesE es))

anyLive :: NameSet -> [String] -> Bool
anyLive live xs = any (\ x -> memberN x live) xs

isLogic :: BinOp -> Bool
isLogic And = True
isLogic Or = True
isLogic Xor = True
isLogic Add = False
isLogic Sub = False
isLogic Mul = False
isLogic UDiv = False
isLogic UMod = False
isLogic SDiv = False
isLogic SMod = False
isLogic UMulHi = False
isLogic SMulHi = False
isLogic (Fp _) = False

isInv :: UnOp -> Bool
isInv Inv = True
isInv Neg = False
isInv Popcnt = False
isInv Ctz = False
isInv Clz = False
isInv Sat32 = False
isInv (FpTo _) = False

bitwise :: Expr -> Bool
bitwise (RegE _) = True
bitwise (Const _ _) = True
bitwise (Bin op a b) = isLogic op && bitwise a && bitwise b
bitwise (Un op a) = isInv op && bitwise a
bitwise (MemE _ _) = False
bitwise (Shift _ _ _) = False
bitwise (Rel _ _ _) = False
bitwise (Logic _ _ _) = False
bitwise (Not _) = False
bitwise (ZExt _ _) = False
bitwise (SExt _ _) = False
bitwise (Trunc _ _) = False
bitwise (Sel _ _ _) = False
bitwise (Unk _ _) = False

partRegs :: LiveCfg -> Reg -> [Reg]
partRegs cfg r = mapMaybe (lcRegAt cfg) (lcSplit cfg (regName r))

partsAt :: LiveCfg -> Reg -> [(Integer, Reg)]
partsAt cfg r
  = zip (scanl (+) 0 (map (\ p -> bitsI (regW p)) (partRegs cfg r)))
      (partRegs cfg r)

lookupOff :: Integer -> [(Integer, Reg)] -> Maybe Reg
lookupOff _ [] = Nothing
lookupOff o ((k, p) : ps)
  = if (==) o k then Just p else lookupOff o ps

partRest :: W -> Integer -> Expr -> Expr
partRest w o e
  = resize w (if (==) o 0 then e else Shift Shr e (cnst W8 o))

partReg :: LiveCfg -> W -> Integer -> Reg -> Maybe Reg -> Expr
partReg _ w o r (Just p)
  = if eqW (regW p) w then RegE p else partRest w o (RegE r)
partReg _ w o r Nothing = partRest w o (RegE r)

partOf :: LiveCfg -> W -> Integer -> Expr -> Expr
partOf _ w o (Const _ k) = cnst w (divI k (pow2 o))
partOf cfg w o (Bin op a b)
  = Bin op (partOf cfg w o a) (partOf cfg w o b)
partOf cfg w o (Un op a) = Un op (partOf cfg w o a)
partOf cfg w o (RegE r)
  = partReg cfg w o r (lookupOff o (partsAt cfg r))
partOf _ w o (MemE v a) = partRest w o (MemE v a)
partOf _ w o (Shift s a b) = partRest w o (Shift s a b)
partOf _ w o (Rel s a b) = partRest w o (Rel s a b)
partOf _ w o (Logic s a b) = partRest w o (Logic s a b)
partOf _ w o (Not a) = partRest w o (Not a)
partOf _ w o (ZExt v a) = partRest w o (ZExt v a)
partOf _ w o (SExt v a) = partRest w o (SExt v a)
partOf _ w o (Trunc v a) = partRest w o (Trunc v a)
partOf _ w o (Sel c a b) = partRest w o (Sel c a b)
partOf _ w o (Unk v t) = partRest w o (Unk v t)

neededParts :: LiveCfg -> Reg -> NameSet -> [(Integer, Reg)]
neededParts cfg r live
  = filter (\ q -> memberN (regName (snd q)) live) (partsAt cfg r)

partStmt :: LiveCfg -> Expr -> (Integer, Reg) -> Stmt
partStmt cfg e q
  = Assign (snd q)
      (simplifyT (lcMachine cfg) (partOf cfg (regW (snd q)) (fst q) e))

partNames :: [(Integer, Reg)] -> [String]
partNames qs = map (\ q -> regName (snd q)) qs

fitsOK :: Reg -> [(Integer, Reg)] -> Bool
fitsOK r qs
  = all
      (\ q -> (<=) ((+) (fst q) (bitsI (regW (snd q)))) (bitsI (regW r)))
      qs

liveOK :: LiveCfg -> Reg -> [(Integer, Reg)] -> NameSet -> Bool
liveOK cfg r qs live
  = all (\ n -> not (memberN n live) || elem n (partNames qs))
      (lcOverlaps cfg (regName r) ++
         concatMap (\ q -> lcOverlaps cfg (regName (snd q))) qs)

clearOf ::
        LiveCfg -> Expr -> (Integer, Reg) -> (Integer, Reg) -> Bool
clearOf cfg e q q2
  = not (elem (regName (snd q)) (lcOverlaps cfg (regName (snd q2))))
      &&
      all (\ n -> not (elem n (lcOverlaps cfg (regName (snd q)))))
        (stmtNames (partStmt cfg e q2))

orderOK :: LiveCfg -> Expr -> [(Integer, Reg)] -> Bool
orderOK _ _ [] = True
orderOK cfg e (q : qs)
  = all (clearOf cfg e q) qs && orderOK cfg e qs

partsOK ::
        LiveCfg -> Reg -> Expr -> NameSet -> [(Integer, Reg)] -> Bool
partsOK cfg r e live qs
  = fitsOK r qs && liveOK cfg r qs live && orderOK cfg e qs

usedParts :: LiveCfg -> Reg -> Expr -> NameSet -> Maybe [Stmt]
usedParts cfg r e live
  = if
      null (neededParts cfg r live) ||
        (Prelude.==) (length (neededParts cfg r live))
          (length (partsAt cfg r))
          ||
          not (bitwise e) ||
            not (partsOK cfg r e live (neededParts cfg r live))
      then Nothing else
      Just (map (partStmt cfg e) (neededParts cfg r live))

deadSet :: LiveCfg -> NameSet -> Reg -> Expr -> Bool
deadSet cfg live r e
  = not (anyLive live (lcOverlaps cfg (regName r))) &&
      not (lcIoRead cfg e) &&
        not (lcIO cfg (regName r)) && lcDrop cfg r e

selfRes :: Res -> Bool
selfRes x
  = (Prelude.==) (regName (resReg x)) (regName (resVar x)) &&
      eqW (regW (resReg x)) (regW (resVar x))

keptRes :: LiveCfg -> NameSet -> Res -> Bool
keptRes cfg live x
  = (isNothing (lcRegAt cfg (regName (resReg x))) || not (selfRes x))
      && anyLive live (lcOverlaps cfg (regName (resVar x)))

paramsRd :: LiveCfg -> Expr -> [Arg] -> NameSet
paramsRd cfg t args
  = fromListN
      (map (\ r -> regName r) (paramRegsRd (lcSigs cfg) t args))

callExtra :: LiveCfg -> Expr -> [Arg] -> NameSet
callExtra cfg t args
  = unionN (lcCallRd cfg t) (paramsRd cfg t args)

callBefore ::
           LiveCfg -> Conv -> NameSet -> Expr -> [Arg] -> NameSet
callBefore cfg (Own _) after t args
  = unionsN
      [after, readsE cfg (t : map (\ r -> argVal r) args),
       expandLive cfg (unionN (lcAll cfg) (paramsRd cfg t args))]
callBefore cfg (Std ks) after t args
  = unionsN
      [killAll cfg after (lcClobbers cfg (Std ks)),
       readsE cfg (t : map (\ r -> argVal r) args),
       expandLive cfg (callExtra cfg t args)]

stepCall ::
         LiveCfg ->
           Expr ->
             Conv -> [Arg] -> [Res] -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepCall cfg t c args was (acc, live)
  = (Call t c args
       (map (\ r -> MkRes r r) (lcResults cfg t live) ++
          filter (keptRes cfg live) was)
       : acc,
     callBefore cfg c
       (differenceN live
          (fromListN (map (\ x -> regName (resVar x)) was)))
       t
       args)

stepRead ::
         LiveCfg -> Stmt -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepRead cfg s (acc, live)
  = (s : acc, unionN live (expandLive cfg (fromListN (stmtNames s))))

stepKept ::
         LiveCfg -> Reg -> Expr -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepKept cfg r e (acc, live)
  = (Assign r e : acc,
     unionN (readsE cfg [e]) (killAll cfg live [regName r]))

usedIf :: LiveCfg -> Reg -> Expr -> NameSet -> Maybe [Stmt]
usedIf cfg r e live
  = if lcDrop cfg r e then usedParts cfg r e live else Nothing

step ::
     LiveCfg -> Fuel -> Stmt -> ([Stmt], NameSet) -> ([Stmt], NameSet)
step cfg n (Assign r e) al = stepSet cfg n r e al
step cfg _ (Call t c args was) al = stepCall cfg t c args was al
step cfg _ (Todo x (ReadsRegs rs)) (acc, live)
  = (Todo x (ReadsRegs rs) : acc,
     unionN live
       (expandLive cfg (fromListN (map (\ r -> regName r) rs))))
step cfg _ (Todo x ReadsAny) (acc, live)
  = (Todo x ReadsAny : acc, unionN live (expandLive cfg (lcAll cfg)))
step cfg _ (Store a e) al = stepRead cfg (Store a e) al
step cfg _ Ret al = stepRead cfg Ret al
step cfg _ (Goto g) al = stepRead cfg (Goto g) al
step cfg _ (IfGoto c g) al = stepRead cfg (IfGoto c g) al
step cfg _ (Switch e ts) al = stepRead cfg (Switch e ts) al
step cfg _ (Intrinsic x) al = stepRead cfg (Intrinsic x) al
step cfg _ (Comment x) al = stepRead cfg (Comment x) al

stepSet ::
        LiveCfg ->
          Fuel -> Reg -> Expr -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepSet cfg n r e (acc, live)
  = if deadSet cfg live r e then (acc, live) else
      stepParts cfg n r e (acc, live)

stepParts ::
          LiveCfg ->
            Fuel -> Reg -> Expr -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepParts cfg Done r e al = stepKept cfg r e al
stepParts cfg (More n) r e (acc, live)
  = stepUsed cfg n r e (usedIf cfg r e live) (acc, live)

stepUsed ::
         LiveCfg ->
           Fuel ->
             Reg ->
               Expr -> Maybe [Stmt] -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepUsed cfg _ r e Nothing al = stepKept cfg r e al
stepUsed cfg n _ _ (Just ss) al = stepAll cfg n ss al

stepAll ::
        LiveCfg -> Fuel -> [Stmt] -> ([Stmt], NameSet) -> ([Stmt], NameSet)
stepAll _ _ [] al = al
stepAll cfg n (s : ss) al = step cfg n s (stepAll cfg n ss al)

backBlock :: LiveCfg -> NameSet -> [Stmt] -> ([Stmt], NameSet)
backBlock cfg liveEnd ss
  = stepAll cfg (depth cfg) ss ([], expandLive cfg liveEnd)

byAddr :: [Block] -> AddrMap Block
byAddr bs = fromListM (map (\ b -> (bStart b, b)) bs)

predMap :: [Block] -> AddrMap [Integer]
predMap bs
  = fromListWithM (++)
      (concatMap
         (\ b -> map (\ s -> (s, [bStart b])) (succsOf (bTerm b)))
         bs)

succNeeds ::
          LiveCfg -> AddrMap Block -> AddrMap NameSet -> Integer -> NameSet
succNeeds cfg byA starts s
  = if memberM s byA then findWithDefaultM emptyN s starts else
      lcAll cfg

outGo ::
      LiveCfg -> AddrMap Block -> AddrMap NameSet -> Term -> NameSet
outGo cfg byA starts t
  = unionsN
      (fromListN (termNames t) :
         map (succNeeds cfg byA starts) (succsOf t))

outRaw ::
       LiveCfg -> AddrMap Block -> AddrMap NameSet -> Term -> NameSet
outRaw cfg _ _ (TRet rs) = lcAtRet cfg rs
outRaw cfg _ _ TEnd = lcAll cfg
outRaw cfg byA starts (TFall n) = outGo cfg byA starts (TFall n)
outRaw cfg byA starts (TGoto g) = outGo cfg byA starts (TGoto g)
outRaw cfg byA starts (TIf c g n)
  = outGo cfg byA starts (TIf c g n)
outRaw cfg byA starts (TSwitch e ts)
  = outGo cfg byA starts (TSwitch e ts)

outOf ::
      LiveCfg -> AddrMap Block -> AddrMap NameSet -> Block -> NameSet
outOf cfg byA starts b
  = expandLive cfg (outRaw cfg byA starts (bTerm b))

sameAs :: Maybe NameSet -> NameSet -> Bool
sameAs (Just x) y = eqN x y
sameAs Nothing _ = False

goLive ::
       LiveCfg ->
         AddrMap Block ->
           AddrMap [Integer] ->
             Fuel ->
               AddrMap NameSet -> AddrMap NameSet -> AddrSet -> AddrMap NameSet
goLive _ _ _ Done ends _ _ = ends
goLive cfg byA before (More n) ends starts todo
  = goNext cfg byA before n ends starts (maxViewA todo)

goNext ::
       LiveCfg ->
         AddrMap Block ->
           AddrMap [Integer] ->
             Fuel ->
               AddrMap NameSet ->
                 AddrMap NameSet -> Maybe (Integer, AddrSet) -> AddrMap NameSet
goNext _ _ _ _ ends _ Nothing = ends
goNext cfg byA before n ends starts (Just (a, rest))
  = goBlock cfg byA before n ends starts a rest (lookupM a byA)

goBlock ::
        LiveCfg ->
          AddrMap Block ->
            AddrMap [Integer] ->
              Fuel ->
                AddrMap NameSet ->
                  AddrMap NameSet ->
                    Integer -> AddrSet -> Maybe Block -> AddrMap NameSet
goBlock cfg byA before n ends starts _ rest Nothing
  = goLive cfg byA before n ends starts rest
goBlock cfg byA before n ends starts a rest (Just b)
  = goEnd cfg byA before n ends starts a rest b
      (outOf cfg byA starts b)

goEnd ::
      LiveCfg ->
        AddrMap Block ->
          AddrMap [Integer] ->
            Fuel ->
              AddrMap NameSet ->
                AddrMap NameSet ->
                  Integer -> AddrSet -> Block -> NameSet -> AddrMap NameSet
goEnd cfg byA before n ends starts a rest b end
  = goVisit cfg byA before n ends starts a rest end
      (snd (backBlock cfg end (bStmts b)))

goVisit ::
        LiveCfg ->
          AddrMap Block ->
            AddrMap [Integer] ->
              Fuel ->
                AddrMap NameSet ->
                  AddrMap NameSet ->
                    Integer -> AddrSet -> NameSet -> NameSet -> AddrMap NameSet
goVisit cfg byA before n ends starts a rest end start
  = if isJust (lookupM a starts) && sameAs (lookupM a ends) end then
      goLive cfg byA before n ends starts rest else
      goLive cfg byA before n (insertM a end ends)
        (insertM a start starts)
        (if sameAs (lookupM a starts) start then rest else
           unionA rest (fromListA (findWithDefaultM [] a before)))

visits :: Fuel
visits
  = dbl
      (dbl
         (dbl
            (dbl
               (dbl
                  (dbl
                     (dbl
                        (dbl
                           (dbl
                              (dbl
                                 (dbl
                                    (dbl
                                       (dbl
                                          (dbl
                                             (dbl
                                                (dbl
                                                   (dbl
                                                      (dbl
                                                         (dbl
                                                            (dbl
                                                               (dbl
                                                                  (dbl
                                                                     (dbl
                                                                        (dbl
                                                                           (dbl
                                                                              (dbl
                                                                                 (dbl
                                                                                    (More
                                                                                       Done)))))))))))))))))))))))))))

liveness :: LiveCfg -> [Block] -> AddrMap NameSet
liveness cfg bs
  = goLive cfg (byAddr bs) (predMap bs) visits
      (fromListM (map (\ b -> (bStart b, emptyN)) bs))
      emptyM
      (fromListA (map (\ r -> bStart r) bs))

startOf :: LiveCfg -> AddrMap NameSet -> Block -> NameSet
startOf cfg lv b
  = snd
      (backBlock cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b))

startsOf ::
         LiveCfg -> AddrMap NameSet -> [Block] -> AddrMap NameSet
startsOf cfg lv bs
  = fromListM (map (\ b -> (bStart b, startOf cfg lv b)) bs)

validWith ::
          LiveCfg ->
            AddrMap Block ->
              AddrMap NameSet -> AddrMap NameSet -> [Block] -> Bool
validWith cfg byA starts lv bs
  = all
      (\ b ->
         subsetN (outOf cfg byA starts b)
           (findWithDefaultM emptyN (bStart b) lv))
      bs

validLive :: LiveCfg -> [Block] -> AddrMap NameSet -> Bool
validLive cfg bs lv
  = validWith cfg (byAddr bs) (startsOf cfg lv bs) lv bs

liveInOf :: LiveCfg -> [Block] -> [Block] -> NameSet
liveInOf _ _ [] = emptyN
liveInOf cfg bs (b : _) = startOf cfg (liveness cfg bs) b

liveIn :: LiveCfg -> Integer -> [Block] -> NameSet
liveIn cfg entry bs
  = liveInOf cfg bs
      (filter (\ b -> (Prelude.==) (bStart b) entry) bs)

liveIns :: LiveCfg -> [Block] -> AddrMap NameSet
liveIns cfg bs = startsOf cfg (liveness cfg bs) bs

dseWith :: LiveCfg -> AddrMap NameSet -> Block -> Block
dseWith cfg lv b
  = MkBlock (bStart b)
      (fst
         (backBlock cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b)))
      (bTerm b)

dseFrom :: LiveCfg -> [Block] -> AddrMap NameSet -> [Block]
dseFrom cfg bs lv
  = if validLive cfg bs lv then map (dseWith cfg lv) bs else bs

dse :: LiveCfg -> [Block] -> [Block]
dse cfg bs = dseFrom cfg bs (liveness cfg bs)

callsAfter :: LiveCfg -> NameSet -> [Stmt] -> [(Stmt, NameSet)]
callsAfter _ _ [] = []
callsAfter cfg end (Call t c xs rs : rest)
  = (Call t c xs rs, snd (backBlock cfg end rest)) :
      callsAfter cfg end rest
callsAfter cfg end (Assign _ _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Store _ _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Ret : rest) = callsAfter cfg end rest
callsAfter cfg end (Goto _ : rest) = callsAfter cfg end rest
callsAfter cfg end (IfGoto _ _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Switch _ _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Intrinsic _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Comment _ : rest) = callsAfter cfg end rest
callsAfter cfg end (Todo _ _ : rest) = callsAfter cfg end rest

callsAfterAll ::
              LiveCfg -> AddrMap NameSet -> [Block] -> [(Stmt, NameSet)]
callsAfterAll cfg lv bs
  = concatMap
      (\ b ->
         callsAfter cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b))
      bs

liveAfterCalls :: LiveCfg -> [Block] -> [(Stmt, NameSet)]
liveAfterCalls cfg bs = callsAfterAll cfg (liveness cfg bs) bs

