module Anamorph.C.PrintE where

import           Anamorph.C.Syntax
  ( AtS(ADeref, AFld, AIdx)
  , CE(EBin, ECast, EGlob, EIx, ELit, ELoad, EPAt, EPIx, EPVar, ESel, EUn, EUnk, EVar)
  , COp
        ( CAdd, CAnd, CDiv, CEq, CGe, CGt, CLAnd, CLe, CLOr, CLt, CMod, CMul, CMulHi, CNe, COr,
          CSdz, CShl, CShr, CShv, CSub, CUdz, CXor )
  , CSh(CSa, CSl, CSr)
  , CTy(Ty, bits, sgn)
  , CUop(CClz, CCtz, CInv, CNeg, CNot, CPop, CSat)
  , PE(PCast, PStep, PVar)
  )
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(MkReg, regName, regW)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W1, W16, W32, W64, W8)
  , eqW
  , widthOf
  )
import           Anamorph.Prim.GHC (bitLenI, divI, modI, pow2)
import           Data.Bits ((.&.))

wBits :: W -> Integer
wBits W1 = 1
wBits W8 = 8
wBits W16 = 16
wBits W32 = 32
wBits W64 = 64

cBits :: W -> Integer
cBits W1 = 8
cBits W8 = 8
cBits W16 = 16
cBits W32 = 32
cBits W64 = 64

data P = MkP{pe :: CE, pt :: CTy, pneg :: Bool, pw :: Integer}

data Ix = MkIx String Integer AtS
            deriving (Eq, Show)

data IxB = MkIxB Integer Integer
             deriving (Eq, Show)

data Flt = MkFlt String Bool
             deriving (Eq, Show)

data PCfg = MkPCfg{pib :: Integer, pSgned :: String -> Bool,
                   pSym :: Integer -> Integer -> Maybe String, pPtr :: String -> Bool,
                   pAt :: String -> Integer -> Integer -> Maybe AtS,
                   pAtSg :: String -> Integer -> Integer -> Bool,
                   pIx :: Integer -> Integer -> Integer -> Maybe Ix,
                   pIxSg :: Integer -> Integer -> Integer -> Bool,
                   pSame :: String -> String -> Bool,
                   pElem :: String -> Maybe Integer, pPTy :: String -> String,
                   pFlt :: Expr -> Maybe Flt, pIxB :: Integer -> Integer -> Maybe IxB,
                   pVW :: String -> Integer}

promote :: Integer -> CTy -> CTy
promote ib (Ty s w) = if (<) w ib then Ty True ib else Ty s w

u64 :: CTy
u64 = Ty False 64

litTy :: Integer -> Integer -> CTy
litTy ib k
  = if (<) k (pow2 ((-) ib 1)) then Ty True ib else
      if (<) k (pow2 ib) then Ty False ib else
        if (<) ib 32 && (<) k (pow2 31) then Ty True 32 else
          if (<) ib 32 && (<) k (pow2 32) then Ty False 32 else
            if (<) k (pow2 63) then Ty True 64 else u64

intT :: Integer -> CTy
intT ib = Ty True ib

commonTy :: CTy -> CTy -> CTy
commonTy (Ty s w) (Ty t v)
  = if (<) w v then Ty t v else
      if (<) v w then Ty s w else Ty (s && t) w

constP :: Integer -> W -> Integer -> P
constP ib w k
  = MkP
      (ELit (modI k (pow2 (wBits w)))
         (litTy ib (modI k (pow2 (wBits w)))))
      (litTy ib (modI k (pow2 (wBits w))))
      False
      (bitLenI (modI k (pow2 (wBits w))))

regP :: PCfg -> Reg -> P
regP c r
  = if pPtr c (regName r) then
      MkP (EPVar (regName r) (Ty False (cBits (regW r))))
        (promote (pib c) (Ty False (cBits (regW r))))
        False
        (wBits (regW r))
      else
      if pSgned c (regName r) && (==) (cBits (regW r)) (wBits (regW r))
        then
        MkP (EVar (regName r) (Ty True (cBits (regW r))))
          (promote (pib c) (Ty True (cBits (regW r))))
          True
          (wBits (regW r))
        else
        MkP (EVar (regName r) (Ty (pSgned c (regName r)) (cBits (regW r))))
          (promote (pib c) (Ty (pSgned c (regName r)) (cBits (regW r))))
          False
          (wBits (regW r))

regAt :: PCfg -> Reg -> Maybe Reg
regAt c r
  = if (==) (wBits (regW r)) (pVW c (regName r)) then Just r else
      Nothing

fltP :: PCfg -> Flt -> W -> P
fltP c (MkFlt s sg) w
  = regP
      (MkPCfg (pib c) (\ _ -> sg) (\ _ _ -> Nothing) (\ _ -> False)
         (\ _ _ _ -> Nothing)
         (\ _ _ _ -> False)
         (\ _ _ _ -> Nothing)
         (\ _ _ _ -> False)
         (\ _ _ -> False)
         (\ _ -> Nothing)
         (\ v -> v)
         (\ _ -> Nothing)
         (\ _ _ -> Nothing)
         (\ _ -> wBits w))
      (MkReg s w)

globP :: PCfg -> String -> W -> P
globP c nm w
  = if pSgned c nm && (==) (cBits w) (wBits w) then
      MkP (EGlob nm (Ty True (cBits w)))
        (promote (pib c) (Ty True (cBits w)))
        True
        (wBits w)
      else
      MkP (EGlob nm (Ty (pSgned c nm) (cBits w)))
        (promote (pib c) (Ty (pSgned c nm) (cBits w)))
        False
        (wBits w)

globM :: PCfg -> String -> W -> Maybe P
globM c nm w
  = if (==) (wBits w) 1 then Nothing else Just (globP c nm w)

wideTy :: Integer -> CTy
wideTy n = if (<=) n 32 then Ty False 32 else u64

modP :: COp -> Integer -> P -> P -> P
modP o n a b
  = MkP (EBin o (ECast (wideTy n) (pe a)) (ECast (wideTy n) (pe b)))
      (wideTy n)
      False
      (bits (wideTy n))

unP :: CUop -> Integer -> P -> P
unP o n a
  = MkP (EUn o (ECast (wideTy n) (pe a))) (wideTy n) False
      (bits (wideTy n))

cTyW :: Integer -> Bool
cTyW n = (==) n 8 || (==) n 16 || (==) n 32

exactP :: Integer -> Integer -> P -> P
exactP ib n a
  = if not (pneg a) && (<=) (pw a) n then a else
      if (<) n 64 && not (cTyW n) then
        MkP
          (EBin CAnd (pe a)
             (ELit ((-) (pow2 n) 1) (litTy ib ((-) (pow2 n) 1))))
          (commonTy (pt a) (litTy ib ((-) (pow2 n) 1)))
          False
          n
        else
        MkP (ECast (Ty False n) (pe a)) (promote ib (Ty False n)) False n

memP :: Integer -> Integer -> Integer -> P -> Maybe P
memP ib n na a
  = if (==) n 1 then Nothing else
      Just
        (MkP (ELoad (Ty False n) (pe (exactP ib na a)))
           (promote ib (Ty False n))
           False
           n)

isAdd :: BinOp -> Bool
isAdd Add = True
isAdd Sub = False
isAdd Mul = False
isAdd And = False
isAdd Or = False
isAdd Xor = False
isAdd UDiv = False
isAdd UMod = False
isAdd SDiv = False
isAdd SMod = False
isAdd UMulHi = False
isAdd SMulHi = False
isAdd (Fp _) = False

isSub :: BinOp -> Bool
isSub Add = False
isSub Sub = True
isSub Mul = False
isSub And = False
isSub Or = False
isSub Xor = False
isSub UDiv = False
isSub UMod = False
isSub SDiv = False
isSub SMod = False
isSub UMulHi = False
isSub SMulHi = False
isSub (Fp _) = False

isMul :: BinOp -> Bool
isMul Add = False
isMul Sub = False
isMul Mul = True
isMul And = False
isMul Or = False
isMul Xor = False
isMul UDiv = False
isMul UMod = False
isMul SDiv = False
isMul SMod = False
isMul UMulHi = False
isMul SMulHi = False
isMul (Fp _) = False

regOf :: PCfg -> Expr -> Maybe Reg
regOf _ (Const _ _) = Nothing
regOf c (RegE r) = regAt c r
regOf _ (MemE _ _) = Nothing
regOf _ (Bin _ _ _) = Nothing
regOf _ (Shift _ _ _) = Nothing
regOf _ (Rel _ _ _) = Nothing
regOf _ (Logic _ _ _) = Nothing
regOf _ (Not _) = Nothing
regOf _ (Un _ _) = Nothing
regOf _ (ZExt _ _) = Nothing
regOf _ (SExt _ _) = Nothing
regOf _ (Trunc _ _) = Nothing
regOf _ (Sel _ _ _) = Nothing
regOf _ (Unk _ _) = Nothing

cntOf :: Expr -> Maybe Integer
cntOf (Const _ k) = Just k
cntOf (RegE _) = Nothing
cntOf (MemE _ _) = Nothing
cntOf (Bin _ _ _) = Nothing
cntOf (Shift _ _ _) = Nothing
cntOf (Rel _ _ _) = Nothing
cntOf (Logic _ _ _) = Nothing
cntOf (Not _) = Nothing
cntOf (Un _ _) = Nothing
cntOf (ZExt _ _) = Nothing
cntOf (SExt _ _) = Nothing
cntOf (Trunc _ _) = Nothing
cntOf (Sel _ _ _) = Nothing
cntOf (Unk _ _) = Nothing

ptrReg :: PCfg -> Expr -> Maybe Reg
ptrReg _ (Const _ _) = Nothing
ptrReg c (RegE r) = regAt c r
ptrReg _ (MemE _ _) = Nothing
ptrReg c (Bin o a b)
  = if isAdd o || isSub o then
      maybe Nothing (\ _ -> regOf c a) (cntOf b) else Nothing
ptrReg _ (Shift _ _ _) = Nothing
ptrReg _ (Rel _ _ _) = Nothing
ptrReg _ (Logic _ _ _) = Nothing
ptrReg _ (Not _) = Nothing
ptrReg _ (Un _ _) = Nothing
ptrReg _ (ZExt _ _) = Nothing
ptrReg _ (SExt _ _) = Nothing
ptrReg _ (Trunc _ _) = Nothing
ptrReg _ (Sel _ _ _) = Nothing
ptrReg _ (Unk _ _) = Nothing

shlK :: ShOp -> Expr -> Expr -> Maybe Integer
shlK Shl a b
  = do k <- cntOf b
       if (<) k (wBits (widthOf a)) then Just (pow2 k) else Nothing
shlK Shr _ _ = Nothing
shlK Sar _ _ = Nothing

mulK :: Expr -> Maybe Integer
mulK (Const _ _) = Nothing
mulK (RegE _) = Nothing
mulK (MemE _ _) = Nothing
mulK (Bin o _ b) = if isMul o then cntOf b else Nothing
mulK (Shift o a b) = shlK o a b
mulK (Rel _ _ _) = Nothing
mulK (Logic _ _ _) = Nothing
mulK (Not _) = Nothing
mulK (Un _ _) = Nothing
mulK (ZExt _ _) = Nothing
mulK (SExt _ _) = Nothing
mulK (Trunc _ _) = Nothing
mulK (Sel _ _ _) = Nothing
mulK (Unk _ _) = Nothing

ixSc :: Expr -> Integer
ixSc t = maybe 1 id (mulK t)

signedP :: Integer -> Integer -> P -> P
signedP ib n a
  = MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n

ixIdx :: Integer -> Integer -> P -> P
ixIdx ib aw (MkP e t ng w)
  = if not ng && (<) w aw || not (cTyW aw || (==) aw 64) then
      MkP e t ng w else signedP ib aw (MkP e t ng w)

ixQ ::
    PCfg ->
      W ->
        Integer ->
          Integer -> Integer -> String -> CE -> Integer -> AtS -> P
ixQ c w k aw sc nm e o s
  = if pIxSg c k sc (wBits w) then
      MkP (EIx nm aw e sc o s (Ty True (wBits w)))
        (promote (pib c) (Ty True (wBits w)))
        True
        (wBits w)
      else
      MkP (EIx nm aw e sc o s (Ty False (wBits w)))
        (promote (pib c) (Ty False (wBits w)))
        False
        (wBits w)

ixP ::
    PCfg ->
      W ->
        Integer -> Integer -> Integer -> String -> P -> Integer -> AtS -> P
ixP c w k aw sc nm i o s
  = ixQ c w k aw sc nm (pe (ixIdx (pib c) aw i)) o s

isDeref :: AtS -> Bool
isDeref ADeref = True
isDeref (AIdx _) = False
isDeref (AFld _) = False

pixQ :: PCfg -> Reg -> W -> Integer -> CE -> P
pixQ c r w sc e
  = if pAtSg c (regName r) 0 (wBits w) then
      MkP (EPIx (regName r) (wBits (regW r)) e sc (Ty True (wBits w)))
        (promote (pib c) (Ty True (wBits w)))
        True
        (wBits w)
      else
      MkP (EPIx (regName r) (wBits (regW r)) e sc (Ty False (wBits w)))
        (promote (pib c) (Ty False (wBits w)))
        False
        (wBits w)

pixP :: PCfg -> Reg -> W -> Integer -> P -> P
pixP c r w sc i
  = pixQ c r w sc (pe (ixIdx (pib c) (wBits (regW r)) i))

ptrOff :: Expr -> Integer
ptrOff (Const _ _) = 0
ptrOff (RegE _) = 0
ptrOff (MemE _ _) = 0
ptrOff (Bin o _ b)
  = if isSub o then negate (maybe 0 id (cntOf b)) else
      maybe 0 id (cntOf b)
ptrOff (Shift _ _ _) = 0
ptrOff (Rel _ _ _) = 0
ptrOff (Logic _ _ _) = 0
ptrOff (Not _) = 0
ptrOff (Un _ _) = 0
ptrOff (ZExt _ _) = 0
ptrOff (SExt _ _) = 0
ptrOff (Trunc _ _) = 0
ptrOff (Sel _ _ _) = 0
ptrOff (Unk _ _) = 0

atP :: PCfg -> Reg -> Integer -> AtS -> W -> P
atP c r o s w
  = if pAtSg c (regName r) o (wBits w) then
      MkP (EPAt (regName r) (wBits (regW r)) o s (Ty True (wBits w)))
        (promote (pib c) (Ty True (wBits w)))
        True
        (wBits w)
      else
      MkP (EPAt (regName r) (wBits (regW r)) o s (Ty False (wBits w)))
        (promote (pib c) (Ty False (wBits w)))
        False
        (wBits w)

atR :: PCfg -> W -> Integer -> Reg -> Maybe P
atR c w o r
  = if pPtr c (regName r) then
      maybe Nothing (\ s -> Just (atP c r o s w))
        (pAt c (regName r) o (wBits w))
      else Nothing

atM :: PCfg -> W -> Expr -> Maybe P
atM c w a
  = if (==) (wBits w) 1 then Nothing else
      maybe Nothing (atR c w (ptrOff a)) (ptrReg c a)

capT :: CTy -> Integer
capT (Ty s w) = if s then (-) w 1 else w

swP :: P -> Integer
swP p = if pneg p then max 1 (pw p) else (+) (pw p) 1

sameTy :: CTy -> CTy -> Bool
sameTy (Ty s w) (Ty t v) = (==) w v && if s then t else not t

litOf :: CE -> Maybe Integer
litOf (ELit k _) = Just k
litOf (EVar _ _) = Nothing
litOf (ELoad _ _) = Nothing
litOf (EGlob _ _) = Nothing
litOf (EPVar _ _) = Nothing
litOf (EPAt _ _ _ _ _) = Nothing
litOf (EUnk _ _) = Nothing
litOf (EPIx _ _ _ _ _) = Nothing
litOf (EIx _ _ _ _ _ _ _) = Nothing
litOf (ECast _ _) = Nothing
litOf (EBin _ _ _) = Nothing
litOf (EUn _ _) = Nothing
litOf (ESel _ _ _) = Nothing

isLitE :: CE -> Bool
isLitE e = maybe False (\ _ -> True) (litOf e)

litKeep :: P -> Integer -> Bool
litKeep p k
  = not (pneg p) &&
      (<=) 0 k && (<) k (pow2 (pw p)) && (<=) (pw p) (bits (pt p))

castWP :: Integer -> P -> P
castWP w p
  = MkP (ECast (Ty False w) (pe p)) (Ty False w) False
      (if pneg p then w else min w (pw p))

widenU :: Integer -> Bool -> P -> P
widenU w chk p
  = maybe (castWP w p)
      (\ k ->
         if litKeep p k && (<=) (pw p) w && chk then
           MkP (ELit k (Ty False w)) (Ty False w) False (pw p) else
           castWP w p)
      (litOf (pe p))

widenP :: P -> P
widenP p = if sameTy (pt p) u64 then p else widenU 64 True p

widenTo :: Integer -> P -> P
widenTo nd p
  = if (<) 32 nd then widenP p else
      if not (sgn (pt p)) && (<=) 32 (bits (pt p)) then p else
        widenU 32 ((==) (bits (pt p)) 32) p

shrK :: Integer -> Integer -> P -> P
shrK ib k a
  = if (<=) (pw a) k then constP ib W32 0 else
      if (<) k (bits (pt a)) then
        MkP (EBin CShr (pe a) (ELit k (intT ib))) (pt a) False
          ((-) (pw a) k)
        else
        MkP (EBin CShr (pe (widenP a)) (ELit k (intT ib))) u64 False
          ((-) (pw a) k)

asSigned :: Integer -> Integer -> P -> P
asSigned ib n a
  = if (<=) (swP a) n && sameTy (pt a) (promote ib (Ty True n)) then
      a else
      MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n

shlP :: Integer -> Integer -> Integer -> P -> P
shlP ib n k a
  = if sameTy (pt a) (wideTy n) then
      MkP (EBin CShl (pe a) (ELit k (intT ib))) (wideTy n) False
        (bits (wideTy n))
      else
      MkP (EBin CShl (ECast (wideTy n) (pe a)) (ELit k (intT ib)))
        (wideTy n)
        False
        (bits (wideTy n))

shiftP :: Integer -> ShOp -> Integer -> Integer -> P -> Maybe P
shiftP ib Shl n k a
  = if (<=) 0 k && (<) k n then Just (shlP ib n k a) else Nothing
shiftP ib Shr n k a
  = if (<=) 0 k && (<) k n then Just (shrK ib k (exactP ib n a)) else
      Nothing
shiftP ib Sar n k a
  = if not ((==) n 1) && (<=) 0 k && (<) k n then
      Just
        (MkP (EBin CShr (pe (asSigned ib n a)) (ELit k (intT ib)))
           (promote ib (Ty True n))
           True
           (bits (promote ib (Ty True n))))
      else Nothing

isAnd :: BinOp -> Bool
isAnd Add = False
isAnd Sub = False
isAnd Mul = False
isAnd And = True
isAnd Or = False
isAnd Xor = False
isAnd UDiv = False
isAnd UMod = False
isAnd SDiv = False
isAnd SMod = False
isAnd UMulHi = False
isAnd SMulHi = False
isAnd (Fp _) = False

maskOf :: Expr -> Maybe Integer
maskOf (Const _ _) = Nothing
maskOf (RegE _) = Nothing
maskOf (MemE _ _) = Nothing
maskOf (Bin o _ b) = if isAnd o then cntOf b else Nothing
maskOf (Shift _ _ _) = Nothing
maskOf (Rel _ _ _) = Nothing
maskOf (Logic _ _ _) = Nothing
maskOf (Not _) = Nothing
maskOf (Un _ _) = Nothing
maskOf (ZExt _ _) = Nothing
maskOf (SExt _ _) = Nothing
maskOf (Trunc _ _) = Nothing
maskOf (Sel _ _ _) = Nothing
maskOf (Unk _ _) = Nothing

shiftB :: Integer -> ShOp -> Integer -> CE -> P -> Maybe P
shiftB _ Shl n b a
  = Just
      (MkP (EBin CShl (ECast (wideTy n) (pe a)) b) (wideTy n) False
         (bits (wideTy n)))
shiftB ib Shr n b a
  = Just
      (MkP (EBin CShr (ECast (wideTy n) (pe (exactP ib n a))) b)
         (wideTy n)
         False
         n)
shiftB ib Sar n b a
  = if (==) n 1 then Nothing else
      Just
        (MkP (EBin CShr (ECast (Ty True n) (pe a)) b)
           (promote ib (Ty True n))
           True
           (bits (promote ib (Ty True n))))

shiftVP ::
        Integer ->
          ShOp -> Integer -> Integer -> Integer -> P -> P -> Maybe P
shiftVP ib o n nc k c a
  = if (<=) 0 k && (<) k n then shiftB ib o n (pe (exactP ib nc c)) a
      else Nothing

shK :: ShOp -> CSh
shK Shl = CSl
shK Shr = CSr
shK Sar = CSa

shvP :: Integer -> ShOp -> Integer -> Integer -> P -> P -> P
shvP ib o n nc a c
  = MkP
      (EBin (CShv (shK o) n) (pe (exactP ib n a)) (pe (exactP ib nc c)))
      (Ty False 64)
      False
      n

shvQ :: Integer -> ShOp -> Integer -> Integer -> P -> P -> P
shvQ ib Shl n nc a c = shvP ib Shl n nc a c
shvQ ib Shr n nc a c = shvP ib Shr n nc a c
shvQ ib Sar n nc a c
  = if (==) n 1 then exactP ib n a else shvP ib Sar n nc a c

shiftE ::
       Integer ->
         ShOp ->
           Integer ->
             Integer ->
               Maybe Integer -> Maybe Integer -> Maybe P -> Maybe P -> Maybe P
shiftE ib o n nc (Just k) _ ma mc
  = do a <- ma
       maybe
         (do c <- mc
             Just (shvQ ib o n nc a c))
         Just
         (shiftP ib o n k a)
shiftE ib o n nc Nothing (Just k) ma mc
  = do a <- ma
       c <- mc
       maybe (Just (shvQ ib o n nc a c)) Just (shiftVP ib o n nc k c a)
shiftE ib o n nc Nothing Nothing ma mc
  = do a <- ma
       c <- mc
       Just (shvQ ib o n nc a c)

truthP :: Integer -> CE -> P
truthP ib e = MkP e (intT ib) False 1

relC :: RelOp -> Maybe (COp, Bool)
relC Eq = Just (CEq, False)
relC Ne = Just (CNe, False)
relC ULt = Just (CLt, False)
relC UGt = Just (CGt, False)
relC ULe = Just (CLe, False)
relC UGe = Just (CGe, False)
relC Lt = Just (CLt, True)
relC Gt = Just (CGt, True)
relC Le = Just (CLe, True)
relC Ge = Just (CGe, True)
relC (FpIs _) = Nothing

binC :: BinOp -> Maybe (COp, (Bool, Bool))
binC Add = Just (CAdd, (False, False))
binC Sub = Just (CSub, (False, False))
binC Mul = Just (CMul, (False, False))
binC And = Just (CAnd, (False, False))
binC Or = Just (COr, (False, False))
binC Xor = Just (CXor, (False, False))
binC UDiv = Just (CDiv, (True, False))
binC UMod = Just (CMod, (True, False))
binC SDiv = Just (CDiv, (True, True))
binC SMod = Just (CMod, (True, True))
binC UMulHi = Nothing
binC SMulHi = Nothing
binC (Fp _) = Nothing

divP :: COp -> Integer -> Integer -> P -> P -> P
divP o ib n a b
  = MkP (EBin o (pe (exactP ib n a)) (pe (exactP ib n b)))
      (commonTy (pt (exactP ib n a)) (pt (exactP ib n b)))
      False
      n

sdivP :: COp -> Integer -> Integer -> P -> P -> P
sdivP o ib n a b
  = MkP
      (EBin o (ECast (Ty True n) (pe a)) (ECast (Ty True n) (pe b)))
      (promote ib (Ty True n))
      True
      (bits (promote ib (Ty True n)))

natP :: COp -> P -> P -> Bool -> Integer -> P
natP o a b neg w
  = MkP (EBin o (pe a) (pe b)) (commonTy (pt a) (pt b)) neg w

wideOk :: Integer -> P -> P -> Bool
wideOk nd a b
  = not (sgn (commonTy (pt a) (pt b))) &&
      (<=) (bits (wideTy nd)) (bits (commonTy (pt a) (pt b)))

fix64 :: Integer -> P -> P
fix64 nd p
  = if sgn (pt p) && (==) (bits (pt p)) 64 then widenTo nd p else p

wideAt :: COp -> P -> P -> P
wideAt o a b
  = MkP (EBin o (pe a) (pe b)) (commonTy (pt a) (pt b)) False
      (bits (commonTy (pt a) (pt b)))

inW2 :: Integer -> COp -> P -> P -> P
inW2 nd o a b
  = if wideOk nd a b then wideAt o a b else
      if isLitE (pe a) && wideOk nd a (widenTo nd b) then
        wideAt o a (widenTo nd b) else
        if wideOk nd (widenTo nd a) b then wideAt o (widenTo nd a) b else
          if wideOk nd (widenTo nd a) (widenTo nd b) then
            wideAt o (widenTo nd a) (widenTo nd b) else modP o nd a b

inW :: Integer -> COp -> P -> P -> P
inW nd o a b = inW2 nd o (fix64 nd a) (fix64 nd b)

maskNoop :: P -> P -> Bool
maskNoop a b
  = not (pneg a) &&
      maybe False
        (\ k ->
           litKeep b k &&
             (<=) ((-) (pow2 (pw a)) 1) k && (==) ((+) k 1) (pow2 (bitLenI k)))
        (litOf (pe b))

nonnegP :: P -> P -> Bool
nonnegP a b = not (pneg a) && not (pneg b)

w1P :: P -> P -> Integer
w1P a b = (+) (max (pw a) (pw b)) 1

sgn1P :: P -> P -> Integer
sgn1P a b = (+) (max (swP a) (swP b)) 1

wAnd :: P -> P -> Integer
wAnd a b
  = if pneg a then pw b else
      if pneg b then pw a else min (pw a) (pw b)

addP :: Integer -> P -> P -> P
addP nd a b
  = if nonnegP a b && (<=) (w1P a b) (capT (commonTy (pt a) (pt b)))
      then natP CAdd a b False (w1P a b) else
      if
        sgn (commonTy (pt a) (pt b)) &&
          (<=) (sgn1P a b) (bits (commonTy (pt a) (pt b)))
        then natP CAdd a b True (sgn1P a b) else inW nd CAdd a b

subP :: Integer -> P -> P -> P
subP nd a b
  = if
      sgn (commonTy (pt a) (pt b)) &&
        (<=) (sgn1P a b) (bits (commonTy (pt a) (pt b)))
      then natP CSub a b True (sgn1P a b) else inW nd CSub a b

mulP :: Integer -> P -> P -> P
mulP nd a b
  = if
      nonnegP a b &&
        (<=) ((+) (pw a) (pw b)) (capT (commonTy (pt a) (pt b)))
      then natP CMul a b False ((+) (pw a) (pw b)) else
      if
        sgn (commonTy (pt a) (pt b)) &&
          (<=) ((+) (swP a) (swP b)) (bits (commonTy (pt a) (pt b)))
        then natP CMul a b True ((+) (swP a) (swP b)) else inW nd CMul a b

andP :: Integer -> P -> P -> P
andP nd a b
  = if not (pneg a) || not (pneg b) then
      if maskNoop a b then a else natP CAnd a b False (wAnd a b) else
      if sgn (commonTy (pt a) (pt b)) then
        natP CAnd a b True (max (swP a) (swP b)) else inW nd CAnd a b

orP :: COp -> Integer -> P -> P -> P
orP o nd a b
  = if nonnegP a b then natP o a b False (max (pw a) (pw b)) else
      if sgn (commonTy (pt a) (pt b)) then
        natP o a b True (max (swP a) (swP b)) else inW nd o a b

negP :: Integer -> P -> P
negP nd a
  = if sgn (pt a) && (<) (swP a) (bits (pt a)) then
      MkP (EUn CNeg (pe a)) (pt a) True ((+) (swP a) 1) else
      MkP (EUn CNeg (pe (widenTo nd a))) (pt (widenTo nd a)) False
        (bits (pt (widenTo nd a)))

invP :: Integer -> P -> P
invP nd a
  = if sgn (pt a) then MkP (EUn CInv (pe a)) (pt a) True (swP a) else
      MkP (EUn CInv (pe (widenTo nd a))) (pt (widenTo nd a)) False
        (bits (pt (widenTo nd a)))

bigLit :: Integer -> P -> Bool
bigLit n b
  = (<=) 8 n &&
      maybe False
        (\ k -> litKeep b k && (<=) (pow2 ((-) n 1)) (modI k (pow2 n)))
        (litOf (pe b))

negLit :: Integer -> Integer -> P -> P
negLit ib n b
  = constP ib W64
      ((-) (pow2 n) (modI (maybe 0 id (litOf (pe b))) (pow2 n)))

onesLit :: Integer -> P -> Bool
onesLit n b
  = maybe False
      (\ k -> litKeep b k && (==) (modI ((+) k 1) (pow2 n)) 0)
      (litOf (pe b))

arithP :: Integer -> COp -> Integer -> P -> P -> P
arithP ib CAdd n a b
  = if bigLit n b then subP n a (negLit ib n b) else addP n a b
arithP _ CSub n a b = subP n a b
arithP _ CMul n a b = mulP n a b
arithP _ CAnd n a b = andP n a b
arithP _ COr n a b = orP COr n a b
arithP _ CXor n a b
  = if onesLit n b then invP n a else orP CXor n a b
arithP _ CDiv n a b = modP CDiv n a b
arithP _ CMod n a b = modP CMod n a b
arithP _ CShl n a b = modP CShl n a b
arithP _ CShr n a b = modP CShr n a b
arithP _ CLt n a b = modP CLt n a b
arithP _ CLe n a b = modP CLe n a b
arithP _ CGt n a b = modP CGt n a b
arithP _ CGe n a b = modP CGe n a b
arithP _ CEq n a b = modP CEq n a b
arithP _ CNe n a b = modP CNe n a b
arithP _ CLAnd n a b = modP CLAnd n a b
arithP _ CLOr n a b = modP CLOr n a b
arithP _ (CMulHi s k) n a b = modP (CMulHi s k) n a b
arithP _ (CShv s k) n a b = modP (CShv s k) n a b
arithP _ CUdz n a b = modP CUdz n a b
arithP _ CSdz n a b = modP CSdz n a b

binP ::
     Integer -> (COp, (Bool, Bool)) -> Integer -> P -> P -> Maybe P
binP ib cb n a b
  = if fst (snd cb) then
      if snd (snd cb) then
        if (==) n 1 then Nothing else Just (sdivP (fst cb) ib n a b) else
        Just (divP (fst cb) ib n a b)
      else Just (arithP ib (fst cb) n a b)

sNum :: P -> Integer -> Bool
sNum a n = (<=) (swP a) n

sRelL :: Integer -> Integer -> P -> P -> P
sRelL ib n a b
  = if
      sNum a n &&
        sNum b n &&
          (not (pneg a) && not (pneg b) || sgn (commonTy (pt a) (pt b)))
      then a else signedP ib n a

sKeep :: Integer -> Integer -> P -> P
sKeep ib n a = if sNum a n then a else signedP ib n a

sOp :: Integer -> Integer -> P -> P -> P
sOp ib n a b
  = if
      sNum (sKeep ib n a) n &&
        sNum (sKeep ib n b) n &&
          (not (pneg (sKeep ib n a)) && not (pneg (sKeep ib n b)) ||
             sgn (commonTy (pt (sKeep ib n a)) (pt (sKeep ib n b))))
      then sKeep ib n a else sRelL ib n a b

bitP :: (Integer -> CUop) -> Integer -> Integer -> P -> P
bitP f ib n a
  = MkP (EUn (f n) (pe (exactP ib n a))) (Ty False 64) False 7

satP :: Integer -> Integer -> P -> P
satP ib n a
  = MkP (EUn (CSat n) (pe (exactP ib n a))) (Ty False 64) False n

hiH :: Integer -> Bool -> Integer -> P -> P -> P
hiH ib s n a b
  = MkP (EBin (CMulHi s n) (pe (exactP ib n a)) (pe (exactP ib n b)))
      (Ty False 64)
      False
      n

hiU :: Integer -> Integer -> P -> P -> P
hiU ib n a b
  = shrK ib n
      (exactP ib 64
         (mulP 64 (castWP 64 (exactP ib n a)) (exactP ib n b)))

hiP :: Integer -> Bool -> Integer -> P -> P -> P
hiP ib True n a b = hiH ib True n a b
hiP ib False n a b
  = if (<=) n 32 then hiU ib n a b else hiH ib False n a b

hiC :: BinOp -> Maybe Bool
hiC Add = Nothing
hiC Sub = Nothing
hiC Mul = Nothing
hiC And = Nothing
hiC Or = Nothing
hiC Xor = Nothing
hiC UDiv = Nothing
hiC UMod = Nothing
hiC SDiv = Nothing
hiC SMod = Nothing
hiC UMulHi = Just False
hiC SMulHi = Just True
hiC (Fp _) = Nothing

eqS :: COp -> Integer -> P -> P -> Bool
eqS CAdd _ _ _ = False
eqS CSub _ _ _ = False
eqS CMul _ _ _ = False
eqS CDiv _ _ _ = False
eqS CMod _ _ _ = False
eqS CShl _ _ _ = False
eqS CShr _ _ _ = False
eqS CAnd _ _ _ = False
eqS COr _ _ _ = False
eqS CXor _ _ _ = False
eqS CLt _ _ _ = False
eqS CLe _ _ _ = False
eqS CGt _ _ _ = False
eqS CGe _ _ _ = False
eqS CEq n a b
  = sNum a n && sNum b n && sgn (commonTy (pt a) (pt b))
eqS CNe n a b
  = sNum a n && sNum b n && sgn (commonTy (pt a) (pt b))
eqS CLAnd _ _ _ = False
eqS CLOr _ _ _ = False
eqS (CMulHi _ _) _ _ _ = False
eqS (CShv _ _) _ _ _ = False
eqS CUdz _ _ _ = False
eqS CSdz _ _ _ = False

relQ :: Integer -> Integer -> COp -> Bool -> P -> P -> P
relQ ib n o s a b
  = truthP ib
      (EBin o (pe (if s then sOp ib n a b else exactP ib n a))
         (pe (if s then sOp ib n b a else exactP ib n b)))

relP :: Integer -> Integer -> COp -> Bool -> P -> P -> P
relP ib n o sg a b = relQ ib n o (sg || eqS o n a b) a b

selP :: Integer -> Integer -> Integer -> P -> P -> P -> P
selP ib nd wx px pa pb
  = if not (pneg pa) && not (pneg pb) then
      MkP (ESel (pe (exactP ib wx px)) (pe pa) (pe pb))
        (commonTy (pt pa) (pt pb))
        False
        (max (pw pa) (pw pb))
      else
      MkP
        (ESel (pe (exactP ib wx px)) (pe (exactP ib nd pa))
           (pe (exactP ib nd pb)))
        (commonTy (pt (exactP ib nd pa)) (pt (exactP ib nd pb)))
        False
        nd

wB :: Expr -> Integer
wB e = wBits (widthOf e)

dLeft :: BinOp -> Integer -> Expr -> Integer
dLeft o nd b
  = if isAnd o then
      maybe nd (\ k -> if (<) 0 k then min nd (bitLenI k) else nd)
        (cntOf b)
      else nd

fltE :: PCfg -> Expr -> Maybe P
fltE c e
  = do f <- pFlt c e
       Just (fltP c f (widthOf e))

ixSub :: PCfg -> Expr -> Maybe P
ixSub c (Const w k) = prD c (wB (Const w k)) (Const w k)
ixSub c (RegE r) = prD c (wB (RegE r)) (RegE r)
ixSub c (MemE w a) = prD c (wB (MemE w a)) (MemE w a)
ixSub c (Bin o x b)
  = maybe (prD c (wB (Bin o x b)) (Bin o x b))
      (\ _ -> prD c (wB x) x)
      (mulK (Bin o x b))
ixSub c (Shift o a b)
  = maybe (prD c (wB (Shift o a b)) (Shift o a b))
      (\ _ -> prD c (wB a) a)
      (mulK (Shift o a b))
ixSub c (Rel o a b) = prD c (wB (Rel o a b)) (Rel o a b)
ixSub c (Logic o a b) = prD c (wB (Logic o a b)) (Logic o a b)
ixSub c (Not a) = prD c (wB (Not a)) (Not a)
ixSub c (Un o a) = prD c (wB (Un o a)) (Un o a)
ixSub c (ZExt w a) = prD c (wB (ZExt w a)) (ZExt w a)
ixSub c (SExt w a) = prD c (wB (SExt w a)) (SExt w a)
ixSub c (Trunc w a) = prD c (wB (Trunc w a)) (Trunc w a)
ixSub c (Sel x a b) = prD c (wB (Sel x a b)) (Sel x a b)
ixSub c (Unk w s) = prD c (wB (Unk w s)) (Unk w s)

memIx :: PCfg -> W -> Expr -> Maybe P
memIx c w (Const v k) = pIxB c k (wBits w) >>= cstB c w v k
memIx _ _ (RegE _) = Nothing
memIx _ _ (MemE _ _) = Nothing
memIx c w (Bin o t b)
  = if isAdd o && not ((==) (wBits w) 1) then
      maybe (pixM c w t b) (\ k -> ixTry c w k t) (cntOf b) else Nothing
memIx _ _ (Shift _ _ _) = Nothing
memIx _ _ (Rel _ _ _) = Nothing
memIx _ _ (Logic _ _ _) = Nothing
memIx _ _ (Not _) = Nothing
memIx _ _ (Un _ _) = Nothing
memIx _ _ (ZExt _ _) = Nothing
memIx _ _ (SExt _ _) = Nothing
memIx _ _ (Trunc _ _) = Nothing
memIx _ _ (Sel _ _ _) = Nothing
memIx _ _ (Unk _ _) = Nothing

pixTry :: PCfg -> W -> Reg -> Expr -> Maybe P
pixTry c w r t
  = if
      pPtr c (regName r) &&
        maybe False isDeref (pAt c (regName r) 0 (wBits w))
      then
      do sz <- pElem c (regName r)
         if (==) (ixSc t) sz then
           do i <- ixSub c t
              Just (pixP c r w (ixSc t) (exactP (pib c) (wB t) i))
           else
           if (==) sz 1 then
             do i <- prE c t
                Just (pixP c r w 1 (exactP (pib c) (wB t) i))
             else Nothing
      else Nothing

pixM :: PCfg -> W -> Expr -> Expr -> Maybe P
pixM c w t b
  = maybe (maybe Nothing (\ r -> pixTry c w r t) (regOf c b))
      (\ r -> pixTry c w r b)
      (regOf c t)

ixWhole :: PCfg -> W -> Integer -> Integer -> Expr -> Ix -> Maybe P
ixWhole c w k aw t (MkIx nm o s)
  = do i <- prE c t
       Just (ixP c w k aw 1 nm (exactP (pib c) aw i) o s)

andNest :: PCfg -> Integer -> Expr -> Integer -> W -> Maybe P
andNest _ _ (Const _ _) _ _ = Nothing
andNest _ _ (RegE _) _ _ = Nothing
andNest _ _ (MemE _ _) _ _ = Nothing
andNest c d (Bin o x b) m2 w
  = if isAnd o then
      maybe Nothing (\ m1 -> andFold c d x ((.&.) m1 m2) w) (cntOf b)
      else Nothing
andNest _ _ (Shift _ _ _) _ _ = Nothing
andNest _ _ (Rel _ _ _) _ _ = Nothing
andNest _ _ (Logic _ _ _) _ _ = Nothing
andNest _ _ (Not _) _ _ = Nothing
andNest _ _ (Un _ _) _ _ = Nothing
andNest _ _ (ZExt _ _) _ _ = Nothing
andNest _ _ (SExt _ _) _ _ = Nothing
andNest _ _ (Trunc _ _) _ _ = Nothing
andNest _ _ (Sel _ _ _) _ _ = Nothing
andNest _ _ (Unk _ _) _ _ = Nothing

intOp :: BinOp -> Bool
intOp Add = True
intOp Sub = True
intOp Mul = True
intOp And = True
intOp Or = True
intOp Xor = True
intOp _ = False

hasV :: Expr -> Bool
hasV (Const _ _) = True
hasV (RegE _) = True
hasV (MemE _ a) = hasV a
hasV (Bin o a b) = intOp o && hasV a && hasV b
hasV (Shift _ a b) = hasV a && hasV b
hasV (ZExt _ a) = hasV a
hasV (SExt _ a) = hasV a
hasV (Trunc _ a) = hasV a
hasV _ = False

isUDiv :: BinOp -> Bool
isUDiv UDiv = True
isUDiv _ = False

isSDiv :: BinOp -> Bool
isSDiv SDiv = True
isSDiv _ = False

isDz :: Expr -> Expr -> Expr -> Expr -> Bool
isDz x a p q
  = eqE x (Rel Eq q (Const W32 0)) &&
      eqE a (Const W32 0) && hasV p && eqW (widthOf p) W32

dzP :: COp -> Maybe P -> Maybe P -> Maybe P
dzP o mp mq
  = do pp <- mp
       pq <- mq
       Just (MkP (EBin o (pe pp) (pe pq)) (Ty False 32) False 32)

andIn :: PCfg -> Integer -> BinOp -> Expr -> Expr -> Maybe P
andIn c d o a b
  = if isAnd o then
      maybe Nothing (\ m2 -> andNest c d a m2 (widthOf b)) (cntOf b) else
      do s <- hiC o
         pa <- prD c (wB a) a
         pb <- prD c (wB a) b
         Just (hiP (pib c) s (wB a) pa pb)

divZ :: PCfg -> Expr -> Expr -> Expr -> Maybe P
divZ c x a (Bin o p q)
  = if isUDiv o && isDz x a p q then
      dzP CUdz (prD c 32 p) (prD c 32 q) else Nothing
divZ c x a (Sel y m d) = divS c x a y m d
divZ _ _ _ _ = Nothing

prMem :: PCfg -> W -> Expr -> Maybe P
prMem c w a
  = maybe
      (maybe
         (maybe (prD c (wB a) a >>= memP (pib c) (wBits w) (wB a)) Just
            (memIx c w a))
         Just
         (atM c w a))
      (\ nm -> globM c nm w)
      (do k <- cntOf a
          pSym c k (wBits w))

prBin :: PCfg -> Integer -> BinOp -> Expr -> Expr -> Maybe P
prBin c nd o a b
  = maybe
      (do cb <- binC o
          if fst (snd cb) then
            do pa <- prD c (wB a) a
               prD c (wB a) b >>= binP (pib c) cb (wB a) pa
            else
            do pa <- prD c (dLeft o (min nd (wB a)) b) a
               pb <- prD c (min nd (wB a)) b
               Just (arithP (pib c) (fst cb) (min nd (wB a)) pa pb))
      Just
      (andIn c (min nd (wB a)) o a b)

prRel :: PCfg -> RelOp -> Expr -> Expr -> Maybe P
prRel c o a b
  = do os <- relC o
       pa <- prD c (wB a) a
       pb <- prD c (wB a) b
       if snd os && (==) (wB a) 1 then Nothing else
         Just (relP (pib c) (wB a) (fst os) (snd os) pa pb)

prD :: PCfg -> Integer -> Expr -> Maybe P
prD c _ (Const w k) = Just (constP (pib c) w k)
prD c _ (RegE r)
  = maybe (maybe Nothing (\ q -> Just (regP c q)) (regAt c r)) Just
      (fltE c (RegE r))
prD c nd (Bin o a b)
  = maybe (prBin c nd o a b) Just (fltE c (Bin o a b))
prD c _ (Rel o a b)
  = maybe (prRel c o a b) Just (fltE c (Rel o a b))
prD c _ (Logic LAnd a b)
  = do pa <- prD c (wB a) a
       pb <- prD c (wB b) b
       Just
         (truthP (pib c)
            (EBin CLAnd (pe (exactP (pib c) (wB a) pa))
               (pe (exactP (pib c) (wB b) pb))))
prD c _ (Logic LOr a b)
  = do pa <- prD c (wB a) a
       pb <- prD c (wB b) b
       Just
         (truthP (pib c)
            (EBin CLOr (pe (exactP (pib c) (wB a) pa))
               (pe (exactP (pib c) (wB b) pb))))
prD c _ (Not a)
  = do pa <- prD c (wB a) a
       Just (truthP (pib c) (EUn CNot (pe (exactP (pib c) (wB a) pa))))
prD c nd (ZExt _ a)
  = if (<=) nd (wB a) then prD c nd a else
      do pa <- prD c (wB a) a
         Just (exactP (pib c) (wB a) pa)
prD c nd (Trunc w a) = maybe (prD c nd a) Just (fltE c (Trunc w a))
prD c nd (SExt _ a)
  = if (<=) nd (wB a) then prD c nd a else
      do pa <- prD c (wB a) a
         if (==) (wB a) 1 then Nothing else
           Just (asSigned (pib c) (wB a) pa)
prD c nd (Sel x a b)
  = maybe
      (do px <- prD c (wB x) x
          pa <- prD c nd a
          pb <- prD c nd b
          Just (selP (pib c) nd (wB x) px pa pb))
      Just
      (divZ c x a b)
prD c _ (MemE w a) = maybe (prMem c w a) Just (fltE c (MemE w a))
prD c _ (Shift o a e)
  = shiftE (pib c) o (wB a) (wB e) (cntOf e) (maskOf e)
      (prD c (wB a) a)
      (prD c (wB e) e)
prD c nd (Un Neg a)
  = do pa <- prD c nd a
       Just (negP nd pa)
prD c nd (Un Inv a)
  = do pa <- prD c nd a
       Just (invP nd pa)
prD c _ (Un Popcnt a)
  = do pa <- prD c (wB a) a
       Just (bitP CPop (pib c) (wB a) pa)
prD c _ (Un Ctz a)
  = do pa <- prD c (wB a) a
       Just (bitP CCtz (pib c) (wB a) pa)
prD c _ (Un Clz a)
  = do pa <- prD c (wB a) a
       Just (bitP CClz (pib c) (wB a) pa)
prD c _ (Un Sat32 a)
  = do pa <- prD c (wB a) a
       Just (satP (pib c) (wB a) pa)
prD c _ (Un (FpTo f) a) = fltE c (Un (FpTo f) a)
prD c _ (Unk _ s)
  = Just
      (MkP (EUnk s (Ty False 64)) (promote (pib c) (Ty False 64)) False
         64)

prE :: PCfg -> Expr -> Maybe P
prE c e = prD c (wB e) e

divS :: PCfg -> Expr -> Expr -> Expr -> Expr -> Expr -> Maybe P
divS c x a y m (Bin o p q)
  = if
      isSDiv o &&
        isDz x a p q &&
          eqE y (Rel Eq q (Const W32 4294967295)) &&
            eqE m (Bin Sub (Const W32 0) p)
      then dzP CSdz (prD c 32 p) (prD c 32 q) else Nothing
divS _ _ _ _ _ _ = Nothing

andFold :: PCfg -> Integer -> Expr -> Integer -> W -> Maybe P
andFold c d x k w
  = do px <- prD c (dLeft And d (Const w k)) x
       Just (arithP (pib c) CAnd d px (constP (pib c) w k))

cstAt ::
      PCfg -> W -> W -> Integer -> Integer -> Integer -> Ix -> Maybe P
cstAt c w v kb sc jj (MkIx nm o s)
  = Just
      (ixP c w kb (wBits v) sc nm
         (exactP (pib c) (wBits v) (constP (pib c) v jj))
         o
         s)

jOk :: Integer -> Integer -> Integer -> Integer -> Bool
jOk aw sz kb k
  = ((<=) 0 (divI ((-) k kb) sz) &&
       (<) (divI ((-) k kb) sz) (pow2 aw))
      && (==) ((+) kb ((*) (divI ((-) k kb) sz) sz)) k

mOk :: Integer -> Integer -> Integer -> Bool
mOk aw sz sc
  = ((<=) 0 (divI sc sz) && (<) (divI sc sz) (pow2 aw)) &&
      (==) ((*) (divI sc sz) sz) sc

cstB :: PCfg -> W -> W -> Integer -> IxB -> Maybe P
cstB c w v k (MkIxB kb sc)
  = if jOk (wBits v) sc kb k then
      pIx c kb sc (wBits w) >>= cstAt c w v kb sc (divI ((-) k kb) sc)
      else Nothing

ixAt :: PCfg -> W -> Integer -> Integer -> Expr -> Ix -> Maybe P
ixAt c w k aw t (MkIx nm o s)
  = do i <- ixSub c t
       Just (ixP c w k aw (ixSc t) nm (exactP (pib c) aw i) o s)

mulIx :: Integer -> Integer -> W -> Integer -> P -> P
mulIx ib aw v m (MkP e t ng w)
  = mulP aw (MkP e t ng w) (constP ib v m)

ixAtM ::
      PCfg -> W -> Integer -> Integer -> Expr -> Integer -> Ix -> Maybe P
ixAtM c w k aw t m (MkIx nm o s)
  = do i <- ixSub c t
       Just
         (ixP c w k aw (divI (ixSc t) m) nm
            (exactP (pib c) aw (mulIx (pib c) aw (widthOf t) m i))
            o
            s)

ixMul ::
      PCfg -> W -> Integer -> Integer -> Expr -> Integer -> Maybe P
ixMul c w k aw t m
  = if not ((==) aw 1) && (==) (ixSc t) ((*) (divI (ixSc t) m) m)
      then pIx c k (divI (ixSc t) m) (wBits w) >>= ixAtM c w k aw t m
      else Nothing

ixMuls :: PCfg -> W -> Integer -> Integer -> Expr -> Maybe P
ixMuls c w k aw t
  = maybe (maybe (ixMul c w k aw t 8) Just (ixMul c w k aw t 4)) Just
      (ixMul c w k aw t 2)

offI :: Integer -> Integer -> W -> Integer -> P -> P
offI ib aw v jj (MkP e t ng w)
  = addP aw (MkP e t ng w) (constP ib v jj)

offMI :: Integer -> Integer -> W -> Integer -> Integer -> P -> P
offMI ib aw v m jj (MkP e t ng w)
  = addP aw (mulP aw (MkP e t ng w) (constP ib v m)) (constP ib v jj)

ixOffAt ::
        PCfg ->
          W ->
            Integer -> Integer -> Expr -> Integer -> Integer -> Ix -> Maybe P
ixOffAt c w kb aw t sz jj (MkIx nm o s)
  = do i <- ixSub c t
       Just
         (ixP c w kb aw sz nm
            (exactP (pib c) aw (offI (pib c) aw (widthOf t) jj i))
            o
            s)

ixOffAtM ::
         PCfg ->
           W ->
             Integer ->
               Integer -> Expr -> Integer -> Integer -> Integer -> Ix -> Maybe P
ixOffAtM c w kb aw t sz m jj (MkIx nm o s)
  = do i <- ixSub c t
       Just
         (ixP c w kb aw sz nm
            (exactP (pib c) aw (offMI (pib c) aw (widthOf t) m jj i))
            o
            s)

ixOffOk ::
        Integer -> Integer -> Integer -> Integer -> Integer -> Bool
ixOffOk aw sz sc kb k = jOk aw sz kb k && mOk aw sz sc

ixOffB :: PCfg -> W -> Integer -> Integer -> Expr -> IxB -> Maybe P
ixOffB c w k aw t (MkIxB kb sz)
  = if ixOffOk aw sz (ixSc t) kb k then
      do ix <- pIx c kb sz (wBits w)
         if (==) (ixSc t) sz then
           ixOffAt c w kb aw t sz (divI ((-) k kb) sz) ix else
           ixOffAtM c w kb aw t sz (divI (ixSc t) sz) (divI ((-) k kb) sz) ix
      else Nothing

ixOff :: PCfg -> W -> Integer -> Integer -> Expr -> Maybe P
ixOff c w k aw t = pIxB c k (wBits w) >>= ixOffB c w k aw t

ixTry :: PCfg -> W -> Integer -> Expr -> Maybe P
ixTry c w k t
  = maybe
      (maybe (maybe (ixOff c w k (wB t) t) Just (ixMuls c w k (wB t) t))
         (ixWhole c w k (wB t) t)
         (pIx c k 1 (wBits w)))
      (ixAt c w k (wB t) t)
      (pIx c k (ixSc t) (wBits w))

normOff :: Integer -> Integer -> Integer
normOff aw k
  = if (<=) (pow2 ((-) aw 1)) k then (-) k (pow2 aw) else k

stepJ :: String -> Integer -> Integer -> Integer -> Maybe PE
stepJ q aw k sz
  = if (<) 0 sz && (==) (modI k sz) 0 then
      Just (PStep q aw (divI k sz) sz) else Nothing

stepP :: PCfg -> String -> Reg -> Integer -> Maybe PE
stepP c p q k
  = if (==) k 0 then Just (PVar (regName q)) else
      maybe Nothing
        (stepJ (regName q) (wBits (regW q)) (normOff (wBits (regW q)) k))
        (pElem c p)

castPE :: PCfg -> String -> Expr -> Maybe PE
castPE c p e
  = do a <- prE c e
       Just (PCast (pPTy c p) (wB e) (pe (exactP (pib c) (wB e) a)))

prP :: PCfg -> String -> Expr -> Maybe PE
prP c p e
  = maybe (castPE c p e) Just
      (do q <- ptrReg c e
          if pSame c p (regName q) then stepP c p q (ptrOff e) else Nothing)

