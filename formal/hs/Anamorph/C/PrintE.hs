module Anamorph.C.PrintE where

import           Anamorph.C.Syntax
  ( CE(EBin, ECast, ELit, ELoad, ESel, EUn, EVar)
  , COp
        ( CAdd, CAnd, CDiv, CEq, CGe, CGt, CLAnd, CLe, CLOr, CLt, CMod, CMul, CNe, COr, CShl, CShr,
          CSub, CXor )
  , CTy(Ty, bits)
  , CUop(CInv, CNeg, CNot)
  )
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(regName, regW)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W1, W16, W32, W64, W8)
  , widthOf
  )
import           Anamorph.Prim.GHC (modI, pow2)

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

data PCfg = MkPCfg{pib :: Integer, pSgned :: String -> Bool}

promote :: Integer -> CTy -> CTy
promote ib (Ty s w) = if (<) w ib then Ty True ib else Ty s w

u64 :: CTy
u64 = Ty False 64

litTy :: Integer -> Integer -> CTy
litTy ib k
  = if (<) k (pow2 ((-) ib 1)) then Ty True ib else
      if (<) k (pow2 ib) then Ty False ib else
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
      (wBits w)

regP :: PCfg -> Reg -> P
regP c r
  = if pSgned c (regName r) && (==) (cBits (regW r)) (wBits (regW r))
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

exactP :: Integer -> Integer -> P -> P
exactP ib n a
  = if not (pneg a) && (<=) (pw a) n then a else
      if (==) n 1 then
        MkP (EBin CAnd (pe a) (ELit 1 (intT ib)))
          (commonTy (pt a) (intT ib))
          False
          1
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

shiftP :: Integer -> ShOp -> Integer -> Integer -> P -> Maybe P
shiftP ib Shl n k a
  = if (<=) 0 k && (<) k n then
      Just
        (MkP (EBin CShl (ECast (wideTy n) (pe a)) (ELit k (intT ib)))
           (wideTy n)
           False
           (bits (wideTy n)))
      else Nothing
shiftP ib Shr n k a
  = if (<=) 0 k && (<) k n then
      Just
        (MkP
           (EBin CShr (ECast (wideTy n) (pe (exactP ib n a)))
              (ELit k (intT ib)))
           (wideTy n)
           False
           n)
      else Nothing
shiftP ib Sar n k a
  = if not ((==) n 1) && (<=) 0 k && (<) k n then
      Just
        (MkP (EBin CShr (ECast (Ty True n) (pe a)) (ELit k (intT ib)))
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

shiftE ::
       Integer ->
         ShOp ->
           Integer ->
             Integer ->
               Maybe Integer -> Maybe Integer -> Maybe P -> Maybe P -> Maybe P
shiftE ib o n _ (Just k) _ ma _ = ma >>= shiftP ib o n k
shiftE ib o n nc Nothing (Just k) ma mc
  = do a <- ma
       c <- mc
       shiftVP ib o n nc k c a
shiftE _ _ _ _ Nothing Nothing _ _ = Nothing

signedP :: Integer -> Integer -> P -> P
signedP ib n a
  = MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n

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
  = MkP
      (EBin o (ECast (wideTy n) (pe (exactP ib n a)))
         (ECast (wideTy n) (pe (exactP ib n b))))
      (wideTy n)
      False
      n

sdivP :: COp -> Integer -> Integer -> P -> P -> P
sdivP o ib n a b
  = MkP
      (EBin o (ECast (Ty True n) (pe a)) (ECast (Ty True n) (pe b)))
      (promote ib (Ty True n))
      True
      (bits (promote ib (Ty True n)))

binP ::
     Integer -> (COp, (Bool, Bool)) -> Integer -> P -> P -> Maybe P
binP ib cb n a b
  = if fst (snd cb) then
      if snd (snd cb) then
        if (==) n 1 then Nothing else Just (sdivP (fst cb) ib n a b) else
        Just (divP (fst cb) ib n a b)
      else Just (modP (fst cb) n a b)

relP :: Integer -> Integer -> COp -> Bool -> P -> P -> P
relP ib n o sg a b
  = if sg then
      truthP ib (EBin o (pe (signedP ib n a)) (pe (signedP ib n b))) else
      truthP ib (EBin o (pe (exactP ib n a)) (pe (exactP ib n b)))

prE :: PCfg -> Expr -> Maybe P
prE c (Const w k) = Just (constP (pib c) w k)
prE c (RegE r) = Just (regP c r)
prE c (Bin o a b)
  = do cb <- binC o
       pa <- prE c a
       prE c b >>= binP (pib c) cb (wBits (widthOf a)) pa
prE c (Rel o a b)
  = do os <- relC o
       pa <- prE c a
       pb <- prE c b
       if snd os && (==) (wBits (widthOf a)) 1 then Nothing else
         Just (relP (pib c) (wBits (widthOf a)) (fst os) (snd os) pa pb)
prE c (Logic LAnd a b)
  = do pa <- prE c a
       pb <- prE c b
       Just
         (truthP (pib c)
            (EBin CLAnd (pe (exactP (pib c) (wBits (widthOf a)) pa))
               (pe (exactP (pib c) (wBits (widthOf b)) pb))))
prE c (Logic LOr a b)
  = do pa <- prE c a
       pb <- prE c b
       Just
         (truthP (pib c)
            (EBin CLOr (pe (exactP (pib c) (wBits (widthOf a)) pa))
               (pe (exactP (pib c) (wBits (widthOf b)) pb))))
prE c (Not a)
  = do pa <- prE c a
       Just
         (truthP (pib c)
            (EUn CNot (pe (exactP (pib c) (wBits (widthOf a)) pa))))
prE c (ZExt _ a)
  = do pa <- prE c a
       Just (exactP (pib c) (wBits (widthOf a)) pa)
prE c (Trunc _ a) = prE c a
prE c (SExt _ a)
  = do pa <- prE c a
       if (==) (wBits (widthOf a)) 1 then Nothing else
         Just (signedP (pib c) (wBits (widthOf a)) pa)
prE c (Sel x a b)
  = do px <- prE c x
       pa <- prE c a
       pb <- prE c b
       Just
         (MkP
            (ESel (pe (exactP (pib c) (wBits (widthOf x)) px))
               (pe (exactP (pib c) (wBits (widthOf a)) pa))
               (pe (exactP (pib c) (wBits (widthOf a)) pb)))
            (commonTy (pt (exactP (pib c) (wBits (widthOf a)) pa))
               (pt (exactP (pib c) (wBits (widthOf a)) pb)))
            False
            (wBits (widthOf a)))
prE c (MemE w a)
  = prE c a >>= memP (pib c) (wBits w) (wBits (widthOf a))
prE c (Shift o a e)
  = shiftE (pib c) o (wBits (widthOf a)) (wBits (widthOf e))
      (cntOf e)
      (maskOf e)
      (prE c a)
      (prE c e)
prE c (Un Neg a)
  = do pa <- prE c a
       Just (unP CNeg (wBits (widthOf a)) pa)
prE c (Un Inv a)
  = do pa <- prE c a
       Just (unP CInv (wBits (widthOf a)) pa)
prE _ (Un Popcnt _) = Nothing
prE _ (Un Ctz _) = Nothing
prE _ (Un Clz _) = Nothing
prE _ (Un Sat32 _) = Nothing
prE _ (Un (FpTo _) _) = Nothing
prE _ (Unk _ _) = Nothing

