-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The printer of the IR's expressions as C (plan 0.16, section 4, C6b),
-- from the typed IR: each expression of width n to a C expression (and
-- its type, and a bound on its number: not negative and below 2^w, or
-- negative allowed within w bits as a signed number) whose number, modulo
-- 2^n, is the IR's value, with no undefined behaviour
-- (Anamorph.C.PrintE.Sound). The printer's choices are its configuration:
-- the width of int, how each variable is declared. What it does not print
-- yet is Nothing (the Haskell's printer prints it).
module Anamorph.C.PrintE where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.C.Syntax
open import Anamorph.Prim using (pow2; ltI; leI; eqI; subI; modI)

-- ---------------------------------------------------------------------------
-- Widths

wBits : W → Integer
wBits W1  = 1
wBits W8  = 8
wBits W16 = 16
wBits W32 = 32
wBits W64 = 64
{-# COMPILE AGDA2HS wBits #-}

-- The C type a variable of a width is declared with: the narrowest of 8,
-- 16, 32, 64 bits that holds it.
cBits : W → Integer
cBits W1  = 8
cBits W8  = 8
cBits W16 = 16
cBits W32 = 32
cBits W64 = 64
{-# COMPILE AGDA2HS cBits #-}

-- ---------------------------------------------------------------------------
-- What is printed

-- A C expression, its type, and a bound on its number: not negative and
-- below 2^pw, or (pneg) within pw bits as a signed number.
record P : Set where
  no-eta-equality
  pattern
  constructor MkP
  field
    pe   : CE
    pt   : CTy
    pneg : Bool
    pw   : Integer
open P public
{-# COMPILE AGDA2HS P #-}

-- How the printer prints: int's width, and whether a variable is declared
-- signed.
record PCfg : Set where
  no-eta-equality
  pattern
  constructor MkPCfg
  field
    pib    : Integer
    pSgned : String → Bool
open PCfg public
{-# COMPILE AGDA2HS PCfg #-}

-- The promotions (Anamorph.C.Int's prom).
promote : Integer → CTy → CTy
promote ib (Ty s w) = if ltI w ib then Ty True ib else Ty s w
{-# COMPILE AGDA2HS promote #-}

u64 : CTy
u64 = Ty False 64
{-# COMPILE AGDA2HS u64 #-}

-- The literal of a value below 2^64: the first of int, unsigned (no
-- suffix, u), long long, unsigned long long (LL, ULL) that holds it.
litTy : Integer → Integer → CTy
litTy ib k =
  if ltI k (pow2 (subI ib 1)) then Ty True ib
  else if ltI k (pow2 ib) then Ty False ib
  else if ltI k (pow2 63) then Ty True 64
  else u64
{-# COMPILE AGDA2HS litTy #-}

intT : Integer → CTy
intT ib = Ty True ib
{-# COMPILE AGDA2HS intT #-}

-- The usual arithmetic conversions (Anamorph.C.Int's common).
commonTy : CTy → CTy → CTy
commonTy (Ty s w) (Ty t v) = if ltI w v then Ty t v else if ltI v w then Ty s w else Ty (s && t) w
{-# COMPILE AGDA2HS commonTy #-}

-- ---------------------------------------------------------------------------
-- The pieces

-- A constant: its value at its width, as a literal.
constP : Integer → W → Integer → P
constP ib w k = MkP (ELit (modI k (pow2 (wBits w))) (litTy ib (modI k (pow2 (wBits w)))))
                    (litTy ib (modI k (pow2 (wBits w)))) False (wBits w)
{-# COMPILE AGDA2HS constP #-}

-- A register: its variable, declared of its C width; one declared signed
-- of that whole width may read negative.
regP : PCfg → Reg → P
regP c r =
  if pSgned c (regName r) && eqI (cBits (regW r)) (wBits (regW r))
  then MkP (EVar (regName r) (Ty True (cBits (regW r)))) (promote (pib c) (Ty True (cBits (regW r)))) True (wBits (regW r))
  else MkP (EVar (regName r) (Ty (pSgned c (regName r)) (cBits (regW r))))
           (promote (pib c) (Ty (pSgned c (regName r)) (cBits (regW r)))) False (wBits (regW r))
{-# COMPILE AGDA2HS regP #-}

-- The unsigned type an operation of width n computes in: of 32 bits, or
-- 64 for a wider width (arithmetic modulo 2^32 or 2^64, the low n bits
-- right; never undefined).
wideTy : Integer → CTy
wideTy n = if leI n 32 then Ty False 32 else u64
{-# COMPILE AGDA2HS wideTy #-}

-- An operator whose low n bits depend only on its operands' low n bits,
-- in that type.
modP : COp → Integer → P → P → P
modP o n a b = MkP (EBin o (ECast (wideTy n) (pe a)) (ECast (wideTy n) (pe b))) (wideTy n) False (bits (wideTy n))
{-# COMPILE AGDA2HS modP #-}

-- A unary operator whose low n bits depend only on its operand's (-, ~),
-- in that type.
unP : CUop → Integer → P → P
unP o n a = MkP (EUn o (ECast (wideTy n) (pe a))) (wideTy n) False (bits (wideTy n))
{-# COMPILE AGDA2HS unP #-}

-- The value itself (for an operator that reads all of it): as it is where
-- the bound says it is; else converted to the unsigned type of the width
-- (one bit: the low bit taken).
exactP : Integer → Integer → P → P
exactP ib n a =
  if not (pneg a) && leI (pw a) n then a
  else if eqI n 1 then MkP (EBin CAnd (pe a) (ELit 1 (intT ib))) (commonTy (pt a) (intT ib)) False 1
  else MkP (ECast (Ty False n) (pe a)) (promote ib (Ty False n)) False n
{-# COMPILE AGDA2HS exactP #-}

-- A load of n bits (8 or more) at the address's exact value, in the
-- unsigned type of the width.
memP : Integer → Integer → Integer → P → Maybe P
memP ib n na a =
  if eqI n 1 then Nothing
  else Just (MkP (ELoad (Ty False n) (pe (exactP ib na a))) (promote ib (Ty False n)) False n)
{-# COMPILE AGDA2HS memP #-}

-- A shift's count, if a constant.
cntOf : Expr → Maybe Integer
cntOf (Const _ k)   = Just k
cntOf (RegE _)      = Nothing
cntOf (MemE _ _)    = Nothing
cntOf (Bin _ _ _)   = Nothing
cntOf (Shift _ _ _) = Nothing
cntOf (Rel _ _ _)   = Nothing
cntOf (Logic _ _ _) = Nothing
cntOf (Not _)       = Nothing
cntOf (Un _ _)      = Nothing
cntOf (ZExt _ _)    = Nothing
cntOf (SExt _ _)    = Nothing
cntOf (Trunc _ _)   = Nothing
cntOf (Sel _ _ _)   = Nothing
cntOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS cntOf #-}

-- A shift by a constant count below the width n (C's shift by the width
-- or more is undefined): << of the operand in the unsigned type of 32 or
-- 64 bits, >> of its exact value there; the arithmetic >> of the value as
-- a signed number of the width (of 8 bits or more), in its promoted type.
shiftP : Integer → ShOp → Integer → Integer → P → Maybe P
shiftP ib Shl n k a =
  if leI 0 k && ltI k n then Just (MkP (EBin CShl (ECast (wideTy n) (pe a)) (ELit k (intT ib))) (wideTy n) False (bits (wideTy n)))
  else Nothing
shiftP ib Shr n k a =
  if leI 0 k && ltI k n then Just (MkP (EBin CShr (ECast (wideTy n) (pe (exactP ib n a))) (ELit k (intT ib))) (wideTy n) False n)
  else Nothing
shiftP ib Sar n k a =
  if not (eqI n 1) && (leI 0 k && ltI k n)
  then Just (MkP (EBin CShr (ECast (Ty True n) (pe a)) (ELit k (intT ib))) (promote ib (Ty True n)) True (bits (promote ib (Ty True n))))
  else Nothing
{-# COMPILE AGDA2HS shiftP #-}

-- A count of the form c & k (k a constant): its mask k, which bounds it.
isAnd : BinOp → Bool
isAnd Add    = False
isAnd Sub    = False
isAnd Mul    = False
isAnd And    = True
isAnd Or     = False
isAnd Xor    = False
isAnd UDiv   = False
isAnd UMod   = False
isAnd SDiv   = False
isAnd SMod   = False
isAnd UMulHi = False
isAnd SMulHi = False
isAnd (Fp _) = False
{-# COMPILE AGDA2HS isAnd #-}

maskOf : Expr → Maybe Integer
maskOf (Const _ _)   = Nothing
maskOf (RegE _)      = Nothing
maskOf (MemE _ _)    = Nothing
maskOf (Bin o _ b)   = if isAnd o then cntOf b else Nothing
maskOf (Shift _ _ _) = Nothing
maskOf (Rel _ _ _)   = Nothing
maskOf (Logic _ _ _) = Nothing
maskOf (Not _)       = Nothing
maskOf (Un _ _)      = Nothing
maskOf (ZExt _ _)    = Nothing
maskOf (SExt _ _)    = Nothing
maskOf (Trunc _ _)   = Nothing
maskOf (Sel _ _ _)   = Nothing
maskOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS maskOf #-}

-- A shift by a printed count b, its value below the width n (as
-- shiftP's, with b in place of the literal).
shiftB : Integer → ShOp → Integer → CE → P → Maybe P
shiftB _  Shl n b a = Just (MkP (EBin CShl (ECast (wideTy n) (pe a)) b) (wideTy n) False (bits (wideTy n)))
shiftB ib Shr n b a = Just (MkP (EBin CShr (ECast (wideTy n) (pe (exactP ib n a))) b) (wideTy n) False n)
shiftB ib Sar n b a =
  if eqI n 1 then Nothing
  else Just (MkP (EBin CShr (ECast (Ty True n) (pe a)) b) (promote ib (Ty True n)) True (bits (promote ib (Ty True n))))
{-# COMPILE AGDA2HS shiftB #-}

-- A shift by a count masked by k below the width n (so the count is):
-- the count's exact value (of its width nc).
shiftVP : Integer → ShOp → Integer → Integer → Integer → P → P → Maybe P
shiftVP ib o n nc k c a = if leI 0 k && ltI k n then shiftB ib o n (pe (exactP ib nc c)) a else Nothing
{-# COMPILE AGDA2HS shiftVP #-}

-- A shift: by a constant count, or by a masked one.
shiftE : Integer → ShOp → Integer → Integer → Maybe Integer → Maybe Integer → Maybe P → Maybe P → Maybe P
shiftE ib o n _  (Just k) _        ma _  = ma >>= λ a → shiftP ib o n k a
shiftE ib o n nc Nothing  (Just k) ma mc = ma >>= λ a → mc >>= λ c → shiftVP ib o n nc k c a
shiftE _  _ _ _  Nothing  Nothing  _  _  = Nothing
{-# COMPILE AGDA2HS shiftE #-}

-- The value as a signed number of the width (8 bits or more): converted to
-- the signed type of the width.
signedP : Integer → Integer → P → P
signedP ib n a = MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n
{-# COMPILE AGDA2HS signedP #-}

-- (a comparison or a truth: int, 0 or 1)
truthP : Integer → CE → P
truthP ib e = MkP e (intT ib) False 1
{-# COMPILE AGDA2HS truthP #-}

-- (the C operator of a comparison, and whether it reads the values as
-- signed)
relC : RelOp → Maybe (COp × Bool)
relC Eq  = Just (CEq , False)
relC Ne  = Just (CNe , False)
relC ULt = Just (CLt , False)
relC UGt = Just (CGt , False)
relC ULe = Just (CLe , False)
relC UGe = Just (CGe , False)
relC Lt  = Just (CLt , True)
relC Gt  = Just (CGt , True)
relC Le  = Just (CLe , True)
relC Ge  = Just (CGe , True)
relC (FpIs _) = Nothing
{-# COMPILE AGDA2HS relC #-}

-- (each operator's C operator, and its kind: modulo 2^n, an unsigned
-- division, a signed one)
binC : BinOp → Maybe (COp × (Bool × Bool))
binC Add    = Just (CAdd , (False , False))
binC Sub    = Just (CSub , (False , False))
binC Mul    = Just (CMul , (False , False))
binC And    = Just (CAnd , (False , False))
binC Or     = Just (COr , (False , False))
binC Xor    = Just (CXor , (False , False))
binC UDiv   = Just (CDiv , (True , False))
binC UMod   = Just (CMod , (True , False))
binC SDiv   = Just (CDiv , (True , True))
binC SMod   = Just (CMod , (True , True))
binC UMulHi = Nothing
binC SMulHi = Nothing
binC (Fp _) = Nothing
{-# COMPILE AGDA2HS binC #-}

-- An unsigned quotient or remainder: of the exact values, in the unsigned
-- type of 32 or 64 bits (below 2^n; by zero undefined, as the IR's).
divP : COp → Integer → Integer → P → P → P
divP o ib n a b = MkP (EBin o (ECast (wideTy n) (pe (exactP ib n a))) (ECast (wideTy n) (pe (exactP ib n b)))) (wideTy n) False n
{-# COMPILE AGDA2HS divP #-}

-- A signed quotient or remainder: of the values as signed numbers of the
-- width (8 bits or more), in its promoted type (C's / and % truncate, as
-- the IR's).
sdivP : COp → Integer → Integer → P → P → P
sdivP o ib n a b = MkP (EBin o (ECast (Ty True n) (pe a)) (ECast (Ty True n) (pe b))) (promote ib (Ty True n)) True (bits (promote ib (Ty True n)))
{-# COMPILE AGDA2HS sdivP #-}

binP : Integer → COp × (Bool × Bool) → Integer → P → P → Maybe P
binP ib cb n a b =
  if fst (snd cb)
  then (if snd (snd cb) then (if eqI n 1 then Nothing else Just (sdivP (fst cb) ib n a b)) else Just (divP (fst cb) ib n a b))
  else Just (modP (fst cb) n a b)
{-# COMPILE AGDA2HS binP #-}

-- (a comparison of two printed operands of width n)
relP : Integer → Integer → COp → Bool → P → P → P
relP ib n o sg a b =
  if sg then truthP ib (EBin o (pe (signedP ib n a)) (pe (signedP ib n b)))
  else truthP ib (EBin o (pe (exactP ib n a)) (pe (exactP ib n b)))
{-# COMPILE AGDA2HS relP #-}

-- An expression, printed.
prE : PCfg → Expr → Maybe P
prE c (Const w k)     = Just (constP (pib c) w k)
prE c (RegE r)        = Just (regP c r)
prE c (Bin o a b)     =
  binC o >>= λ cb → prE c a >>= λ pa → prE c b >>= λ pb → binP (pib c) cb (wBits (widthOf a)) pa pb
prE c (Rel o a b)     =
  relC o >>= λ os → prE c a >>= λ pa → prE c b >>= λ pb →
    (if snd os && eqI (wBits (widthOf a)) 1 then Nothing
     else Just (relP (pib c) (wBits (widthOf a)) (fst os) (snd os) pa pb))
prE c (Logic LAnd a b) =
  prE c a >>= λ pa → prE c b >>= λ pb →
    Just (truthP (pib c) (EBin CLAnd (pe (exactP (pib c) (wBits (widthOf a)) pa)) (pe (exactP (pib c) (wBits (widthOf b)) pb))))
prE c (Logic LOr a b) =
  prE c a >>= λ pa → prE c b >>= λ pb →
    Just (truthP (pib c) (EBin CLOr (pe (exactP (pib c) (wBits (widthOf a)) pa)) (pe (exactP (pib c) (wBits (widthOf b)) pb))))
prE c (Not a)         = prE c a >>= λ pa → Just (truthP (pib c) (EUn CNot (pe (exactP (pib c) (wBits (widthOf a)) pa))))
prE c (ZExt _ a)      = prE c a >>= λ pa → Just (exactP (pib c) (wBits (widthOf a)) pa)
prE c (Trunc _ a)     = prE c a
prE c (SExt _ a)      =
  prE c a >>= λ pa → if eqI (wBits (widthOf a)) 1 then Nothing else Just (signedP (pib c) (wBits (widthOf a)) pa)
prE c (Sel x a b)     =
  prE c x >>= λ px → prE c a >>= λ pa → prE c b >>= λ pb →
    Just (MkP (ESel (pe (exactP (pib c) (wBits (widthOf x)) px)) (pe (exactP (pib c) (wBits (widthOf a)) pa)) (pe (exactP (pib c) (wBits (widthOf a)) pb)))
              (commonTy (pt (exactP (pib c) (wBits (widthOf a)) pa)) (pt (exactP (pib c) (wBits (widthOf a)) pb)))
              False (wBits (widthOf a)))
prE c (MemE w a)      = prE c a >>= λ pa → memP (pib c) (wBits w) (wBits (widthOf a)) pa
prE c (Shift o a e)   = shiftE (pib c) o (wBits (widthOf a)) (wBits (widthOf e)) (cntOf e) (maskOf e) (prE c a) (prE c e)
prE c (Un Neg a)      = prE c a >>= λ pa → Just (unP CNeg (wBits (widthOf a)) pa)
prE c (Un Inv a)      = prE c a >>= λ pa → Just (unP CInv (wBits (widthOf a)) pa)
prE _ (Un Popcnt _)   = Nothing
prE _ (Un Ctz _)      = Nothing
prE _ (Un Clz _)      = Nothing
prE _ (Un Sat32 _)    = Nothing
prE _ (Un (FpTo _) _) = Nothing
prE _ (Unk _ _)       = Nothing
{-# COMPILE AGDA2HS prE #-}
