-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The printer of the IR's expressions as C,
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
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.C.Syntax
open import Anamorph.Prim using (pow2; ltI; leI; eqI; subI; negI; andI; modI; divI; mulI; addI; minI; maxI; bitLenI)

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

-- An indexed load at a fixed address, as the printer reads it: the name of
-- the object (an array, records), the offset of the load from its
-- address, and how it reads (nm[i], nm[i].f).
data Ix : Set where
  MkIx : String → Integer → AtS → Ix
{-# COMPILE AGDA2HS Ix deriving (Eq, Show) #-}

-- Where an address may lie in an object the configuration names: the
-- address the object's elements start at and the size of its steps. Only a
-- hint: the printer checks that the address is a whole number of steps on
-- from there, and asks 'pIx' for that address.
data IxB : Set where
  MkIxB : Integer → Integer → IxB
{-# COMPILE AGDA2HS IxB deriving (Eq, Show) #-}

-- A float's bits (or a value computed of floats), as the float printer
-- prints them: its text and whether that has a signed type.
data Flt : Set where
  MkFlt : String → Bool → Flt
{-# COMPILE AGDA2HS Flt deriving (Eq, Show) #-}

-- How the printer prints: int's width, whether a variable is declared
-- signed, the object in memory a name is (at an address, of so many
-- bits: a global variable declared so, a device register), and whether a
-- variable is declared a pointer, and what it points at: at an offset, of
-- so many bits, how it is read (*v, v[j], v->f) and whether signed; and
-- the indexed loads at a fixed address (of the address, the scale and the
-- bits); and of what a pointer variable is given: whether another points
-- at the same, the size its steps are (if they are), its type's text.
record PCfg : Set where
  no-eta-equality
  pattern
  constructor MkPCfg
  field
    pib    : Integer
    pSgned : String → Bool
    pSym   : Integer → Integer → Maybe String
    pPtr   : String → Bool
    pAt    : String → Integer → Integer → Maybe AtS
    pAtSg  : String → Integer → Integer → Bool
    pIx    : Integer → Integer → Integer → Maybe Ix
    pIxSg  : Integer → Integer → Integer → Bool
    pSame  : String → String → Bool
    pElem  : String → Maybe Integer
    pPTy   : String → String
    pFlt   : Expr → Maybe Flt
    pIxB   : Integer → Integer → Maybe IxB
    -- the bits of the register each variable holds (a register read at
    -- another width is not printed: `regAt`)
    pVW    : String → Integer
open PCfg public
{-# COMPILE AGDA2HS PCfg #-}

-- The promotions (Anamorph.C.Int's prom).
promote : Integer → CTy → CTy
promote ib (Ty s w) = if ltI w ib then Ty True ib else Ty s w
{-# COMPILE AGDA2HS promote #-}

u64 : CTy
u64 = Ty False 64
{-# COMPILE AGDA2HS u64 #-}

-- The literal of a value below 2^64: the type C gives the hexadecimal
-- constant, the first of int, unsigned, long and unsigned long of 32
-- bits (where int has fewer), long long, unsigned long long that holds
-- it.
litTy : Integer → Integer → CTy
litTy ib k =
  if ltI k (pow2 (subI ib 1)) then Ty True ib
  else if ltI k (pow2 ib) then Ty False ib
  else if ltI ib 32 && ltI k (pow2 31) then Ty True 32
  else if ltI ib 32 && ltI k (pow2 32) then Ty False 32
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

-- A constant: its value at its width, as a literal (below 2^ its bit length).
constP : Integer → W → Integer → P
constP ib w k = MkP (ELit (modI k (pow2 (wBits w))) (litTy ib (modI k (pow2 (wBits w)))))
                    (litTy ib (modI k (pow2 (wBits w)))) False (bitLenI (modI k (pow2 (wBits w))))
{-# COMPILE AGDA2HS constP #-}

-- A register: its variable, declared of its C width; one declared signed
-- of that whole width may read negative; one declared a pointer is read
-- as the unsigned number of its address.
regP : PCfg → Reg → P
regP c r =
  if pPtr c (regName r)
  then MkP (EPVar (regName r) (Ty False (cBits (regW r)))) (promote (pib c) (Ty False (cBits (regW r)))) False (wBits (regW r))
  else if pSgned c (regName r) && eqI (cBits (regW r)) (wBits (regW r))
  then MkP (EVar (regName r) (Ty True (cBits (regW r)))) (promote (pib c) (Ty True (cBits (regW r)))) True (wBits (regW r))
  else MkP (EVar (regName r) (Ty (pSgned c (regName r)) (cBits (regW r))))
           (promote (pib c) (Ty (pSgned c (regName r)) (cBits (regW r)))) False (wBits (regW r))
{-# COMPILE AGDA2HS regP #-}

-- A register as PrintE reads it: at the width of the register its
-- variable holds, else none (the premise that a variable holds its
-- register, Anamorph.C.PrintE.Sound.Top's `regs`, is of that width).
regAt : PCfg → Reg → Maybe Reg
regAt c r = if eqI (wBits (regW r)) (pVW c (regName r)) then Just r else Nothing
{-# COMPILE AGDA2HS regAt #-}

-- What the float printer prints, read as a variable of the expression's
-- width that holds it (its text the variable's name).
fltP : PCfg → Flt → W → P
fltP c (MkFlt s sg) w =
  regP (MkPCfg (pib c) (λ _ → sg) (λ _ _ → Nothing) (λ _ → False) (λ _ _ _ → Nothing) (λ _ _ _ → False)
               (λ _ _ _ → Nothing) (λ _ _ _ → False) (λ _ _ → False) (λ _ → Nothing) (λ v → v) (λ _ → Nothing) (λ _ _ → Nothing) (λ _ → wBits w)) (MkReg s w)
{-# COMPILE AGDA2HS fltP #-}

-- An object in memory by its name, as a register's variable: declared of
-- its C width; one declared signed of that whole width may read negative.
globP : PCfg → String → W → P
globP c nm w =
  if pSgned c nm && eqI (cBits w) (wBits w)
  then MkP (EGlob nm (Ty True (cBits w))) (promote (pib c) (Ty True (cBits w))) True (wBits w)
  else MkP (EGlob nm (Ty (pSgned c nm) (cBits w))) (promote (pib c) (Ty (pSgned c nm) (cBits w))) False (wBits w)
{-# COMPILE AGDA2HS globP #-}

-- (a load of 8 bits or more)
globM : PCfg → String → W → Maybe P
globM c nm w = if eqI (wBits w) 1 then Nothing else Just (globP c nm w)
{-# COMPILE AGDA2HS globM #-}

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

-- (the width of a C integer type below 64 bits)
cTyW : Integer → Bool
cTyW n = eqI n 8 || eqI n 16 || eqI n 32
{-# COMPILE AGDA2HS cTyW #-}

-- The value itself (for an operator that reads all of it): as it is where
-- the bound says it is; else its low n bits: converted to the unsigned
-- type of n bits where C has one, taken with a mask where it does not.
exactP : Integer → Integer → P → P
exactP ib n a =
  if not (pneg a) && leI (pw a) n then a
  else if ltI n 64 && not (cTyW n)
  then MkP (EBin CAnd (pe a) (ELit (subI (pow2 n) 1) (litTy ib (subI (pow2 n) 1)))) (commonTy (pt a) (litTy ib (subI (pow2 n) 1))) False n
  else MkP (ECast (Ty False n) (pe a)) (promote ib (Ty False n)) False n
{-# COMPILE AGDA2HS exactP #-}

-- A load of n bits (8 or more) at the address's exact value, in the
-- unsigned type of the width.
memP : Integer → Integer → Integer → P → Maybe P
memP ib n na a =
  if eqI n 1 then Nothing
  else Just (MkP (ELoad (Ty False n) (pe (exactP ib na a))) (promote ib (Ty False n)) False n)
{-# COMPILE AGDA2HS memP #-}

-- The register a load's address is, or plus a constant (a pointer
-- variable and an offset).
isAdd : BinOp → Bool
isAdd Add    = True
isAdd Sub    = False
isAdd Mul    = False
isAdd And    = False
isAdd Or     = False
isAdd Xor    = False
isAdd UDiv   = False
isAdd UMod   = False
isAdd SDiv   = False
isAdd SMod   = False
isAdd UMulHi = False
isAdd SMulHi = False
isAdd (Fp _) = False
{-# COMPILE AGDA2HS isAdd #-}

isSub : BinOp → Bool
isSub Add    = False
isSub Sub    = True
isSub Mul    = False
isSub And    = False
isSub Or     = False
isSub Xor    = False
isSub UDiv   = False
isSub UMod   = False
isSub SDiv   = False
isSub SMod   = False
isSub UMulHi = False
isSub SMulHi = False
isSub (Fp _) = False
{-# COMPILE AGDA2HS isSub #-}

isMul : BinOp → Bool
isMul Add    = False
isMul Sub    = False
isMul Mul    = True
isMul And    = False
isMul Or     = False
isMul Xor    = False
isMul UDiv   = False
isMul UMod   = False
isMul SDiv   = False
isMul SMod   = False
isMul UMulHi = False
isMul SMulHi = False
isMul (Fp _) = False
{-# COMPILE AGDA2HS isMul #-}

regOf : PCfg → Expr → Maybe Reg
regOf _ (Const _ _)   = Nothing
regOf c (RegE r)      = regAt c r
regOf _ (MemE _ _)    = Nothing
regOf _ (Bin _ _ _)   = Nothing
regOf _ (Shift _ _ _) = Nothing
regOf _ (Rel _ _ _)   = Nothing
regOf _ (Logic _ _ _) = Nothing
regOf _ (Not _)       = Nothing
regOf _ (Un _ _)      = Nothing
regOf _ (ZExt _ _)    = Nothing
regOf _ (SExt _ _)    = Nothing
regOf _ (Trunc _ _)   = Nothing
regOf _ (Sel _ _ _)   = Nothing
regOf _ (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS regOf #-}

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

ptrReg : PCfg → Expr → Maybe Reg
ptrReg _ (Const _ _)   = Nothing
ptrReg c (RegE r)      = regAt c r
ptrReg _ (MemE _ _)    = Nothing
ptrReg c (Bin o a b)   = if isAdd o || isSub o then maybe Nothing (λ _ → regOf c a) (cntOf b) else Nothing
ptrReg _ (Shift _ _ _) = Nothing
ptrReg _ (Rel _ _ _)   = Nothing
ptrReg _ (Logic _ _ _) = Nothing
ptrReg _ (Not _)       = Nothing
ptrReg _ (Un _ _)      = Nothing
ptrReg _ (ZExt _ _)    = Nothing
ptrReg _ (SExt _ _)    = Nothing
ptrReg _ (Trunc _ _)   = Nothing
ptrReg _ (Sel _ _ _)   = Nothing
ptrReg _ (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS ptrReg #-}

-- An index term: x * c is the index x, of scale c; any other term its own
-- index, of scale 1.
-- (the scale of a shift left by a constant below the width: 2^k)
shlK : ShOp → Expr → Expr → Maybe Integer
shlK Shl a b = cntOf b >>= λ k → if ltI k (wBits (widthOf a)) then Just (pow2 k) else Nothing
shlK Shr _ _ = Nothing
shlK Sar _ _ = Nothing
{-# COMPILE AGDA2HS shlK #-}

mulK : Expr → Maybe Integer
mulK (Const _ _)   = Nothing
mulK (RegE _)      = Nothing
mulK (MemE _ _)    = Nothing
mulK (Bin o _ b)   = if isMul o then cntOf b else Nothing
mulK (Shift o a b) = shlK o a b
mulK (Rel _ _ _)   = Nothing
mulK (Logic _ _ _) = Nothing
mulK (Not _)       = Nothing
mulK (Un _ _)      = Nothing
mulK (ZExt _ _)    = Nothing
mulK (SExt _ _)    = Nothing
mulK (Trunc _ _)   = Nothing
mulK (Sel _ _ _)   = Nothing
mulK (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS mulK #-}

ixSc : Expr → Integer
ixSc t = maybe 1 id (mulK t)
{-# COMPILE AGDA2HS ixSc #-}

-- The value as a signed number of the width (8 bits or more): converted to
-- the signed type of the width.
signedP : Integer → Integer → P → P
signedP ib n a = MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n
{-# COMPILE AGDA2HS signedP #-}

-- (an index whose value may reach the top bit of the address, of a width
-- C has a type of, read as a signed number: the same address, and in C one
-- that does not wrap around)
-- (by its fields: in a proof, it stays as it is until they are known)
ixIdx : Integer → Integer → P → P
ixIdx ib aw (MkP e t ng w) =
  if (not ng && ltI w aw) || not (cTyW aw || eqI aw 64) then MkP e t ng w else signedP ib aw (MkP e t ng w)
{-# COMPILE AGDA2HS ixIdx #-}

-- An indexed load, its index printed (8 bits or more): of the type the
-- object has there, a signed one of the whole width may read negative.
ixQ : PCfg → W → Integer → Integer → Integer → String → CE → Integer → AtS → P
ixQ c w k aw sc nm e o s =
  if pIxSg c k sc (wBits w)
  then MkP (EIx nm aw e sc o s (Ty True (wBits w))) (promote (pib c) (Ty True (wBits w))) True (wBits w)
  else MkP (EIx nm aw e sc o s (Ty False (wBits w))) (promote (pib c) (Ty False (wBits w))) False (wBits w)
{-# COMPILE AGDA2HS ixQ #-}

ixP : PCfg → W → Integer → Integer → Integer → String → P → Integer → AtS → P
ixP c w k aw sc nm i o s = ixQ c w k aw sc nm (pe (ixIdx (pib c) aw i)) o s
{-# COMPILE AGDA2HS ixP #-}

-- (what a pointer variable points at, read as it is: *v)
isDeref : AtS → Bool
isDeref ADeref   = True
isDeref (AIdx _) = False
isDeref (AFld _) = False
{-# COMPILE AGDA2HS isDeref #-}

-- A load through a pointer variable at an index (the index's printed
-- exact value), of its declared type: v[i].
pixQ : PCfg → Reg → W → Integer → CE → P
pixQ c r w sc e =
  if pAtSg c (regName r) 0 (wBits w)
  then MkP (EPIx (regName r) (wBits (regW r)) e sc (Ty True (wBits w))) (promote (pib c) (Ty True (wBits w))) True (wBits w)
  else MkP (EPIx (regName r) (wBits (regW r)) e sc (Ty False (wBits w))) (promote (pib c) (Ty False (wBits w))) False (wBits w)
{-# COMPILE AGDA2HS pixQ #-}

pixP : PCfg → Reg → W → Integer → P → P
pixP c r w sc i = pixQ c r w sc (pe (ixIdx (pib c) (wBits (regW r)) i))
{-# COMPILE AGDA2HS pixP #-}

ptrOff : Expr → Integer
ptrOff (Const _ _)   = 0
ptrOff (RegE _)      = 0
ptrOff (MemE _ _)    = 0
ptrOff (Bin o _ b)   = if isSub o then negI (maybe 0 id (cntOf b)) else maybe 0 id (cntOf b)
ptrOff (Shift _ _ _) = 0
ptrOff (Rel _ _ _)   = 0
ptrOff (Logic _ _ _) = 0
ptrOff (Not _)       = 0
ptrOff (Un _ _)      = 0
ptrOff (ZExt _ _)    = 0
ptrOff (SExt _ _)    = 0
ptrOff (Trunc _ _)   = 0
ptrOff (Sel _ _ _)   = 0
ptrOff (Unk _ _)     = 0
{-# COMPILE AGDA2HS ptrOff #-}

-- A load through a pointer variable, read as what it points at there (of
-- 8 bits or more): of its declared type, a signed one of the whole width
-- may read negative.
atP : PCfg → Reg → Integer → AtS → W → P
atP c r o s w =
  if pAtSg c (regName r) o (wBits w)
  then MkP (EPAt (regName r) (wBits (regW r)) o s (Ty True (wBits w))) (promote (pib c) (Ty True (wBits w))) True (wBits w)
  else MkP (EPAt (regName r) (wBits (regW r)) o s (Ty False (wBits w))) (promote (pib c) (Ty False (wBits w))) False (wBits w)
{-# COMPILE AGDA2HS atP #-}

atR : PCfg → W → Integer → Reg → Maybe P
atR c w o r = if pPtr c (regName r) then maybe Nothing (λ s → Just (atP c r o s w)) (pAt c (regName r) o (wBits w)) else Nothing
{-# COMPILE AGDA2HS atR #-}

atM : PCfg → W → Expr → Maybe P
atM c w a = if eqI (wBits w) 1 then Nothing else maybe Nothing (atR c w (ptrOff a)) (ptrReg c a)
{-# COMPILE AGDA2HS atM #-}

-- Bits a number that is not negative can have in the type.
capT : CTy → Integer
capT (Ty s w) = if s then subI w 1 else w
{-# COMPILE AGDA2HS capT #-}

-- Bits of the number as a signed one (a sign bit for one not negative).
swP : P → Integer
swP p = if pneg p then maxI 1 (pw p) else addI (pw p) 1
{-# COMPILE AGDA2HS swP #-}

sameTy : CTy → CTy → Bool
sameTy (Ty s w) (Ty t v) = eqI w v && (if s then t else not t)
{-# COMPILE AGDA2HS sameTy #-}

-- A literal's number.
litOf : CE → Maybe Integer
litOf (ELit k _)   = Just k
litOf (EVar _ _)   = Nothing
litOf (ELoad _ _)  = Nothing
litOf (EGlob _ _)  = Nothing
litOf (EPVar _ _)  = Nothing
litOf (EPAt _ _ _ _ _)  = Nothing
litOf (EUnk _ _)  = Nothing
litOf (EPIx _ _ _ _ _)  = Nothing
litOf (EIx _ _ _ _ _ _ _)  = Nothing
litOf (ECast _ _)  = Nothing
litOf (EBin _ _ _) = Nothing
litOf (EUn _ _)    = Nothing
litOf (ESel _ _ _) = Nothing
{-# COMPILE AGDA2HS litOf #-}

isLitE : CE → Bool
isLitE e = maybe False (λ _ → True) (litOf e)
{-# COMPILE AGDA2HS isLitE #-}

-- (a literal whose number is itself, within its bound: it can be retyped)
litKeep : P → Integer → Bool
litKeep p k = not (pneg p) && leI 0 k && ltI k (pow2 (pw p)) && leI (pw p) (bits (pt p))
{-# COMPILE AGDA2HS litKeep #-}

-- (converted to the unsigned type of w bits: its number where it is not
-- negative and below 2^w)
castWP : Integer → P → P
castWP w p = MkP (ECast (Ty False w) (pe p)) (Ty False w) False (if pneg p then w else minI w (pw p))
{-# COMPILE AGDA2HS castWP #-}

-- In the unsigned type of w bits: a literal retyped (where chk), else
-- converted.
widenU : Integer → Bool → P → P
widenU w chk p =
  maybe (castWP w p)
        (λ k → if litKeep p k && leI (pw p) w && chk then MkP (ELit k (Ty False w)) (Ty False w) False (pw p) else castWP w p)
        (litOf (pe p))
{-# COMPILE AGDA2HS widenU #-}

-- In uint64_t.
widenP : P → P
widenP p = if sameTy (pt p) u64 then p else widenU 64 True p
{-# COMPILE AGDA2HS widenP #-}

-- For a demand of nd bits: in an unsigned type of 32 bits or more, the
-- low nd bits right (a literal retyped only from 32 bits, as Print.hs).
widenTo : Integer → P → P
widenTo nd p =
  if ltI 32 nd then widenP p
  else if not (sgn (pt p)) && leI 32 (bits (pt p)) then p
  else widenU 32 (eqI (bits (pt p)) 32) p
{-# COMPILE AGDA2HS widenTo #-}

-- The exact value a (not negative) shifted right by k: 0 where a is below
-- 2^k, in its own type where k is below its width, else in uint64_t.
shrK : Integer → Integer → P → P
shrK ib k a =
  if leI (pw a) k then constP ib W32 0
  else if ltI k (bits (pt a)) then MkP (EBin CShr (pe a) (ELit k (intT ib))) (pt a) False (subI (pw a) k)
  else MkP (EBin CShr (pe (widenP a)) (ELit k (intT ib))) u64 False (subI (pw a) k)
{-# COMPILE AGDA2HS shrK #-}

-- The value as a signed number of the width n: as it is where its number
-- already is one (in the type that n bits promote to), else converted.
asSigned : Integer → Integer → P → P
asSigned ib n a = if leI (swP a) n && sameTy (pt a) (promote ib (Ty True n)) then a else MkP (ECast (Ty True n) (pe a)) (promote ib (Ty True n)) True n
{-# COMPILE AGDA2HS asSigned #-}

-- A shift by a constant count below the width n (C's shift by the width
-- or more is undefined): << of the operand in the unsigned type of 32 or
-- 64 bits, >> of its exact value there; the arithmetic >> of the value as
-- a signed number of the width (of 8 bits or more), in its promoted type.
-- (x << k in the unsigned type of n bits or 32: x converted to it, unless
-- it has that type)
shlP : Integer → Integer → Integer → P → P
shlP ib n k a =
  if sameTy (pt a) (wideTy n) then MkP (EBin CShl (pe a) (ELit k (intT ib))) (wideTy n) False (bits (wideTy n))
  else MkP (EBin CShl (ECast (wideTy n) (pe a)) (ELit k (intT ib))) (wideTy n) False (bits (wideTy n))
{-# COMPILE AGDA2HS shlP #-}

shiftP : Integer → ShOp → Integer → Integer → P → Maybe P
shiftP ib Shl n k a =
  if leI 0 k && ltI k n then Just (shlP ib n k a)
  else Nothing
shiftP ib Shr n k a =
  if leI 0 k && ltI k n then Just (shrK ib k (exactP ib n a))
  else Nothing
shiftP ib Sar n k a =
  if not (eqI n 1) && (leI 0 k && ltI k n)
  then Just (MkP (EBin CShr (pe (asSigned ib n a)) (ELit k (intT ib))) (promote ib (Ty True n)) True (bits (promote ib (Ty True n))))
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

-- (a shift a helper prints)
shK : ShOp → CSh
shK Shl = CSl
shK Shr = CSr
shK Sar = CSa
{-# COMPILE AGDA2HS shK #-}

-- A shift of a value of n bits by a count of nc bits, by its helper (as the
-- IR shifts: by n or more, 0 or all sign bits): of the exact values.
shvP : Integer → ShOp → Integer → Integer → P → P → P
shvP ib o n nc a c = MkP (EBin (CShv (shK o) n) (pe (exactP ib n a)) (pe (exactP ib nc c))) (Ty False 64) False n
{-# COMPILE AGDA2HS shvP #-}

-- (an arithmetic shift of one bit is the bit, whatever the count)
shvQ : Integer → ShOp → Integer → Integer → P → P → P
shvQ ib Shl n nc a c = shvP ib Shl n nc a c
shvQ ib Shr n nc a c = shvP ib Shr n nc a c
shvQ ib Sar n nc a c = if eqI n 1 then exactP ib n a else shvP ib Sar n nc a c
{-# COMPILE AGDA2HS shvQ #-}

-- A shift: by a constant count, or by a masked one below the width; else
-- by its helper.
shiftE : Integer → ShOp → Integer → Integer → Maybe Integer → Maybe Integer → Maybe P → Maybe P → Maybe P
shiftE ib o n nc (Just k) _        ma mc = ma >>= λ a → maybe (mc >>= λ c → Just (shvQ ib o n nc a c)) Just (shiftP ib o n k a)
shiftE ib o n nc Nothing  (Just k) ma mc = ma >>= λ a → mc >>= λ c → maybe (Just (shvQ ib o n nc a c)) Just (shiftVP ib o n nc k c a)
shiftE ib o n nc Nothing  Nothing  ma mc = ma >>= λ a → mc >>= λ c → Just (shvQ ib o n nc a c)
{-# COMPILE AGDA2HS shiftE #-}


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

-- An unsigned quotient or remainder: of the exact values, in their common
-- type (both not negative, so it holds them; by zero undefined, as the
-- IR's).
divP : COp → Integer → Integer → P → P → P
divP o ib n a b = MkP (EBin o (pe (exactP ib n a)) (pe (exactP ib n b))) (commonTy (pt (exactP ib n a)) (pt (exactP ib n b))) False n
{-# COMPILE AGDA2HS divP #-}

-- A signed quotient or remainder: of the values as signed numbers of the
-- width (8 bits or more), in its promoted type (C's / and % truncate, as
-- the IR's).
sdivP : COp → Integer → Integer → P → P → P
sdivP o ib n a b = MkP (EBin o (ECast (Ty True n) (pe a)) (ECast (Ty True n) (pe b))) (promote ib (Ty True n)) True (bits (promote ib (Ty True n)))
{-# COMPILE AGDA2HS sdivP #-}

-- ---------------------------------------------------------------------------
-- The operators of + - * & | ^ in their operands' types where the bounds
-- allow (Print.hs's cP: a cast only where it changes the value)

-- (C's operator in the common type of its operands, the result's bound)
natP : COp → P → P → Bool → Integer → P
natP o a b neg w = MkP (EBin o (pe a) (pe b)) (commonTy (pt a) (pt b)) neg w
{-# COMPILE AGDA2HS natP #-}

-- (the operands' common type is unsigned, of the demand's bits or more:
-- there the operator wraps around, never undefined, and its low bits are
-- right)
wideOk : Integer → P → P → Bool
wideOk nd a b = not (sgn (commonTy (pt a) (pt b))) && leI (bits (wideTy nd)) (bits (commonTy (pt a) (pt b)))
{-# COMPILE AGDA2HS wideOk #-}

fix64 : Integer → P → P
fix64 nd p = if sgn (pt p) && eqI (bits (pt p)) 64 then widenTo nd p else p
{-# COMPILE AGDA2HS fix64 #-}

wideAt : COp → P → P → P
wideAt o a b = MkP (EBin o (pe a) (pe b)) (commonTy (pt a) (pt b)) False (bits (commonTy (pt a) (pt b)))
{-# COMPILE AGDA2HS wideAt #-}

-- (as they are where their common type is such; else a literal kept and
-- the other converted, or the left converted; else both, which always is)
inW2 : Integer → COp → P → P → P
inW2 nd o a b =
  if wideOk nd a b then wideAt o a b
  else if isLitE (pe a) && wideOk nd a (widenTo nd b) then wideAt o a (widenTo nd b)
  else if wideOk nd (widenTo nd a) b then wideAt o (widenTo nd a) b
  else if wideOk nd (widenTo nd a) (widenTo nd b) then wideAt o (widenTo nd a) (widenTo nd b)
  else modP o nd a b
{-# COMPILE AGDA2HS inW2 #-}

-- The low nd bits, computed modulo 2^32 or 2^64.
inW : Integer → COp → P → P → P
inW nd o a b = inW2 nd o (fix64 nd a) (fix64 nd b)
{-# COMPILE AGDA2HS inW #-}

-- (& with a literal mask of a's bits or more, all ones: a)
maskNoop : P → P → Bool
maskNoop a b =
  not (pneg a) && maybe False (λ k → litKeep b k && leI (subI (pow2 (pw a)) 1) k && eqI (addI k 1) (pow2 (bitLenI k))) (litOf (pe b))
{-# COMPILE AGDA2HS maskNoop #-}

nonnegP : P → P → Bool
nonnegP a b = not (pneg a) && not (pneg b)
{-# COMPILE AGDA2HS nonnegP #-}

-- The bits of a sum's number: one more than the wider operand's.
w1P : P → P → Integer
w1P a b = addI (maxI (pw a) (pw b)) 1
{-# COMPILE AGDA2HS w1P #-}

sgn1P : P → P → Integer
sgn1P a b = addI (maxI (swP a) (swP b)) 1
{-# COMPILE AGDA2HS sgn1P #-}

-- (the bound of an & whose one operand is not negative)
wAnd : P → P → Integer
wAnd a b = if pneg a then pw b else if pneg b then pw a else minI (pw a) (pw b)
{-# COMPILE AGDA2HS wAnd #-}

addP : Integer → P → P → P
addP nd a b =
  if nonnegP a b && leI (w1P a b) (capT (commonTy (pt a) (pt b))) then natP CAdd a b False (w1P a b)
  else if sgn (commonTy (pt a) (pt b)) && leI (sgn1P a b) (bits (commonTy (pt a) (pt b))) then natP CAdd a b True (sgn1P a b)
  else inW nd CAdd a b
{-# COMPILE AGDA2HS addP #-}

subP : Integer → P → P → P
subP nd a b =
  if sgn (commonTy (pt a) (pt b)) && leI (sgn1P a b) (bits (commonTy (pt a) (pt b))) then natP CSub a b True (sgn1P a b)
  else inW nd CSub a b
{-# COMPILE AGDA2HS subP #-}

mulP : Integer → P → P → P
mulP nd a b =
  if nonnegP a b && leI (addI (pw a) (pw b)) (capT (commonTy (pt a) (pt b))) then natP CMul a b False (addI (pw a) (pw b))
  else if sgn (commonTy (pt a) (pt b)) && leI (addI (swP a) (swP b)) (bits (commonTy (pt a) (pt b))) then natP CMul a b True (addI (swP a) (swP b))
  else inW nd CMul a b
{-# COMPILE AGDA2HS mulP #-}

andP : Integer → P → P → P
andP nd a b =
  if not (pneg a) || not (pneg b) then (if maskNoop a b then a else natP CAnd a b False (wAnd a b))
  else if sgn (commonTy (pt a) (pt b)) then natP CAnd a b True (maxI (swP a) (swP b))
  else inW nd CAnd a b
{-# COMPILE AGDA2HS andP #-}

orP : COp → Integer → P → P → P
orP o nd a b =
  if nonnegP a b then natP o a b False (maxI (pw a) (pw b))
  else if sgn (commonTy (pt a) (pt b)) then natP o a b True (maxI (swP a) (swP b))
  else inW nd o a b
{-# COMPILE AGDA2HS orP #-}

-- -x and ~x: in the operand's signed type where the result fits, else in
-- an unsigned one of the demand's.
negP : Integer → P → P
negP nd a =
  if sgn (pt a) && ltI (swP a) (bits (pt a)) then MkP (EUn CNeg (pe a)) (pt a) True (addI (swP a) 1)
  else MkP (EUn CNeg (pe (widenTo nd a))) (pt (widenTo nd a)) False (bits (pt (widenTo nd a)))
{-# COMPILE AGDA2HS negP #-}

invP : Integer → P → P
invP nd a =
  if sgn (pt a) then MkP (EUn CInv (pe a)) (pt a) True (swP a)
  else MkP (EUn CInv (pe (widenTo nd a))) (pt (widenTo nd a)) False (bits (pt (widenTo nd a)))
{-# COMPILE AGDA2HS invP #-}

-- (a literal whose low n bits are 2^(n-1) or more: x + k is x - (2^n - k)
-- modulo 2^n)
bigLit : Integer → P → Bool
bigLit n b = leI 8 n && maybe False (λ k → litKeep b k && leI (pow2 (subI n 1)) (modI k (pow2 n))) (litOf (pe b))
{-# COMPILE AGDA2HS bigLit #-}

negLit : Integer → Integer → P → P
negLit ib n b = constP ib W64 (subI (pow2 n) (modI (maybe 0 id (litOf (pe b))) (pow2 n)))
{-# COMPILE AGDA2HS negLit #-}

-- (a literal of n ones: x ^ k is ~x)
onesLit : Integer → P → Bool
onesLit n b = maybe False (λ k → litKeep b k && eqI (modI (addI k 1) (pow2 n)) 0) (litOf (pe b))
{-# COMPILE AGDA2HS onesLit #-}

-- Each operator modulo 2^n: as cP prints it.
arithP : Integer → COp → Integer → P → P → P
arithP ib CAdd  n a b = if bigLit n b then subP n a (negLit ib n b) else addP n a b
arithP _ CSub  n a b = subP n a b
arithP _ CMul  n a b = mulP n a b
arithP _ CAnd  n a b = andP n a b
arithP _ COr   n a b = orP COr n a b
arithP _ CXor  n a b = if onesLit n b then invP n a else orP CXor n a b
arithP _ CDiv  n a b = modP CDiv n a b
arithP _ CMod  n a b = modP CMod n a b
arithP _ CShl  n a b = modP CShl n a b
arithP _ CShr  n a b = modP CShr n a b
arithP _ CLt   n a b = modP CLt n a b
arithP _ CLe   n a b = modP CLe n a b
arithP _ CGt   n a b = modP CGt n a b
arithP _ CGe   n a b = modP CGe n a b
arithP _ CEq   n a b = modP CEq n a b
arithP _ CNe   n a b = modP CNe n a b
arithP _ CLAnd n a b = modP CLAnd n a b
arithP _ CLOr  n a b = modP CLOr n a b
arithP _ (CMulHi s k) n a b = modP (CMulHi s k) n a b
arithP _ (CShv s k) n a b = modP (CShv s k) n a b
arithP _ CUdz  n a b = modP CUdz n a b
arithP _ CSdz  n a b = modP CSdz n a b
{-# COMPILE AGDA2HS arithP #-}

binP : Integer → COp × (Bool × Bool) → Integer → P → P → Maybe P
binP ib cb n a b =
  if fst (snd cb)
  then (if snd (snd cb) then (if eqI n 1 then Nothing else Just (sdivP (fst cb) ib n a b)) else Just (divP (fst cb) ib n a b))
  else Just (arithP ib (fst cb) n a b)
{-# COMPILE AGDA2HS binP #-}

-- (an operand of a signed comparison: as it is where both numbers are the
-- signed values and their common type keeps them, else converted)
sNum : P → Integer → Bool
sNum a n = leI (swP a) n
{-# COMPILE AGDA2HS sNum #-}

sRelL : Integer → Integer → P → P → P
sRelL ib n a b =
  if sNum a n && sNum b n && ((not (pneg a) && not (pneg b)) || sgn (commonTy (pt a) (pt b))) then a else signedP ib n a
{-# COMPILE AGDA2HS sRelL #-}

-- (an operand of a signed comparison as a signed number of n bits: cast
-- only if it is not one)
sKeep : Integer → Integer → P → P
sKeep ib n a = if sNum a n then a else signedP ib n a
{-# COMPILE AGDA2HS sKeep #-}

-- (each operand cast only where needed, if then the two read as signed
-- numbers of n bits in their common type; else both cast)
sOp : Integer → Integer → P → P → P
sOp ib n a b =
  if sNum (sKeep ib n a) n && sNum (sKeep ib n b) n && ((not (pneg (sKeep ib n a)) && not (pneg (sKeep ib n b))) || sgn (commonTy (pt (sKeep ib n a)) (pt (sKeep ib n b))))
  then sKeep ib n a else sRelL ib n a b
{-# COMPILE AGDA2HS sOp #-}

-- (a comparison of two printed operands of width n)
-- (a count over the n bits of a value: of the value exactly, which the
-- helper reads as a uint64_t; at most 64, so below 2^7)
bitP : (Integer → CUop) → Integer → Integer → P → P
bitP f ib n a = MkP (EUn (f n) (pe (exactP ib n a))) (Ty False 64) False 7
{-# COMPILE AGDA2HS bitP #-}

-- (the nearest int32_t to the signed number of n bits, its low n bits:
-- of the value exactly, which the helper reads as a uint64_t)
satP : Integer → Integer → P → P
satP ib n a = MkP (EUn (CSat n) (pe (exactP ib n a))) (Ty False 64) False n
{-# COMPILE AGDA2HS satP #-}

-- (the high half of the 2n-bit product of two numbers of n bits, unsigned
-- or signed: of the values exactly, which the helper reads as uint64_t)
hiH : Integer → Bool → Integer → P → P → P
hiH ib s n a b = MkP (EBin (CMulHi s n) (pe (exactP ib n a)) (pe (exactP ib n b))) (Ty False 64) False n
{-# COMPILE AGDA2HS hiH #-}

-- (unsigned, of 32 bits or fewer: the product in uint64_t, shifted)
hiU : Integer → Integer → P → P → P
hiU ib n a b = shrK ib n (exactP ib 64 (mulP 64 (castWP 64 (exactP ib n a)) (exactP ib n b)))
{-# COMPILE AGDA2HS hiU #-}

hiP : Integer → Bool → Integer → P → P → P
hiP ib True  n a b = hiH ib True n a b
hiP ib False n a b = if leI n 32 then hiU ib n a b else hiH ib False n a b
{-# COMPILE AGDA2HS hiP #-}

-- (the operators printed by a helper: whether signed)
hiC : BinOp → Maybe Bool
hiC Add    = Nothing
hiC Sub    = Nothing
hiC Mul    = Nothing
hiC And    = Nothing
hiC Or     = Nothing
hiC Xor    = Nothing
hiC UDiv   = Nothing
hiC UMod   = Nothing
hiC SDiv   = Nothing
hiC SMod   = Nothing
hiC UMulHi = Just False
hiC SMulHi = Just True
hiC (Fp _) = Nothing
{-# COMPILE AGDA2HS hiC #-}

-- (an equality of two signed numbers of n bits in a signed common type: of
-- those numbers, equal just where the patterns are)
eqS : COp → Integer → P → P → Bool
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
eqS CEq n a b = sNum a n && sNum b n && sgn (commonTy (pt a) (pt b))
eqS CNe n a b = sNum a n && sNum b n && sgn (commonTy (pt a) (pt b))
eqS CLAnd _ _ _ = False
eqS CLOr _ _ _ = False
eqS (CMulHi _ _) _ _ _ = False
eqS (CShv _ _) _ _ _ = False
eqS CUdz _ _ _ = False
eqS CSdz _ _ _ = False
{-# COMPILE AGDA2HS eqS #-}

-- (the operands: as signed numbers where s, else exact)
relQ : Integer → Integer → COp → Bool → P → P → P
relQ ib n o s a b =
  truthP ib (EBin o (pe (if s then sOp ib n a b else exactP ib n a)) (pe (if s then sOp ib n b a else exactP ib n b)))
{-# COMPILE AGDA2HS relQ #-}

relP : Integer → Integer → COp → Bool → P → P → P
relP ib n o sg a b = relQ ib n o (sg || eqS o n a b) a b
{-# COMPILE AGDA2HS relP #-}

-- (a conditional: both branches as they are where neither may be negative,
-- its bound the larger of theirs; else both cut to the nd bits wanted)
selP : Integer → Integer → Integer → P → P → P → P
selP ib nd wx px pa pb =
  if not (pneg pa) && not (pneg pb)
  then MkP (ESel (pe (exactP ib wx px)) (pe pa) (pe pb)) (commonTy (pt pa) (pt pb)) False (maxI (pw pa) (pw pb))
  else MkP (ESel (pe (exactP ib wx px)) (pe (exactP ib nd pa)) (pe (exactP ib nd pb)))
           (commonTy (pt (exactP ib nd pa)) (pt (exactP ib nd pb))) False nd
{-# COMPILE AGDA2HS selP #-}

-- (the bits a printed operand of e has: its width's)
wB : Expr → Integer
wB e = wBits (widthOf e)
{-# COMPILE AGDA2HS wB #-}

-- (the bits an operator modulo 2^n wants of its left operand: of an &
-- with a constant mask, no more than the mask's)
dLeft : BinOp → Integer → Expr → Integer
dLeft o nd b = if isAnd o then maybe nd (λ k → if ltI 0 k then minI nd (bitLenI k) else nd) (cntOf b) else nd
{-# COMPILE AGDA2HS dLeft #-}

-- An expression the float printer prints, at its width.
fltE : PCfg → Expr → Maybe P
fltE c e = pFlt c e >>= λ f → Just (fltP c f (widthOf e))
{-# COMPILE AGDA2HS fltE #-}

-- An expression, printed, where only its low nd bits are wanted (nd at
-- most its width): what the context reads (an assignment to a variable
-- of nd bits, an operand of + whose result is wanted to nd bits).
ixSub : PCfg → Expr → Maybe P
memIx : PCfg → W → Expr → Maybe P
-- (a load through the pointer variable r at the index term t: where r is
-- declared to point at values of the width read, the index of t scaled by
-- their size, or t itself where they are single units)
pixTry : PCfg → W → Reg → Expr → Maybe P
pixM : PCfg → W → Expr → Expr → Maybe P
ixWhole : PCfg → W → Integer → Integer → Expr → Ix → Maybe P
andNest : PCfg → Integer → Expr → Integer → W → Maybe P
-- (has a value wherever its registers have: it may be evaluated where the
-- machine's code did not need it)
intOp : BinOp → Bool
intOp Add = True
intOp Sub = True
intOp Mul = True
intOp And = True
intOp Or  = True
intOp Xor = True
intOp _   = False
{-# COMPILE AGDA2HS intOp #-}

hasV : Expr → Bool
hasV (Const _ _)   = True
hasV (RegE _)      = True
hasV (MemE _ a)    = hasV a
hasV (Bin o a b)   = intOp o && hasV a && hasV b
hasV (Shift _ a b) = hasV a && hasV b
hasV (ZExt _ a)    = hasV a
hasV (SExt _ a)    = hasV a
hasV (Trunc _ a)   = hasV a
hasV _             = False
{-# COMPILE AGDA2HS hasV #-}

isUDiv isSDiv : BinOp → Bool
isUDiv UDiv = True
isUDiv _    = False
isSDiv SDiv = True
isSDiv _    = False
{-# COMPILE AGDA2HS isUDiv #-}
{-# COMPILE AGDA2HS isSDiv #-}

-- (x ? a : p / q of 32 bits is 0 for a q of 0, and p can be evaluated then)
isDz : Expr → Expr → Expr → Expr → Bool
isDz x a p q = eqE x (Rel Eq q (Const W32 0)) && eqE a (Const W32 0) && hasV p && eqW (widthOf p) W32
{-# COMPILE AGDA2HS isDz #-}

dzP : COp → Maybe P → Maybe P → Maybe P
dzP o mp mq = mp >>= λ pp → mq >>= λ pq → Just (MkP (EBin o (pe pp) (pe pq)) (Ty False 32) False 32)
{-# COMPILE AGDA2HS dzP #-}

-- (an operator printed whole rather than by binC: an & of an &, folded;
-- a high multiply, by its helper)
andIn : PCfg → Integer → BinOp → Expr → Expr → Maybe P
divZ : PCfg → Expr → Expr → Expr → Maybe P
-- (a register, a load, an operator, a comparison: where the float printer
-- prints none of them)
prMem : PCfg → W → Expr → Maybe P
prBin : PCfg → Integer → BinOp → Expr → Expr → Maybe P
prRel : PCfg → RelOp → Expr → Expr → Maybe P

prD : PCfg → Integer → Expr → Maybe P
prE : PCfg → Expr → Maybe P
prD c _  (Const w k)     = Just (constP (pib c) w k)
prD c _  (RegE r)        = maybe (maybe Nothing (λ q → Just (regP c q)) (regAt c r)) Just (fltE c (RegE r))
prD c nd (Bin o a b)     = maybe (prBin c nd o a b) Just (fltE c (Bin o a b))
prD c _  (Rel o a b)     = maybe (prRel c o a b) Just (fltE c (Rel o a b))
prD c _  (Logic LAnd a b) =
  prD c (wB a) a >>= λ pa → prD c (wB b) b >>= λ pb →
    Just (truthP (pib c) (EBin CLAnd (pe (exactP (pib c) (wB a) pa)) (pe (exactP (pib c) (wB b) pb))))
prD c _  (Logic LOr a b) =
  prD c (wB a) a >>= λ pa → prD c (wB b) b >>= λ pb →
    Just (truthP (pib c) (EBin CLOr (pe (exactP (pib c) (wB a) pa)) (pe (exactP (pib c) (wB b) pb))))
prD c _  (Not a)         = prD c (wB a) a >>= λ pa → Just (truthP (pib c) (EUn CNot (pe (exactP (pib c) (wB a) pa))))
prD c nd (ZExt _ a)      =
  if leI nd (wB a) then prD c nd a else (prD c (wB a) a >>= λ pa → Just (exactP (pib c) (wB a) pa))
prD c nd (Trunc w a)     = maybe (prD c nd a) Just (fltE c (Trunc w a))
prD c nd (SExt _ a)      =
  if leI nd (wB a) then prD c nd a
  else (prD c (wB a) a >>= λ pa → if eqI (wB a) 1 then Nothing else Just (asSigned (pib c) (wB a) pa))
prD c nd (Sel x a b)     =
  maybe (prD c (wB x) x >>= λ px → prD c nd a >>= λ pa → prD c nd b >>= λ pb → Just (selP (pib c) nd (wB x) px pa pb)) Just (divZ c x a b)
prD c _  (MemE w a)      = maybe (prMem c w a) Just (fltE c (MemE w a))
prD c _  (Shift o a e)   = shiftE (pib c) o (wB a) (wB e) (cntOf e) (maskOf e) (prD c (wB a) a) (prD c (wB e) e)
prD c nd (Un Neg a)      = prD c nd a >>= λ pa → Just (negP nd pa)
prD c nd (Un Inv a)      = prD c nd a >>= λ pa → Just (invP nd pa)
prD c _  (Un Popcnt a)   = prD c (wB a) a >>= λ pa → Just (bitP CPop (pib c) (wB a) pa)
prD c _  (Un Ctz a)      = prD c (wB a) a >>= λ pa → Just (bitP CCtz (pib c) (wB a) pa)
prD c _  (Un Clz a)      = prD c (wB a) a >>= λ pa → Just (bitP CClz (pib c) (wB a) pa)
prD c _  (Un Sat32 a)    = prD c (wB a) a >>= λ pa → Just (satP (pib c) (wB a) pa)
prD c _  (Un (FpTo f) a) = fltE c (Un (FpTo f) a)
prD c _  (Unk _ s)       = Just (MkP (EUnk s (Ty False 64)) (promote (pib c) (Ty False 64)) False 64)
{-# COMPILE AGDA2HS prD #-}

prMem c w a =
  maybe (maybe (maybe (prD c (wB a) a >>= λ pa → memP (pib c) (wBits w) (wB a) pa) Just (memIx c w a)) Just (atM c w a)) (λ nm → globM c nm w)
        (cntOf a >>= λ k → pSym c k (wBits w))
{-# COMPILE AGDA2HS prMem #-}

prBin c nd o a b =
  maybe (binC o >>= λ cb →
    if fst (snd cb)
    then (prD c (wB a) a >>= λ pa → prD c (wB a) b >>= λ pb → binP (pib c) cb (wB a) pa pb)
    else (prD c (dLeft o (minI nd (wB a)) b) a >>= λ pa → prD c (minI nd (wB a)) b >>= λ pb →
            Just (arithP (pib c) (fst cb) (minI nd (wB a)) pa pb)))
        Just (andIn c (minI nd (wB a)) o a b)

prRel c o a b =
  relC o >>= λ os → prD c (wB a) a >>= λ pa → prD c (wB a) b >>= λ pb →
    (if snd os && eqI (wB a) 1 then Nothing
     else Just (relP (pib c) (wB a) (fst os) (snd os) pa pb))
{-# COMPILE AGDA2HS prBin #-}
{-# COMPILE AGDA2HS prRel #-}

-- ARM's division (fwdec.h's fw_udiv, fw_sdiv): what the machine gives for a
-- division by zero, and for the least number by -1, is in the IR a choice
-- around the division.
divS : PCfg → Expr → Expr → Expr → Expr → Expr → Maybe P
divS c x a y m (Bin o p q) =
  if isSDiv o && isDz x a p q && eqE y (Rel Eq q (Const W32 4294967295)) && eqE m (Bin Sub (Const W32 0) p)
  then dzP CSdz (prD c 32 p) (prD c 32 q) else Nothing
divS _ _ _ _ _ _ = Nothing
{-# COMPILE AGDA2HS divS #-}

divZ c x a (Bin o p q) = if isUDiv o && isDz x a p q then dzP CUdz (prD c 32 p) (prD c 32 q) else Nothing
divZ c x a (Sel y m d) = divS c x a y m d
divZ _ _ _ _           = Nothing
{-# COMPILE AGDA2HS divZ #-}

-- An expression, printed: all of its bits.
-- (x & m1) & m2 is x & (m1 & m2), at the demand d: x where only the
-- bits the constant keeps are wanted.
andFold : PCfg → Integer → Expr → Integer → W → Maybe P
andFold c d x k w = prD c (dLeft And d (Const w k)) x >>= λ px → Just (arithP (pib c) CAnd d px (constP (pib c) w k))
{-# COMPILE AGDA2HS andFold #-}

andNest _ _ (Const _ _)   _  _ = Nothing
andNest _ _ (RegE _)      _  _ = Nothing
andNest _ _ (MemE _ _)    _  _ = Nothing
andNest c d (Bin o x b)   m2 w = if isAnd o then maybe Nothing (λ m1 → andFold c d x (andI m1 m2) w) (cntOf b) else Nothing
andNest _ _ (Shift _ _ _) _  _ = Nothing
andNest _ _ (Rel _ _ _)   _  _ = Nothing
andNest _ _ (Logic _ _ _) _  _ = Nothing
andNest _ _ (Not _)       _  _ = Nothing
andNest _ _ (Un _ _)      _  _ = Nothing
andNest _ _ (ZExt _ _)    _  _ = Nothing
andNest _ _ (SExt _ _)    _  _ = Nothing
andNest _ _ (Trunc _ _)   _  _ = Nothing
andNest _ _ (Sel _ _ _)   _  _ = Nothing
andNest _ _ (Unk _ _)     _  _ = Nothing
{-# COMPILE AGDA2HS andNest #-}

andIn c d o a b =
  if isAnd o then maybe Nothing (λ m2 → andNest c d a m2 (widthOf b)) (cntOf b)
  else (hiC o >>= λ s → prD c (wB a) a >>= λ pa → prD c (wB a) b >>= λ pb → Just (hiP (pib c) s (wB a) pa pb))
{-# COMPILE AGDA2HS andIn #-}

-- A load at a fixed address j steps past the start of the elements of an
-- object the configuration names: element j of it (obj[j], obj[j].f).
cstAt : PCfg → W → W → Integer → Integer → Integer → Ix → Maybe P
cstAt c w v kb sc jj (MkIx nm o s) = Just (ixP c w kb (wBits v) sc nm (exactP (pib c) (wBits v) (constP (pib c) v jj)) o s)
{-# COMPILE AGDA2HS cstAt #-}

-- (k a whole number j of steps of size sz past kb, j below 2^aw)
jOk : Integer → Integer → Integer → Integer → Bool
jOk aw sz kb k = (leI 0 (divI (subI k kb) sz) && ltI (divI (subI k kb) sz) (pow2 aw)) && eqI (addI kb (mulI (divI (subI k kb) sz) sz)) k
{-# COMPILE AGDA2HS jOk #-}

-- (sc a whole number m of steps of size sz, m below 2^aw)
mOk : Integer → Integer → Integer → Bool
mOk aw sz sc = (leI 0 (divI sc sz) && ltI (divI sc sz) (pow2 aw)) && eqI (mulI (divI sc sz) sz) sc
{-# COMPILE AGDA2HS mOk #-}

cstB : PCfg → W → W → Integer → IxB → Maybe P
cstB c w v k (MkIxB kb sc) =
  if jOk (wBits v) sc kb k
  then (pIx c kb sc (wBits w) >>= λ ix → cstAt c w v kb sc (divI (subI k kb) sc) ix)
  else Nothing
{-# COMPILE AGDA2HS cstB #-}

-- The printed index of an index term.
ixSub c (Const w k)     = prD c (wB (Const w k)) (Const w k)
ixSub c (RegE r)        = prD c (wB (RegE r)) (RegE r)
ixSub c (MemE w a)      = prD c (wB (MemE w a)) (MemE w a)
ixSub c (Bin o x b)     = maybe (prD c (wB (Bin o x b)) (Bin o x b)) (λ _ → prD c (wB x) x) (mulK (Bin o x b))
ixSub c (Shift o a b)   = maybe (prD c (wB (Shift o a b)) (Shift o a b)) (λ _ → prD c (wB a) a) (mulK (Shift o a b))
ixSub c (Rel o a b)     = prD c (wB (Rel o a b)) (Rel o a b)
ixSub c (Logic o a b)   = prD c (wB (Logic o a b)) (Logic o a b)
ixSub c (Not a)         = prD c (wB (Not a)) (Not a)
ixSub c (Un o a)        = prD c (wB (Un o a)) (Un o a)
ixSub c (ZExt w a)      = prD c (wB (ZExt w a)) (ZExt w a)
ixSub c (SExt w a)      = prD c (wB (SExt w a)) (SExt w a)
ixSub c (Trunc w a)     = prD c (wB (Trunc w a)) (Trunc w a)
ixSub c (Sel x a b)     = prD c (wB (Sel x a b)) (Sel x a b)
ixSub c (Unk w s)       = prD c (wB (Unk w s)) (Unk w s)
{-# COMPILE AGDA2HS ixSub #-}

-- An indexed load at a fixed address: the address an index term plus a
-- constant, which the configuration names.
ixAt : PCfg → W → Integer → Integer → Expr → Ix → Maybe P
ixAt c w k aw t (MkIx nm o s) = ixSub c t >>= λ i → Just (ixP c w k aw (ixSc t) nm (exactP (pib c) aw i) o s)
{-# COMPILE AGDA2HS ixAt #-}

-- Where the configuration names no object for the scaled index: the whole
-- term as the index, of an object of single units.
ixWhole c w k aw t (MkIx nm o s) = prE c t >>= λ i → Just (ixP c w k aw 1 nm (exactP (pib c) aw i) o s)
{-# COMPILE AGDA2HS ixWhole #-}

-- Where the scale is m times the size of the elements of an object the
-- configuration names: the index times m (only its low aw bits matter to
-- the address, which wraps around there).
-- (the index times m, of the index term's width v: by the index's
-- fields, as offI)
mulIx : Integer → Integer → W → Integer → P → P
mulIx ib aw v m (MkP e t ng w) = mulP aw (MkP e t ng w) (constP ib v m)
{-# COMPILE AGDA2HS mulIx #-}

ixAtM : PCfg → W → Integer → Integer → Expr → Integer → Ix → Maybe P
ixAtM c w k aw t m (MkIx nm o s) =
  ixSub c t >>= λ i → Just (ixP c w k aw (divI (ixSc t) m) nm (exactP (pib c) aw (mulIx (pib c) aw (widthOf t) m i)) o s)
{-# COMPILE AGDA2HS ixAtM #-}

ixMul : PCfg → W → Integer → Integer → Expr → Integer → Maybe P
ixMul c w k aw t m =
  if not (eqI aw 1) && eqI (ixSc t) (mulI (divI (ixSc t) m) m)
  then (pIx c k (divI (ixSc t) m) (wBits w) >>= λ ix → ixAtM c w k aw t m ix)
  else Nothing
{-# COMPILE AGDA2HS ixMul #-}

-- (the elements 2, 4 or 8 times smaller than the scale)
ixMuls : PCfg → W → Integer → Integer → Expr → Maybe P
ixMuls c w k aw t = maybe (maybe (ixMul c w k aw t 8) Just (ixMul c w k aw t 4)) Just (ixMul c w k aw t 2)
{-# COMPILE AGDA2HS ixMuls #-}

-- Where the constant is j elements of size sz past the start of the
-- elements of an object the configuration names, and the scale m of them:
-- the index (times m) plus j, of that object (only the low aw bits of it
-- matter to the address, which wraps there).
-- (the index plus jj, and the index times m plus jj, of the index term's
-- width v: by the index's fields, as ixIdx)
offI : Integer → Integer → W → Integer → P → P
offI ib aw v jj (MkP e t ng w) = addP aw (MkP e t ng w) (constP ib v jj)
{-# COMPILE AGDA2HS offI #-}

offMI : Integer → Integer → W → Integer → Integer → P → P
offMI ib aw v m jj (MkP e t ng w) = addP aw (mulP aw (MkP e t ng w) (constP ib v m)) (constP ib v jj)
{-# COMPILE AGDA2HS offMI #-}

ixOffAt : PCfg → W → Integer → Integer → Expr → Integer → Integer → Ix → Maybe P
ixOffAt c w kb aw t sz jj (MkIx nm o s) =
  ixSub c t >>= λ i → Just (ixP c w kb aw sz nm (exactP (pib c) aw (offI (pib c) aw (widthOf t) jj i)) o s)
{-# COMPILE AGDA2HS ixOffAt #-}

ixOffAtM : PCfg → W → Integer → Integer → Expr → Integer → Integer → Integer → Ix → Maybe P
ixOffAtM c w kb aw t sz m jj (MkIx nm o s) =
  ixSub c t >>= λ i → Just (ixP c w kb aw sz nm (exactP (pib c) aw (offMI (pib c) aw (widthOf t) m jj i)) o s)
{-# COMPILE AGDA2HS ixOffAtM #-}

-- (j and m below 2^aw, whole numbers of elements)
ixOffOk : Integer → Integer → Integer → Integer → Integer → Bool
ixOffOk aw sz sc kb k = jOk aw sz kb k && mOk aw sz sc
{-# COMPILE AGDA2HS ixOffOk #-}

ixOffB : PCfg → W → Integer → Integer → Expr → IxB → Maybe P
ixOffB c w k aw t (MkIxB kb sz) =
  if ixOffOk aw sz (ixSc t) kb k
  then (pIx c kb sz (wBits w) >>= λ ix →
          if eqI (ixSc t) sz then ixOffAt c w kb aw t sz (divI (subI k kb) sz) ix
          else ixOffAtM c w kb aw t sz (divI (ixSc t) sz) (divI (subI k kb) sz) ix)
  else Nothing
{-# COMPILE AGDA2HS ixOffB #-}

ixOff : PCfg → W → Integer → Integer → Expr → Maybe P
ixOff c w k aw t = pIxB c k (wBits w) >>= λ b → ixOffB c w k aw t b
{-# COMPILE AGDA2HS ixOff #-}

ixTry : PCfg → W → Integer → Expr → Maybe P
ixTry c w k t = maybe (maybe (maybe (ixOff c w k (wB t) t) Just (ixMuls c w k (wB t) t)) (ixWhole c w k (wB t) t) (pIx c k 1 (wBits w))) (ixAt c w k (wB t) t) (pIx c k (ixSc t) (wBits w))
{-# COMPILE AGDA2HS ixTry #-}

memIx c w (Const v k)   = pIxB c k (wBits w) >>= λ b → cstB c w v k b
memIx _ _ (RegE _)      = Nothing
memIx _ _ (MemE _ _)    = Nothing
memIx c w (Bin o t b)   =
  if isAdd o && not (eqI (wBits w) 1)
  then maybe (pixM c w t b) (λ k → ixTry c w k t) (cntOf b)
  else Nothing
memIx _ _ (Shift _ _ _) = Nothing
memIx _ _ (Rel _ _ _)   = Nothing
memIx _ _ (Logic _ _ _) = Nothing
memIx _ _ (Not _)       = Nothing
memIx _ _ (Un _ _)      = Nothing
memIx _ _ (ZExt _ _)    = Nothing
memIx _ _ (SExt _ _)    = Nothing
memIx _ _ (Trunc _ _)   = Nothing
memIx _ _ (Sel _ _ _)   = Nothing
memIx _ _ (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS memIx #-}

pixTry c w r t =
  if pPtr c (regName r) && maybe False isDeref (pAt c (regName r) 0 (wBits w))
  then (pElem c (regName r) >>= λ sz →
          if eqI (ixSc t) sz then (ixSub c t >>= λ i → Just (pixP c r w (ixSc t) (exactP (pib c) (wB t) i)))
          else if eqI sz 1 then (prE c t >>= λ i → Just (pixP c r w 1 (exactP (pib c) (wB t) i)))
          else Nothing)
  else Nothing
{-# COMPILE AGDA2HS pixTry #-}

pixM c w t b = maybe (maybe Nothing (λ r → pixTry c w r t) (regOf c b)) (λ r → pixTry c w r b) (regOf c t)
{-# COMPILE AGDA2HS pixM #-}

prE c e = prD c (wB e) e
{-# COMPILE AGDA2HS prE #-}

-- ---------------------------------------------------------------------------
-- What a pointer variable p is given

-- (an offset of more than half the addresses is one back)
normOff : Integer → Integer → Integer
normOff aw k = if leI (pow2 (subI aw 1)) k then subI k (pow2 aw) else k
{-# COMPILE AGDA2HS normOff #-}

stepJ : String → Integer → Integer → Integer → Maybe PE
stepJ q aw k sz = if ltI 0 sz && eqI (modI k sz) 0 then Just (PStep q aw (divI k sz) sz) else Nothing
{-# COMPILE AGDA2HS stepJ #-}

-- A pointer of p's kind, or some elements on from one.
stepP : PCfg → String → Reg → Integer → Maybe PE
stepP c p q k =
  if eqI k 0 then Just (PVar (regName q))
  else maybe Nothing (stepJ (regName q) (wBits (regW q)) (normOff (wBits (regW q)) k)) (pElem c p)
{-# COMPILE AGDA2HS stepP #-}

-- Else the number, converted to p's type.
castPE : PCfg → String → Expr → Maybe PE
castPE c p e = prE c e >>= λ a → Just (PCast (pPTy c p) (wB e) (pe (exactP (pib c) (wB e) a)))
{-# COMPILE AGDA2HS castPE #-}

prP : PCfg → String → Expr → Maybe PE
prP c p e =
  maybe (castPE c p e) Just
        (ptrReg c e >>= λ q → if pSame c p (regName q) then stepP c p q (ptrOff e) else Nothing)
{-# COMPILE AGDA2HS prP #-}

