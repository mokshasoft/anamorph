module Anamorph.Isa.Arm.Lift where

import           Anamorph.IR.Expr
  ( BinOp(Add, And, Mul, Or, Sub, Xor)
  , Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(MkReg)
  , RelOp(Eq, Le, Lt, Ne, UGt)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz)
  , W(W1, W16, W32, W64, W8)
  )
import           Anamorph.IR.Simplify (cnst, kOf)
import           Anamorph.Isa.Arm.Insn
  ( Addr(At)
  , Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CPl, CVc, CVs)
  , Dp(OAdc, OAdd, OAnd, OBic, OEor, OMov, OMvn, OOrr, ORsb, ORsc, OSbc, OSub)
  , Insn
        ( Back, Bits, DataP, Insert, Jump, Ldm, Ldr, Leave, Link, Long, Maal, MulA, MulS, Stm, Str,
          Test, Top, Zeros )
  , Mode(Off, Post, Pre)
  , Op2(ByImm, ByReg, Imm, Plain, Rrx)
  , Rn(LR, PC, R0, R1, R10, R11, R12, R2, R3, R4, R5, R6, R7, R8, R9, SP)
  , ShiftK(Asr, Lsl, Lsr, Ror)
  , Size(SByte, SHalf, SWord)
  )
import           Anamorph.Isa.Build
  ( addC
  , borrowC
  , carryAdd
  , carryAddC
  , negB
  , overAdd
  , overSub
  , subC
  , unborrowed
  , zeroB
  )
import           Anamorph.Isa.Build.Bits (asBit, bitB, fieldB, insertB, joinB, lowB, rotB, signB)
import           Anamorph.Isa.Writes (Write(ToMem, ToReg))
import           Anamorph.Prim.GHC (modI)

nameR :: Rn -> String
nameR R0 = "r0"
nameR R1 = "r1"
nameR R2 = "r2"
nameR R3 = "r3"
nameR R4 = "r4"
nameR R5 = "r5"
nameR R6 = "r6"
nameR R7 = "r7"
nameR R8 = "r8"
nameR R9 = "sb"
nameR R10 = "sl"
nameR R11 = "fp"
nameR R12 = "ip"
nameR SP = "sp"
nameR LR = "lr"
nameR PC = "pc"

core :: Rn -> Reg
core n = MkReg (nameR n) W32

ccEQ :: Reg
ccEQ = MkReg "cc.eq" W1

ccCS :: Reg
ccCS = MkReg "cc.cs" W1

ccMI :: Reg
ccMI = MkReg "cc.mi" W1

ccVS :: Reg
ccVS = MkReg "cc.vs" W1

ccHI :: Reg
ccHI = MkReg "cc.hi" W1

ccLT :: Reg
ccLT = MkReg "cc.lt" W1

ccLE :: Reg
ccLE = MkReg "cc.le" W1

k32 :: Integer -> Expr
k32 = cnst W32

readR :: Integer -> Rn -> Expr
readR pc PC = k32 pc
readR _ n = RegE (core n)

condE :: Cond -> Expr
condE CEq = RegE ccEQ
condE CNe = Not (RegE ccEQ)
condE CCs = RegE ccCS
condE CCc = Not (RegE ccCS)
condE CMi = RegE ccMI
condE CPl = Not (RegE ccMI)
condE CVs = RegE ccVS
condE CVc = Not (RegE ccVS)
condE CHi = RegE ccHI
condE CLs = Not (RegE ccHI)
condE CGe = Not (RegE ccLT)
condE CLt = RegE ccLT
condE CGt = Not (RegE ccLE)
condE CLe = RegE ccLE
condE CAl = cnst W1 1

data Shifted = MkShifted{shVal :: Expr, shCy :: Expr}

carryBit :: Bool -> Expr
carryBit True = cnst W1 1
carryBit False = cnst W1 0

rotated :: Expr -> Integer -> Expr
rotated x n = rotB x (k32 n) (k32 ((-) 32 n))

byImm :: ShiftK -> Expr -> Integer -> Shifted
byImm Lsl x n
  = MkShifted (Shift Shl x (k32 n)) (bitB x (k32 ((-) 32 n)))
byImm Lsr x n
  = MkShifted (Shift Shr x (k32 n)) (bitB x (k32 ((-) n 1)))
byImm Asr x n
  = MkShifted (Shift Sar x (k32 n)) (asBit x (k32 ((-) n 1)))
byImm Ror x n
  = MkShifted (rotated x (modI n 32))
      (bitB (rotated x (modI n 32)) (k32 31))

rotatedBy :: Expr -> Expr -> Expr
rotatedBy x n = rotB x n (Bin Sub (k32 32) n)

byCount :: ShiftK -> Expr -> Expr -> Shifted
byCount Lsl x n
  = MkShifted (Shift Shl x n) (bitB x (Bin Sub (k32 32) n))
byCount Lsr x n
  = MkShifted (Shift Shr x n) (bitB x (Bin Sub n (k32 1)))
byCount Asr x n
  = MkShifted (Shift Sar x n) (asBit x (Bin Sub n (k32 1)))
byCount Ror x n
  = MkShifted (rotatedBy x (lowB 5 n))
      (bitB (rotatedBy x (lowB 5 n)) (k32 31))

orKept :: Expr -> Shifted -> Shifted
orKept n s
  = MkShifted (shVal s) (Sel (zeroB n) (RegE ccCS) (shCy s))

op2E :: Integer -> Op2 -> Shifted
op2E _ (Imm v Nothing) = MkShifted (k32 v) (RegE ccCS)
op2E _ (Imm v (Just c)) = MkShifted (k32 v) (carryBit c)
op2E pc (Plain m) = MkShifted (readR pc m) (RegE ccCS)
op2E pc (ByImm m k n)
  = if (==) n 0 then MkShifted (readR pc m) (RegE ccCS) else
      byImm k (readR pc m) n
op2E pc (Rrx m)
  = MkShifted
      (Bin Or (Shift Shr (readR pc m) (k32 1))
         (Shift Shl (ZExt W32 (RegE ccCS)) (k32 31)))
      (bitB (readR pc m) (k32 0))
op2E pc (ByReg m k r)
  = orKept (lowB 8 (readR pc r))
      (byCount k (readR pc m) (lowB 8 (readR pc r)))

data FlagsE = MkFlagsE{feEQ :: Expr, feCS :: Expr, feMI :: Expr,
                       feVS :: Expr, feHI :: Expr, feLT :: Expr, feLE :: Expr}

fromZNCV :: Expr -> Expr -> Expr -> Expr -> FlagsE
fromZNCV z n c v
  = MkFlagsE z c n v (Logic LAnd c (Not z)) (Rel Ne n v)
      (Logic LOr z (Rel Ne n v))

compared :: Expr -> Expr -> FlagsE
compared a b
  = MkFlagsE (Rel Eq a b) (unborrowed a b) (negB (Bin Sub a b))
      (overSub a b (Bin Sub a b))
      (Rel UGt a b)
      (Rel Lt a b)
      (Rel Le a b)

data ResE = MkResE{reVal :: Expr, reFlags :: FlagsE}

logicE :: Expr -> Expr -> ResE
logicE v c = MkResE v (fromZNCV (zeroB v) (negB v) c (RegE ccVS))

addE :: Expr -> Expr -> ResE
addE a b
  = MkResE (Bin Add a b)
      (fromZNCV (zeroB (Bin Add a b)) (negB (Bin Add a b)) (carryAdd a b)
         (overAdd a b (Bin Add a b)))

subE :: Expr -> Expr -> ResE
subE a b = MkResE (Bin Sub a b) (compared a b)

adcE :: Expr -> Expr -> ResE
adcE a b
  = MkResE r
      (fromZNCV (zeroB r) (negB r) (carryAddC a r (RegE ccCS))
         (overAdd a b r))
  where
    r :: Expr
    r = addC a b (RegE ccCS)

sbcE :: Expr -> Expr -> ResE
sbcE a b
  = MkResE r
      (fromZNCV (zeroB r) (negB r) (Not (borrowC a b (Not (RegE ccCS))))
         (overSub a b r))
  where
    r :: Expr
    r = subC a b (Not (RegE ccCS))

complE :: Expr -> Expr
complE a = Bin Xor a (k32 4294967295)

aluE :: Dp -> Expr -> Shifted -> ResE
aluE OAnd x s = logicE (Bin And x (shVal s)) (shCy s)
aluE OEor x s = logicE (Bin Xor x (shVal s)) (shCy s)
aluE OOrr x s = logicE (Bin Or x (shVal s)) (shCy s)
aluE OBic x s = logicE (Bin And x (complE (shVal s))) (shCy s)
aluE OMov _ s = logicE (shVal s) (shCy s)
aluE OMvn _ s = logicE (complE (shVal s)) (shCy s)
aluE OAdd x s = addE x (shVal s)
aluE OAdc x s = adcE x (shVal s)
aluE OSub x s = subE x (shVal s)
aluE OSbc x s = sbcE x (shVal s)
aluE ORsb x s = subE (shVal s) x
aluE ORsc x s = sbcE (shVal s) x

flagWrites :: FlagsE -> [Write]
flagWrites f
  = [ToReg ccEQ (feEQ f), ToReg ccCS (feCS f), ToReg ccMI (feMI f),
     ToReg ccVS (feVS f), ToReg ccHI (feHI f), ToReg ccLT (feLT f),
     ToReg ccLE (feLE f)]

putE :: Bool -> Rn -> ResE -> [Write]
putE True d e
  = flagWrites (reFlags e) ++ [ToReg (core d) (reVal e)]
putE False d e = [ToReg (core d) (reVal e)]

keptE :: Expr -> ResE
keptE v = logicE v (RegE ccCS)

pairE :: Bool -> Rn -> Rn -> Expr -> [Write]
pairE True lo hi e
  = flagWrites (fromZNCV (zeroB e) (negB e) (RegE ccCS) (RegE ccVS))
      ++ pairE False lo hi e
pairE False lo hi e
  = [ToReg (core lo) (Trunc W32 e),
     ToReg (core hi) (Trunc W32 (Shift Shr e (k32 32)))]

plusE :: Integer -> Expr -> Maybe Rn -> Expr
plusE _ e Nothing = e
plusE pc e (Just a) = Bin Add e (readR pc a)

fieldE :: Bool -> Integer -> Integer -> Expr -> Expr
fieldE True o n e = signB n (Shift Shr e (kOf e o))
fieldE False o n e = fieldB o n e

addendE :: Integer -> Maybe Rn -> Expr
addendE _ Nothing = k32 0
addendE pc (Just a) = readR pc a

wideE :: Bool -> Expr -> Expr
wideE True e = SExt W64 e
wideE False e = ZExt W64 e

productE :: Bool -> Expr -> Expr -> Expr
productE sg n m = Bin Mul (wideE sg n) (wideE sg m)

longE :: Bool -> Expr -> Expr -> Expr -> Expr
longE False p _ _ = p
longE True p lo hi = Bin Add p (joinB W64 32 hi lo)

baseE :: Integer -> Rn -> Expr
baseE pc PC = k32 ((-) pc (modI pc 4))
baseE _ n = RegE (core n)

movedE :: Integer -> Rn -> Bool -> Op2 -> Expr
movedE pc n True b = Bin Add (baseE pc n) (shVal (op2E pc b))
movedE pc n False b = Bin Sub (baseE pc n) (shVal (op2E pc b))

addressE :: Integer -> Addr -> Expr
addressE pc (At n _ _ Post) = baseE pc n
addressE pc (At n add b Off) = movedE pc n add b
addressE pc (At n add b Pre) = movedE pc n add b

backE :: Integer -> Addr -> [Write]
backE _ (At _ _ _ Off) = []
backE pc (At n add b Pre) = [ToReg (core n) (movedE pc n add b)]
backE pc (At n add b Post) = [ToReg (core n) (movedE pc n add b)]

loadE :: Size -> Bool -> Expr -> Expr
loadE SWord _ a = MemE W32 a
loadE SHalf True a = SExt W32 (MemE W16 a)
loadE SHalf False a = ZExt W32 (MemE W16 a)
loadE SByte True a = SExt W32 (MemE W8 a)
loadE SByte False a = ZExt W32 (MemE W8 a)

storeE :: Size -> Expr -> Expr
storeE SWord e = e
storeE SHalf e = Trunc W16 e
storeE SByte e = Trunc W8 e

atE :: Rn -> Integer -> Expr
atE n o = Bin Add (RegE (core n)) (k32 o)

loadsE :: Rn -> Integer -> [Rn] -> [Write]
loadsE _ _ [] = []
loadsE n o (t : ts)
  = ToReg (core t) (MemE W32 (atE n o)) : loadsE n ((+) o 4) ts

storesE :: Rn -> Integer -> [Rn] -> [Write]
storesE _ _ [] = []
storesE n o (t : ts)
  = ToMem (atE n o) (RegE (core t)) : storesE n ((+) o 4) ts

addedE :: Maybe Integer -> Rn -> [Write]
addedE Nothing _ = []
addedE (Just z) n = [ToReg (core n) (atE n z)]

writes :: Integer -> Insn -> [Write]
writes _ (Jump _) = []
writes _ Back = []
writes pc (Link _) = putE False LR (keptE (k32 ((-) pc 4)))
writes _ (Leave n o z ts) = loadsE n o ts ++ addedE z n
writes _ (Ldm n o z ts) = loadsE n o ts ++ addedE z n
writes _ (Stm n o z ts) = storesE n o ts ++ addedE z n
writes pc (Bits sg o n d a b)
  = putE False d
      (keptE (plusE pc (fieldE sg o n (shVal (op2E pc b))) a))
writes pc (Insert o n d a)
  = putE False d (keptE (insertB o n (addendE pc a) (readR pc d)))
writes pc (Ldr sz sg t a)
  = ToReg (core t) (loadE sz sg (addressE pc a)) : backE pc a
writes pc (Str sz t a)
  = ToMem (addressE pc a) (storeE sz (readR pc t)) : backE pc a
writes pc (DataP o sf d n b)
  = putE sf d (aluE o (readR pc n) (op2E pc b))
writes pc (Test o n b)
  = flagWrites (reFlags (aluE o (readR pc n) (op2E pc b)))
writes pc (MulA sf d n m a)
  = putE sf d
      (keptE (plusE pc (Bin Mul (readR pc n) (readR pc m)) a))
writes pc (MulS d n m a)
  = putE False d
      (keptE (Bin Sub (readR pc a) (Bin Mul (readR pc n) (readR pc m))))
writes pc (Long sg ac sf lo hi n m)
  = pairE sf lo hi
      (longE ac (productE sg (readR pc n) (readR pc m)) (readR pc lo)
         (readR pc hi))
writes pc (Maal lo hi n m)
  = pairE False lo hi
      (Bin Add
         (Bin Add (productE False (readR pc n) (readR pc m))
            (ZExt W64 (readR pc lo)))
         (ZExt W64 (readR pc hi)))
writes pc (Top d v)
  = putE False d (keptE (insertB 16 16 (k32 v) (readR pc d)))
writes pc (Zeros d m) = putE False d (keptE (Un Clz (readR pc m)))

guarded :: Expr -> [Write] -> [Write]
guarded _ [] = []
guarded g (ToReg r e : ws)
  = ToReg r (Sel g e (RegE r)) : guarded g ws
guarded g (w : ws) = w : guarded g ws

touches :: Insn -> Bool
touches (Ldr _ _ _ _) = True
touches (Str _ _ _) = True
touches (Ldm _ _ _ _) = True
touches (Jump _) = True
touches Back = True
touches (Link _) = True
touches (Leave _ _ _ _) = True
touches (Stm _ _ _ _) = True
touches _ = False

jumps :: Insn -> Bool
jumps (Jump _) = True
jumps _ = False

leaves :: Insn -> Bool
leaves (Jump _) = True
leaves Back = True
leaves (Link _) = True
leaves (Leave _ _ _ _) = True
leaves _ = False

unless :: Bool -> [Write] -> Maybe [Write]
unless True _ = Nothing
unless False ws = Just ws

lift :: Integer -> Cond -> Insn -> Maybe [Write]
lift pc CAl i = unless (leaves i) (writes pc i)
lift pc c i = unless (touches i) (guarded (condE c) (writes pc i))

