module Anamorph.Isa.Arm.A32 where

import           Anamorph.Isa.Arm.Insn
  ( Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CPl, CVc, CVs)
  , Dp(OAdc, OAdd, OAnd, OBic, OEor, OMov, OMvn, OOrr, ORsb, ORsc, OSbc, OSub)
  , Insn(DataP, Long, Maal, MulA, MulS, Test, Top, Zeros)
  , Op2(ByImm, ByReg, Imm, Plain, Rrx)
  , Rn(LR, PC, R0, R1, R10, R11, R12, R2, R3, R4, R5, R6, R7, R8, R9, SP)
  , ShiftK(Asr, Lsl, Lsr, Ror)
  )
import           Anamorph.Isa.Table (Field(Fix, Free), Pattern, Row(MkRow), decodeBy)
import           Anamorph.Prim.GHC (divI, modI, pow2)

pick :: a -> [a] -> Integer -> a
pick d [] _ = d
pick d (x : xs) n = if (==) n 0 then x else pick d xs ((-) n 1)

regOf :: Integer -> Rn
regOf
  = pick PC
      [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, SP, LR]

condOf :: Integer -> Cond
condOf
  = pick CAl
      [CEq, CNe, CCs, CCc, CMi, CPl, CVs, CVc, CHi, CLs, CGe, CLt, CGt,
       CLe]

shiftOf :: Integer -> ShiftK
shiftOf = pick Ror [Lsl, Lsr, Asr]

expandImm :: Integer -> Integer -> Op2
expandImm r i
  = if (==) r 0 then Imm i Nothing else
      Imm (rotated i ((*) 2 r))
        (Just ((==) (divI (rotated i ((*) 2 r)) (pow2 31)) 1))
  where
    rotated :: Integer -> Integer -> Integer
    rotated x n
      = modI ((+) (divI x (pow2 n)) ((*) x (pow2 ((-) 32 n)))) (pow2 32)

immShift :: Rn -> ShiftK -> Integer -> Op2
immShift m k n = if (==) n 0 then none k else ByImm m k n
  where
    none :: ShiftK -> Op2
    none Lsl = Plain m
    none Lsr = ByImm m Lsr 32
    none Asr = ByImm m Asr 32
    none Ror = Rrx m

data OpK = ToRd Dp
         | Tests Dp
         | Moves Dp

opOf :: Integer -> OpK
opOf
  = pick (Moves OMvn)
      [ToRd OAnd, ToRd OEor, ToRd OSub, ToRd ORsb, ToRd OAdd, ToRd OAdc,
       ToRd OSbc, ToRd ORsc, Tests OAnd, Tests OEor, Tests OSub,
       Tests OAdd, ToRd OOrr, Moves OMov, ToRd OBic]

dataOf :: OpK -> Integer -> Integer -> Integer -> Op2 -> Maybe Insn
dataOf (ToRd o) s n d b
  = if (==) d 15 then Nothing else
      Just (DataP o ((==) s 1) (regOf d) (regOf n) b)
dataOf (Moves o) s n d b
  = if (==) d 15 || not ((==) n 0) then Nothing else
      Just (DataP o ((==) s 1) (regOf d) R0 b)
dataOf (Tests o) _ n d b
  = if (==) d 0 then Just (Test o (regOf n) b) else Nothing

data MulK = MMul
          | MMla
          | MUmaal
          | MMls
          | MLong Bool Bool

mulOf :: Integer -> MulK
mulOf
  = pick (MLong True True)
      [MMul, MMla, MUmaal, MMls, MLong False False, MLong False True,
       MLong True False]

twoOf :: Integer -> Integer -> Insn -> Maybe Insn
twoOf lo hi i = if (==) hi lo then Nothing else Just i

multiply ::
         MulK ->
           Bool -> Integer -> Integer -> Integer -> Integer -> Maybe Insn
multiply MMul s d a m n
  = if (==) a 0 then
      Just (MulA s (regOf d) (regOf n) (regOf m) Nothing) else Nothing
multiply MMla s d a m n
  = Just (MulA s (regOf d) (regOf n) (regOf m) (Just (regOf a)))
multiply MUmaal False d a m n
  = twoOf a d (Maal (regOf a) (regOf d) (regOf n) (regOf m))
multiply MUmaal True _ _ _ _ = Nothing
multiply MMls False d a m n
  = Just (MulS (regOf d) (regOf n) (regOf m) (regOf a))
multiply MMls True _ _ _ _ = Nothing
multiply (MLong sg ac) s d a m n
  = twoOf a d (Long sg ac s (regOf a) (regOf d) (regOf n) (regOf m))

data Group = Low
           | High
           | Flag

data Form = DImm Group
          | DShift Group
          | DByReg Group
          | DMul
          | DWide
          | DClz

groupBits :: Group -> Pattern
groupBits Low = [Free 1, Free 3, Fix 1 0]
groupBits High = [Free 1, Free 2, Fix 2 3]
groupBits Flag = [Fix 1 1, Free 2, Fix 2 2]

pImm :: Group -> Pattern
pImm g
  = Free 8 :
      (Free 4 : (Free 4 : (Free 4 : (groupBits g ++ [Fix 3 1, Free 4]))))

pShift :: Group -> Pattern
pShift g
  = Free 4 :
      (Fix 1 0 :
         (Free 2 :
            (Free 5 :
               (Free 4 : (Free 4 : (groupBits g ++ [Fix 3 0, Free 4]))))))

pByReg :: Group -> Pattern
pByReg g
  = Free 4 :
      (Fix 1 1 :
         (Free 2 :
            (Fix 1 0 :
               (Free 4 :
                  (Free 4 : (Free 4 : (groupBits g ++ [Fix 3 0, Free 4])))))))

pMul :: Pattern
pMul
  = [Free 4, Fix 4 9, Free 4, Free 4, Free 4, Free 1, Free 3,
     Fix 4 0, Free 4]

pWide :: Pattern
pWide = [Free 12, Free 4, Free 4, Fix 2 0, Free 1, Fix 5 6, Free 4]

pClz :: Pattern
pClz
  = [Free 4, Fix 4 1, Fix 4 15, Free 4, Fix 4 15, Fix 8 22, Free 4]

anyFields :: [Integer] -> Bool
anyFields _ = True

rowOf :: Pattern -> Form -> Row Form
rowOf p f = MkRow p anyFields f

table :: [Row Form]
table
  = [rowOf (pImm Low) (DImm Low), rowOf (pImm High) (DImm High),
     rowOf (pImm Flag) (DImm Flag), rowOf (pShift Low) (DShift Low),
     rowOf (pShift High) (DShift High),
     rowOf (pShift Flag) (DShift Flag), rowOf (pByReg Low) (DByReg Low),
     rowOf (pByReg High) (DByReg High),
     rowOf (pByReg Flag) (DByReg Flag), rowOf pMul DMul,
     rowOf pWide DWide, rowOf pClz DClz]

withCond :: Integer -> Maybe Insn -> Maybe (Cond, Insn)
withCond _ Nothing = Nothing
withCond c (Just i)
  = if (==) c 15 then Nothing else Just (condOf c, i)

noPc ::
     Integer ->
       Integer -> Integer -> Integer -> Maybe Insn -> Maybe Insn
noPc m r d n i
  = if (==) m 15 || (==) r 15 || (==) d 15 || (==) n 15 then Nothing
      else i

grouped ::
        Group ->
          (OpK -> Integer -> Maybe Insn) -> [Integer] -> Maybe (Cond, Insn)
grouped Low k [s, o, c] = withCond c (k (opOf o) s)
grouped High k [s, o, c] = withCond c (k (opOf ((+) 12 o)) s)
grouped Flag k [o, c] = withCond c (k (opOf ((+) 8 o)) 1)
grouped _ _ _ = Nothing

wide :: Integer -> Integer -> Integer -> Maybe Insn
wide h d v
  = if (==) d 15 then Nothing else
      Just
        (if (==) h 1 then Top (regOf d) v else
           DataP OMov False (regOf d) R0 (Imm v Nothing))

build :: Form -> [Integer] -> Maybe (Cond, Insn)
build (DImm g) (i : (r : (d : (n : vs))))
  = grouped g (\ o s -> dataOf o s n d (expandImm r i)) vs
build (DShift g) (m : (k : (h : (d : (n : vs)))))
  = grouped g
      (\ o s -> dataOf o s n d (immShift (regOf m) (shiftOf k) h))
      vs
build (DByReg g) (m : (k : (r : (d : (n : vs)))))
  = grouped g
      (\ o s ->
         noPc m r d n
           (dataOf o s n d (ByReg (regOf m) (shiftOf k) (regOf r))))
      vs
build DMul [n, m, a, d, s, o, c]
  = withCond c (noPc n m a d (multiply (mulOf o) ((==) s 1) d a m n))
build DWide [v, d, u, h, c]
  = withCond c (wide h d ((+) v ((*) 4096 u)))
build DClz [m, d, c]
  = withCond c (noPc m m d d (Just (Zeros (regOf d) (regOf m))))
build _ _ = Nothing

built :: Maybe (Form, [Integer]) -> Maybe (Cond, Insn)
built Nothing = Nothing
built (Just (f, vs)) = build f vs

decode :: Integer -> Maybe (Cond, Insn)
decode x = built (decodeBy table x)

