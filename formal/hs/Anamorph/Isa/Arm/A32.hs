module Anamorph.Isa.Arm.A32 where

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

modeOf :: Integer -> Integer -> Maybe Mode
modeOf p w
  = if (==) p 1 then Just (if (==) w 1 then Pre else Off) else
      if (==) w 1 then Nothing else Just Post

access :: Size -> Bool -> Integer -> Rn -> Addr -> Maybe Insn
access sz sg l t a
  = if (==) l 1 then Just (Ldr sz sg t a) else
      if sg then Nothing else Just (Str sz t a)

based ::
      Integer ->
        Integer -> Maybe Mode -> (Mode -> Maybe Insn) -> Maybe Insn
based _ _ Nothing _ = Nothing
based _ _ (Just Off) k = k Off
based n t (Just m) k
  = if (==) n 15 || (==) n t then Nothing else k m

transfer ::
         Size ->
           Bool ->
             Op2 ->
               Integer ->
                 Integer -> Integer -> Integer -> Integer -> Integer -> Maybe Insn
transfer sz sg b t n l w u p
  = if (==) t 15 then Nothing else
      based n t (modeOf p w)
        (\ m -> access sz sg l (regOf t) (At (regOf n) ((==) u 1) b m))

offsetReg :: Integer -> Maybe Insn -> Maybe Insn
offsetReg m i = if (==) m 15 then Nothing else i

maybeReg :: Integer -> Maybe Rn
maybeReg n = if (==) n 15 then Nothing else Just (regOf n)

within :: Integer -> Integer -> Insn -> Maybe Insn
within o n i = if (<=) ((+) o n) 32 then Just i else Nothing

bitsTo :: Integer -> Integer -> Integer -> Integer -> Maybe Insn
bitsTo l o d n
  = if (<=) o l then
      Just (Insert o ((+) ((-) l o) 1) (regOf d) (maybeReg n)) else
      Nothing

turned :: Integer -> Integer -> Op2
turned m r
  = if (==) r 0 then Plain (regOf m) else
      ByImm (regOf m) Ror ((*) 8 r)

lowRegs :: [Rn]
lowRegs
  = [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, SP, LR]

chosen :: [Rn] -> Integer -> [Rn]
chosen [] _ = []
chosen (r : rs) x
  = if (==) (modI x 2) 1 then r : chosen rs (divI x 2) else
      chosen rs (divI x 2)

bytesOf :: [Rn] -> Integer
bytesOf [] = 0
bytesOf (_ : rs) = (+) 4 (bytesOf rs)

numOf :: Rn -> Integer
numOf R0 = 0
numOf R1 = 1
numOf R2 = 2
numOf R3 = 3
numOf R4 = 4
numOf R5 = 5
numOf R6 = 6
numOf R7 = 7
numOf R8 = 8
numOf R9 = 9
numOf R10 = 10
numOf R11 = 11
numOf R12 = 12
numOf SP = 13
numOf LR = 14
numOf PC = 15

among :: Integer -> [Rn] -> Bool
among _ [] = False
among n (r : rs) = (==) (numOf r) n || among n rs

isFirst :: Integer -> [Rn] -> Bool
isFirst _ [] = False
isFirst n (r : _) = (==) (numOf r) n

startOf :: Bool -> Bool -> Integer -> Integer
startOf True p _ = if p then 4 else 0
startOf False p k = if p then (-) 0 k else (-) 4 k

changeOf :: Bool -> Integer -> Integer
changeOf u k = if u then k else (-) 0 k

several ::
        Bool -> Integer -> Bool -> Bool -> Bool -> [Rn] -> Maybe Insn
several b n w u p rs
  = if
      (==) n 15 ||
        null rs || w && among n rs && (b || not (isFirst n rs))
      then Nothing else
      Just
        ((if b then Ldm else Stm) (regOf n) (startOf u p (bytesOf rs))
           (if w then Just (changeOf u (bytesOf rs)) else Nothing)
           rs)

leaving :: Integer -> Bool -> Bool -> Bool -> [Rn] -> Maybe Insn
leaving n w u p rs
  = if (==) n 15 || w && among n rs then Nothing else
      Just
        (Leave (regOf n) (startOf u p ((+) 4 (bytesOf rs)))
           (if w then Just (changeOf u ((+) 4 (bytesOf rs))) else Nothing)
           rs)

popped ::
       Integer ->
         Integer ->
           Integer -> Integer -> Integer -> Integer -> Integer -> Maybe Insn
popped i n l w b u p
  = if
      (==) n 13 &&
        (==) i 4 &&
          (==) l 1 && (==) w 0 && (==) b 0 && (==) u 1 && (==) p 0
      then Just (Leave SP 0 (Just 4) []) else Nothing

data Group = Low
           | High
           | Flag

data Form = DImm Group
          | DShift Group
          | DByReg Group
          | DMul
          | DWide
          | DClz
          | DLoadI
          | DLoadR
          | DHalfI
          | DHalfR
          | DSignI
          | DSignR
          | DField
          | DInsert
          | DExt
          | DSeveral
          | DJump
          | DBack
          | DLeave
          | DLink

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

pLoadI :: Pattern
pLoadI
  = [Free 12, Free 4, Free 4, Free 1, Free 1, Free 1, Free 1, Free 1,
     Fix 3 2, Free 4]

pLoadR :: Pattern
pLoadR
  = [Free 4, Fix 1 0, Free 2, Free 5, Free 4, Free 4, Free 1, Free 1,
     Free 1, Free 1, Free 1, Fix 3 3, Free 4]

pHalfI :: Pattern
pHalfI
  = [Free 4, Fix 4 11, Free 4, Free 4, Free 4, Free 1, Free 1,
     Fix 1 1, Free 1, Free 1, Fix 3 0, Free 4]

pHalfR :: Pattern
pHalfR
  = [Free 4, Fix 4 11, Fix 4 0, Free 4, Free 4, Free 1, Free 1,
     Fix 1 0, Free 1, Free 1, Fix 3 0, Free 4]

pSignI :: Pattern
pSignI
  = [Free 4, Fix 1 1, Free 1, Fix 2 3, Free 4, Free 4, Free 4,
     Free 1, Free 1, Fix 1 1, Free 1, Free 1, Fix 3 0, Free 4]

pSignR :: Pattern
pSignR
  = [Free 4, Fix 1 1, Free 1, Fix 2 3, Fix 4 0, Free 4, Free 4,
     Free 1, Free 1, Fix 1 0, Free 1, Free 1, Fix 3 0, Free 4]

pField :: Pattern
pField
  = [Free 4, Fix 3 5, Free 5, Free 4, Free 5, Fix 1 1, Free 1,
     Fix 5 15, Free 4]

pInsert :: Pattern
pInsert
  = [Free 4, Fix 3 1, Free 5, Free 4, Free 5, Fix 7 62, Free 4]

pExt :: Pattern
pExt
  = [Free 4, Fix 4 7, Fix 2 0, Free 2, Free 4, Free 4, Free 1,
     Fix 1 1, Free 1, Fix 5 13, Free 4]

pSeveral :: Pattern
pSeveral
  = [Free 15, Fix 1 0, Free 4, Free 1, Free 1, Fix 1 0, Free 1,
     Free 1, Fix 3 4, Free 4]

pJump :: Pattern
pJump = [Free 24, Fix 4 10, Free 4]

pBack :: Pattern
pBack = [Fix 4 14, Fix 4 1, Fix 12 4095, Fix 8 18, Free 4]

pLeave :: Pattern
pLeave
  = [Free 15, Fix 1 1, Free 4, Fix 1 1, Free 1, Fix 1 0, Free 1,
     Free 1, Fix 3 4, Free 4]

pLink :: Pattern
pLink = [Free 24, Fix 4 11, Free 4]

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
     rowOf pWide DWide, rowOf pClz DClz, rowOf pLoadI DLoadI,
     rowOf pLoadR DLoadR, rowOf pHalfI DHalfI, rowOf pHalfR DHalfR,
     rowOf pSignI DSignI, rowOf pSignR DSignR, rowOf pField DField,
     rowOf pInsert DInsert, rowOf pExt DExt, rowOf pSeveral DSeveral,
     rowOf pJump DJump, rowOf pBack DBack, rowOf pLeave DLeave,
     rowOf pLink DLink]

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

jumpBy :: Integer -> Integer
jumpBy x = (*) 4 (if (<=) 8388608 x then (-) x 16777216 else x)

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
build DLoadI [i, t, n, l, w, b, u, p, c]
  = withCond c
      (if (==) t 15 then popped i n l w b u p else
         transfer (if (==) b 1 then SByte else SWord) False (Imm i Nothing)
           t
           n
           l
           w
           u
           p)
build DLoadR [m, k, h, t, n, l, w, b, u, p, c]
  = withCond c
      (offsetReg m
         (transfer (if (==) b 1 then SByte else SWord) False
            (immShift (regOf m) (shiftOf k) h)
            t
            n
            l
            w
            u
            p))
build DHalfI [i, j, t, n, l, w, u, p, c]
  = withCond c
      (transfer SHalf False (Imm ((+) i ((*) 16 j)) Nothing) t n l w u p)
build DHalfR [m, t, n, l, w, u, p, c]
  = withCond c
      (offsetReg m (transfer SHalf False (Plain (regOf m)) t n l w u p))
build DSignI [i, h, j, t, n, l, w, u, p, c]
  = withCond c
      (transfer (if (==) h 1 then SHalf else SByte) True
         (Imm ((+) i ((*) 16 j)) Nothing)
         t
         n
         l
         w
         u
         p)
build DSignR [m, h, t, n, l, w, u, p, c]
  = withCond c
      (offsetReg m
         (transfer (if (==) h 1 then SHalf else SByte) True
            (Plain (regOf m))
            t
            n
            l
            w
            u
            p))
build DField [m, o, d, k, u, c]
  = withCond c
      (noPc m m d d
         (within o ((+) k 1)
            (Bits (not ((==) u 1)) o ((+) k 1) (regOf d) Nothing
               (Plain (regOf m)))))
build DInsert [n, o, d, l, c]
  = withCond c (noPc d d d d (bitsTo l o d n))
build DExt [m, r, d, n, h, u, c]
  = withCond c
      (noPc m m d d
         (Just
            (Bits (not ((==) u 1)) 0 (if (==) h 1 then 16 else 8) (regOf d)
               (maybeReg n)
               (turned m r))))
build DSeveral [x, n, l, w, u, p, c]
  = withCond c
      (several ((==) l 1) n ((==) w 1) ((==) u 1) ((==) p 1)
         (chosen lowRegs x))
build DJump [x, c] = withCond c (Just (Jump (jumpBy x)))
build DLink [x, c] = withCond c (Just (Link (jumpBy x)))
build DBack [c] = withCond c (Just Back)
build DLeave [x, n, w, u, p, c]
  = withCond c
      (leaving n ((==) w 1) ((==) u 1) ((==) p 1) (chosen lowRegs x))
build _ _ = Nothing

built :: Maybe (Form, [Integer]) -> Maybe (Cond, Insn)
built Nothing = Nothing
built (Just (f, vs)) = build f vs

decode :: Integer -> Maybe (Cond, Insn)
decode x = built (decodeBy table x)

