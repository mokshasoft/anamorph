module Anamorph.Isa.Arm.A32 where

import           Anamorph.Isa.Arm.Insn
  ( Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CPl, CVc, CVs)
  , Dp(OAdc, OAdd, OAnd, OBic, OEor, OMov, OMvn, OOrr, ORsb, ORsc, OSbc, OSub)
  , Insn(DataP, Test)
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
dataOf (Tests o) s n d b
  = if (==) s 1 && (==) d 0 then Just (Test o (regOf n) b) else
      Nothing

data Form = DImm
          | DShift
          | DByReg

pImm :: Pattern
pImm
  = [Free 8, Free 4, Free 4, Free 4, Free 1, Free 4, Fix 3 1, Free 4]

pShift :: Pattern
pShift
  = [Free 4, Fix 1 0, Free 2, Free 5, Free 4, Free 4, Free 1, Free 4,
     Fix 3 0, Free 4]

pByReg :: Pattern
pByReg
  = [Free 4, Fix 1 1, Free 2, Fix 1 0, Free 4, Free 4, Free 4,
     Free 1, Free 4, Fix 3 0, Free 4]

anyFields :: [Integer] -> Bool
anyFields _ = True

table :: [Row Form]
table
  = [MkRow pImm anyFields DImm, MkRow pShift anyFields DShift,
     MkRow pByReg anyFields DByReg]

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

build :: Form -> [Integer] -> Maybe (Cond, Insn)
build DImm [i, r, d, n, s, o, c]
  = withCond c (dataOf (opOf o) s n d (expandImm r i))
build DShift [m, k, h, d, n, s, o, c]
  = withCond c
      (dataOf (opOf o) s n d (immShift (regOf m) (shiftOf k) h))
build DByReg [m, k, r, d, n, s, o, c]
  = withCond c
      (noPc m r d n
         (dataOf (opOf o) s n d (ByReg (regOf m) (shiftOf k) (regOf r))))
build _ _ = Nothing

built :: Maybe (Form, [Integer]) -> Maybe (Cond, Insn)
built Nothing = Nothing
built (Just (f, vs)) = build f vs

decode :: Integer -> Maybe (Cond, Insn)
decode x = built (decodeBy table x)

