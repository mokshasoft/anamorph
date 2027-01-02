module Anamorph.Isa.Arm.Insn where

data Rn = R0
        | R1
        | R2
        | R3
        | R4
        | R5
        | R6
        | R7
        | R8
        | R9
        | R10
        | R11
        | R12
        | SP
        | LR
        | PC

data Cond = CEq
          | CNe
          | CCs
          | CCc
          | CMi
          | CPl
          | CVs
          | CVc
          | CHi
          | CLs
          | CGe
          | CLt
          | CGt
          | CLe
          | CAl

data ShiftK = Lsl
            | Lsr
            | Asr
            | Ror

data Op2 = Imm Integer (Maybe Bool)
         | Plain Rn
         | ByImm Rn ShiftK Integer
         | Rrx Rn
         | ByReg Rn ShiftK Rn

data Dp = OAnd
        | OEor
        | OSub
        | ORsb
        | OAdd
        | OAdc
        | OSbc
        | ORsc
        | OOrr
        | OMov
        | OBic
        | OMvn

data Insn = DataP Dp Bool Rn Rn Op2
          | Test Dp Rn Op2
          | MulA Bool Rn Rn Rn (Maybe Rn)
          | MulS Rn Rn Rn Rn
          | Long Bool Bool Bool Rn Rn Rn Rn
          | Maal Rn Rn Rn Rn
          | Top Rn Integer
          | Zeros Rn Rn

