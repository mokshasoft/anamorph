module Anamorph.C.Syntax where

data CTy = Ty{sgn :: Bool, bits :: Integer}
             deriving (Eq, Show)

data CSh = CSl
         | CSr
         | CSa
             deriving (Eq, Show)

data COp = CAdd
         | CSub
         | CMul
         | CDiv
         | CMod
         | CShl
         | CShr
         | CAnd
         | COr
         | CXor
         | CLt
         | CLe
         | CGt
         | CGe
         | CEq
         | CNe
         | CLAnd
         | CLOr
         | CMulHi Bool Integer
         | CShv CSh Integer
         | CUdz
         | CSdz
             deriving (Eq, Show)

data CUop = CNeg
          | CInv
          | CNot
          | CClz Integer
          | CCtz Integer
          | CPop Integer
          | CSat Integer
              deriving (Eq, Show)

data AtS = ADeref
         | AIdx Integer
         | AFld String
             deriving (Eq, Show)

data CE = ELit Integer CTy
        | EVar String CTy
        | ELoad CTy CE
        | EGlob String CTy
        | EPVar String CTy
        | EPAt String Integer Integer AtS CTy
        | EIx String Integer CE Integer Integer AtS CTy
        | EPIx String Integer CE Integer CTy
        | EUnk String CTy
        | ECast CTy CE
        | EBin COp CE CE
        | EUn CUop CE
        | ESel CE CE CE
            deriving (Eq, Show)

data PE = PVar String
        | PStep String Integer Integer Integer
        | PCast String Integer CE
            deriving (Eq, Show)

