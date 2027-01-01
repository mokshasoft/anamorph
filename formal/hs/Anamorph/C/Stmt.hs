module Anamorph.C.Stmt where

import           Anamorph.C.Syntax (CE, PE)

data CS = SSet String CE
        | SSetP String PE
        | SStore CE CE
        | SSetter String String CE
        | SSetT String String
        | SStoreT CE String
        | SText String

