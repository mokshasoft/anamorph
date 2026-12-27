module Anamorph.Flow.Frame.Slots.Widths where

import           Anamorph.Flow.Frame.Slots.Types (Region, rgVar)
import           Anamorph.IR.Expr (Expr(RegE))
import           Anamorph.IR.Stmt (Block(MkBlock), Stmt(Assign), Term(TEnd))

regionsVersion :: [Region] -> [Block]
regionsVersion gs
  = [MkBlock 0 (map (\ g -> Assign (rgVar g) (RegE (rgVar g))) gs)
       TEnd]

