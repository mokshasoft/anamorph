module Anamorph.Flow.Frame.Slots.Widths where

import           Anamorph.Flow.FixCall (Sigs, isSlot)
import           Anamorph.Flow.Frame.Slots.Types (Region, rgVar)
import           Anamorph.Flow.Frame.Sp (sp0Name)
import           Anamorph.IR.Expr (Expr(RegE), Reg(regName))
import           Anamorph.IR.Stmt (Block(MkBlock), Stmt(Assign), Term(TEnd))

regionsVersion :: [Region] -> [Block]
regionsVersion gs
  = [MkBlock 0 (map (\ g -> Assign (rgVar g) (RegE (rgVar g))) gs)
       TEnd]

nameIn :: [String] -> String -> Bool
nameIn ns n = isSlot n || elem n ns

namesIn :: [String] -> [String] -> Bool
namesIn ns xs = all (nameIn ns) xs

sigsIn :: [String] -> Sigs -> Bool
sigsIn ns sigs
  = all (\ tp -> namesIn ns (map (\ r -> regName r) (snd tp))) sigs

retsIn :: [String] -> [[String]] -> Bool
retsIn ns rss = all (namesIn ns) rss

plainIn :: [String] -> String -> Bool
plainIn over n = not (elem n over || (Prelude.==) n sp0Name)

retsPlainIn :: [String] -> [[String]] -> Bool
retsPlainIn over rss = all (all (plainIn over)) rss

