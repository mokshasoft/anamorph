module Anamorph.Flow.Model where

import           Anamorph.IR.EvalI (bitsI)
import           Anamorph.IR.Expr (Reg(regW))

type Rows = [(String, [String])]

viewOf :: Rows -> String -> Maybe ([String], [String])
viewOf [] _ = Nothing
viewOf ((w, ps) : rs) r
  = if (Prelude.==) r w then Just (w : ps, ps) else
      if elem r ps then Just ([r, w], []) else viewOf rs r

overlapsOf :: Rows -> String -> [String]
overlapsOf rs n = maybe [n] (\ r -> fst r) (viewOf rs n)

viewParts :: Rows -> String -> [String]
viewParts rs n = maybe [] (\ r -> snd r) (viewOf rs n)

partsOf :: Rows -> String -> [String]
partsOf rs r = r : viewParts rs r

widthAt :: (String -> Maybe Reg) -> String -> Integer
widthAt regAt n = maybe 0 (\ q -> bitsI (regW q)) (regAt n)

sumWidths :: (String -> Maybe Reg) -> [String] -> Integer
sumWidths _ [] = 0
sumWidths regAt (p : ps)
  = (+) (widthAt regAt p) (sumWidths regAt ps)

splitBy :: (String -> Maybe Reg) -> String -> [String] -> [String]
splitBy _ _ [] = []
splitBy regAt r (p : ps)
  = if (==) (sumWidths regAt (p : ps)) (widthAt regAt r) then p : ps
      else []

splitOf :: Rows -> (String -> Maybe Reg) -> String -> [String]
splitOf rs regAt r = splitBy regAt r (viewParts rs r)

