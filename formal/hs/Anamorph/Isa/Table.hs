module Anamorph.Isa.Table where

import           Anamorph.Prim.GHC (divI, modI, pow2)
import           Data.Bits ((.&.))

data Field = Fix Integer Integer
           | Free Integer

type Pattern = [Field]

consM :: Integer -> Maybe [Integer] -> Maybe [Integer]
consM _ Nothing = Nothing
consM v (Just vs) = Just (v : vs)

match :: Pattern -> Integer -> Maybe [Integer]
match [] x = if (==) x 0 then Just [] else Nothing
match (Fix n v : ps) x
  = if (==) (modI x (pow2 n)) v then match ps (divI x (pow2 n)) else
      Nothing
match (Free n : ps) x
  = consM (modI x (pow2 n)) (match ps (divI x (pow2 n)))

fill :: Pattern -> [Integer] -> Integer
fill [] _ = 0
fill (Fix n v : ps) vs = (+) v ((*) (pow2 n) (fill ps vs))
fill (Free n : ps) [] = (*) (pow2 n) (fill ps [])
fill (Free n : ps) (v : vs) = (+) v ((*) (pow2 n) (fill ps vs))

maskOf :: Pattern -> Integer
maskOf [] = 0
maskOf (Fix n _ : ps)
  = (+) ((-) (pow2 n) 1) ((*) (pow2 n) (maskOf ps))
maskOf (Free n : ps) = (*) (pow2 n) (maskOf ps)

bitsOfP :: Pattern -> Integer
bitsOfP [] = 0
bitsOfP (Fix n v : ps) = (+) v ((*) (pow2 n) (bitsOfP ps))
bitsOfP (Free n : ps) = (*) (pow2 n) (bitsOfP ps)

clash :: Pattern -> Pattern -> Bool
clash p q
  = not
      ((==) ((.&.) (maskOf p) (bitsOfP q))
         ((.&.) (maskOf q) (bitsOfP p)))

data Row a = MkRow Pattern ([Integer] -> Bool) a

named ::
      ([Integer] -> Bool) -> a -> Maybe [Integer] -> Maybe (a, [Integer])
named _ _ Nothing = Nothing
named ok o (Just vs) = if ok vs then Just (o, vs) else Nothing

rowFor :: Row a -> Integer -> Maybe (a, [Integer])
rowFor (MkRow p ok o) x = named ok o (match p x)

orRow :: Maybe b -> Maybe b -> Maybe b
orRow (Just y) _ = Just y
orRow Nothing m = m

decodeBy :: [Row a] -> Integer -> Maybe (a, [Integer])
decodeBy [] _ = Nothing
decodeBy (r : rs) x = orRow (rowFor r x) (decodeBy rs x)

