module Anamorph.Fuel where

data Fuel = Done
          | More Fuel

dbl :: Fuel -> Fuel
dbl Done = Done
dbl (More f) = More (More (dbl f))

