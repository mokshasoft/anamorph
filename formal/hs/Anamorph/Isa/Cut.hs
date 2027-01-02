module Anamorph.Isa.Cut where

import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Stmt
  , Term(TEnd, TFall)
  , succsOf
  , targetsOnce
  )
import           Anamorph.Prim.Containers (AddrMap, fromListM, memberM)
import           Data.Maybe (isNothing)

data Piece = MkPiece{pcAt :: Integer, pcNext :: Integer,
                     pcStmts :: [Stmt], pcEnd :: Maybe Term}

endOr :: Integer -> Maybe Term -> Term
endOr n Nothing = TFall n
endOr _ (Just t) = t

own :: Piece -> Block
own p = MkBlock (pcAt p) (pcStmts p) (endOr (pcNext p) (pcEnd p))

follows :: Integer -> [Piece] -> Bool
follows _ [] = False
follows n (q : _) = (Prelude.==) n (pcAt q)

goesTo :: Integer -> Maybe Term -> Bool -> [Integer]
goesTo _ (Just t) _ = succsOf t
goesTo _ Nothing True = []
goesTo n Nothing False = [n]

headsOf :: [Piece] -> [Integer]
headsOf [] = []
headsOf (p : ps)
  = goesTo (pcNext p) (pcEnd p) (follows (pcNext p) ps) ++ headsOf ps

setOf :: [Integer] -> AddrMap Integer
setOf xs = fromListM (map (\ a -> (a, a)) xs)

joins :: AddrMap Integer -> Piece -> Integer -> Bool
joins m p a
  = isNothing (pcEnd p) &&
      (Prelude.==) (pcNext p) a && not (memberM a m)

glue :: AddrMap Integer -> Piece -> [Block] -> [Block]
glue _ p [] = [own p]
glue m p (b : bs)
  = if joins m p (bStart b) then
      MkBlock (pcAt p) (pcStmts p ++ bStmts b) (bTerm b) : bs else
      own p : (b : bs)

cutAt :: AddrMap Integer -> [Piece] -> [Block]
cutAt _ [] = []
cutAt m (p : ps) = glue m p (cutAt m ps)

holesAt :: (Integer -> [Stmt]) -> [Integer] -> [Block] -> [Block]
holesAt hole hs bs
  = map (\ a -> MkBlock a (hole a) TEnd)
      (targetsOnce
         (filter (\ a -> not (memberM a (setOf (map (\ r -> bStart r) bs))))
            hs))

cutBy :: (Integer -> [Stmt]) -> [Integer] -> [Block] -> [Block]
cutBy hole hs bs = bs ++ holesAt hole hs bs

cut :: (Integer -> [Stmt]) -> Integer -> [Piece] -> [Block]
cut hole entry ps
  = cutBy hole (entry : headsOf ps)
      (cutAt (setOf (entry : headsOf ps)) ps)

