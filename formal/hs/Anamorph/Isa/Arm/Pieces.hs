module Anamorph.Isa.Arm.Pieces where

import           Anamorph.IR.Expr (Reg, W)
import           Anamorph.IR.Stmt (Stmt, Term(TGoto, TIf, TRet))
import           Anamorph.Isa.Arm.Insn (Cond(CAl), Insn(Back, Jump))
import           Anamorph.Isa.Arm.Lift (condE, lift, writes)
import           Anamorph.Isa.Cut (Piece(MkPiece))
import           Anamorph.Isa.Writes (Write, together)
import           Anamorph.Prim.GHC (modI, pow2)
import           Numeric.Natural (Natural)

branch :: Cond -> Integer -> Integer -> Term
branch CAl t _ = TGoto t
branch c t n = TIf (condE c) t n

atEnd :: Insn -> Maybe Term
atEnd Back = Just (TRet [])
atEnd _ = Nothing

run ::
    (String -> [String]) -> (Natural -> W -> Reg) -> [Write] -> [Stmt]
run ov tmp = together ov tmp

around ::
       (String -> [String]) ->
         (Natural -> W -> Reg) ->
           Integer -> Integer -> Integer -> Cond -> Insn -> [Piece]
around _ _ a pc nx c (Jump o)
  = [MkPiece a nx []
       (Just (branch c (modI ((+) pc o) (pow2 32)) nx))]
around ov tmp a pc nx c i
  = [MkPiece a nx [] (Just (branch c ((+) a 1) nx)),
     MkPiece ((+) a 1) nx (run ov tmp (writes pc i)) (atEnd i)]

plain ::
      (String -> [String]) ->
        (Natural -> W -> Reg) ->
          Integer -> Integer -> Maybe [Write] -> [Piece] -> [Piece]
plain ov tmp a nx (Just ws) _
  = [MkPiece a nx (run ov tmp ws) Nothing]
plain _ _ _ _ Nothing ps = ps

pieces ::
       (String -> [String]) ->
         (Natural -> W -> Reg) ->
           Integer -> Integer -> Integer -> Cond -> Insn -> [Piece]
pieces ov tmp a pc nx c i
  = plain ov tmp a nx (lift pc c i) (around ov tmp a pc nx c i)

