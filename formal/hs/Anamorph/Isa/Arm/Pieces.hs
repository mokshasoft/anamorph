module Anamorph.Isa.Arm.Pieces where

import           Anamorph.IR.Expr (Expr(Const), Reg, W(W32))
import           Anamorph.IR.Stmt (Conv, Stmt(Call), Term(TGoto, TIf, TRet))
import           Anamorph.Isa.Arm.Insn (Cond(CAl), Insn(Back, Jump, Leave, Link))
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
atEnd (Leave _ _ _ _) = Just (TRet [])
atEnd _ = Nothing

run ::
    (String -> [String]) -> (Natural -> W -> Reg) -> [Write] -> [Stmt]
run ov tmp = together ov tmp

stmtsOf ::
        (Integer -> Conv) ->
          (String -> [String]) ->
            (Natural -> W -> Reg) -> Integer -> Insn -> [Stmt]
stmtsOf cv ov tmp pc (Link o)
  = run ov tmp (writes pc (Link o)) ++
      [Call (Const W32 ((+) pc o)) (cv (modI ((+) pc o) (pow2 32))) []
         []]
stmtsOf _ ov tmp pc i = run ov tmp (writes pc i)

around ::
       (Integer -> Conv) ->
         (String -> [String]) ->
           (Natural -> W -> Reg) ->
             Integer -> Integer -> Integer -> Cond -> Insn -> [Piece]
around _ _ _ a pc nx c (Jump o)
  = [MkPiece a nx []
       (Just (branch c (modI ((+) pc o) (pow2 32)) nx))]
around cv ov tmp a pc nx c i
  = [MkPiece a nx [] (Just (branch c ((+) a 1) nx)),
     MkPiece ((+) a 1) nx (stmtsOf cv ov tmp pc i) (atEnd i)]

plain ::
      (String -> [String]) ->
        (Natural -> W -> Reg) ->
          Integer -> Integer -> Maybe [Write] -> [Piece] -> [Piece]
plain ov tmp a nx (Just ws) _
  = [MkPiece a nx (run ov tmp ws) Nothing]
plain _ _ _ _ Nothing ps = ps

pieces ::
       (Integer -> Conv) ->
         (String -> [String]) ->
           (Natural -> W -> Reg) ->
             Integer -> Integer -> Integer -> Cond -> Insn -> [Piece]
pieces cv ov tmp a pc nx c i
  = plain ov tmp a nx (lift pc c i) (around cv ov tmp a pc nx c i)

