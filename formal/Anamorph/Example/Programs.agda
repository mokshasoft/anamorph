-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What the passes make of Anamorph.Example.Lifted's program, written out:
-- framePass's output (`framed`: the slots are the variables s, i and a),
-- and the last version (`last`: the loop's sum and count in s and i, no
-- copy left, `inc` one expression). That these are what the passes give
-- is Example.Versions's `framed-is` and Example.Last's `last-is`.
module Anamorph.Example.Programs where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; last; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)

open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

vs vi va : Reg
vs = r32 "s"
vi = r32 "i"
va = r32 "a"

-- the call of inc, at main's depth
callInc : Reg → Stmt
callInc x = Call (k 256) (Std []) (MkArg r0 (v x) ∷ MkArg (MkReg "@sp" W64) (Const W64 18446744073709551608) ∷ []) (MkRes r0 r0 ∷ [])

mainF incF mainL incL : Func
mainF = MkFunc 16
  ( MkBlock 16 (Assign r1 (k 0) ∷ Assign vs (v r1) ∷ Assign vi (v r0) ∷ []) (TFall 32)
  ∷ MkBlock 32 (Assign r1 (v vi) ∷ []) (TIf (Rel Ne (v r1) (k 0)) 48 64)
  ∷ MkBlock 48 ( Assign r0 (v vi) ∷ callInc r0 ∷ Assign r1 (v vs) ∷ Assign r1 (Bin Add (v r1) (v r0)) ∷ Assign vs (v r1)
               ∷ Assign r0 (v vi) ∷ Assign r0 (Bin Sub (v r0) (k 1)) ∷ Assign vi (v r0) ∷ []) (TGoto 32)
  ∷ MkBlock 64 (Assign r0 (v vs) ∷ []) (TRet (MkArg r0 (v r0) ∷ []))
  ∷ []) ("r0" ∷ [])
incF = MkFunc 256
  (MkBlock 256 (Assign va (v r0) ∷ Assign r1 (v va) ∷ Assign r0 (Bin Add (v r1) (k 1)) ∷ []) (TRet (MkArg r0 (v r0) ∷ [])) ∷ []) ("r0" ∷ [])
mainL = MkFunc 16
  ( MkBlock 16 (Assign vs (k 0) ∷ Assign vi (v r0) ∷ []) (TFall 32)
  ∷ MkBlock 32 [] (TIf (Rel Eq (v vi) (k 0)) 64 48)
  ∷ MkBlock 48 (callInc vi ∷ Assign vs (Bin Add (v vs) (v r0)) ∷ Assign vi (Bin Sub (v vi) (k 1)) ∷ []) (TGoto 32)
  ∷ MkBlock 64 (Assign r0 (v vs) ∷ []) (TRet (MkArg r0 (v vs) ∷ []))
  ∷ []) ("r0" ∷ [])
incL = MkFunc 256
  (MkBlock 256 (Assign r0 (Bin Add (v r0) (k 1)) ∷ []) (TRet (MkArg r0 (v r0) ∷ [])) ∷ []) ("r0" ∷ [])

framed last : List Func
framed = mainF ∷ incF ∷ []
last   = mainL ∷ incL ∷ []
