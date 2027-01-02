-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Anamorph.Example's program as it is lifted: `main` keeps its sum and its
-- count in its frame, as a call changes both registers, and `inc` its
-- argument in its own. And what framePass is told of it: the stack
-- pointer's offset at each block, each function's results, and the slots
-- that become variables. Step 3's check takes the program (`taken`).
module Anamorph.Example.Lifted where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Machine
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Frame.Slots.Types
open import Anamorph.Flow.Frame.Sp using (SpCfg; MkSpCfg; SpAt; scOver)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Model.Cfg using (modelNames)
open import Anamorph.Flow.Pipeline.FrameWhole 7 True using (module FrameWhole)
open import Anamorph.Flow.Live using (lcSigs)
open import Anamorph.Flow.Sem using (sigAt)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Laws using (∈-here)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

k : Integer → Expr
k = Const W32

v : Reg → Expr
v = RegE

r1 : Reg
r1 = r32 "r1"

-- the word at the stack pointer and i above it
at : Integer → Expr
at i = MemE W32 (Bin Add (v sp) (k i))

put : Integer → Reg → Stmt
put i r = Store (Bin Add (v sp) (k i)) (v r)

down up : Stmt
down = Assign sp (Bin Sub (v sp) (k 8))
up   = Assign sp (Bin Add (v sp) (k 8))

main inc : Func
main = MkFunc 16
  ( MkBlock 16 (down ∷ Assign r1 (k 0) ∷ put 0 r1 ∷ put 4 r0 ∷ []) (TFall 32)
  ∷ MkBlock 32 (Assign r1 (at 4) ∷ []) (TIf (Rel Ne (v r1) (k 0)) 48 64)
  ∷ MkBlock 48 ( Assign r0 (at 4) ∷ Call (k 256) (Std []) (MkArg r0 (v r0) ∷ []) (MkRes r0 r0 ∷ [])
               ∷ Assign r1 (at 0) ∷ Assign r1 (Bin Add (v r1) (v r0)) ∷ put 0 r1
               ∷ Assign r0 (at 4) ∷ Assign r0 (Bin Sub (v r0) (k 1)) ∷ put 4 r0 ∷ []) (TGoto 32)
  ∷ MkBlock 64 (Assign r0 (at 0) ∷ up ∷ []) (TRet (MkArg r0 (v r0) ∷ []))
  ∷ []) ("r0" ∷ [])
inc = MkFunc 256
  (MkBlock 256 (down ∷ put 4 r0 ∷ Assign r1 (at 4) ∷ Assign r0 (Bin Add (v r1) (k 1)) ∷ up ∷ []) (TRet (MkArg r0 (v r0) ∷ []))
  ∷ []) ("r0" ∷ [])

prog0 : List Func
prog0 = main ∷ inc ∷ []

rsOf : Func → List Reg
rsOf _ = r0 ∷ []

sc : SpCfg
sc = MkSpCfg mi sp ("sp" ∷ []) False

offsOf : Func → AddrMap SpAt
offsOf f = if fEntry f == 16
  then (16 HT., (0 HT., [])) ∷ (32 HT., (-8 HT., [])) ∷ (48 HT., (-8 HT., [])) ∷ (64 HT., (-8 HT., [])) ∷ []
  else (256 HT., (0 HT., [])) ∷ []

-- no stack arguments, no results there
io : FrameIO
io = MkFrameIO (λ _ _ _ → []) (λ _ _ _ → []) [] [] []

frOf : Func → HM.Maybe (List Region HT.× FrameIO)
frOf f = if fEntry f == 16
  then HM.Just ((MkRegion -8 W32 "s" ∷ MkRegion -4 W32 "i" ∷ []) HT., io)
  else HM.Just ((MkRegion -4 W32 "a" ∷ []) HT., io)

push : Conv → Integer
push _ = 0

names : List String
names = modelNames model

-- ---------------------------------------------------------------------------
-- What every theorem asks of the machine

FO : FloatsOK cfg F
FO = record
  { fl = λ _ → record { nan-F = λ _ _ _ _ _ → refl , refl ; nan-T = λ _ _ _ _ () ; rel-32 = λ _ _ _ → _ , refl ; rel-64 = λ _ _ _ → _ , refl }
  ; fa = λ _ → record { fpArith-ok = λ _ _ _ _ → refl ; fpRel-ok = λ _ _ _ _ → refl ; fpFun-ok = λ _ _ → refl } }

ra : ResRegsOf cfg
ra t L r in-here = refl
ra t L r (in-there ())

selfPart : SelfPart cfg
selfPart n = ∈-here n []

-- ---------------------------------------------------------------------------
-- framePass's steps 1 and 2 of it, and step 3's check

-- (named once: two such lambdas are two functions, and types over them
-- differ)
sigPlain : ∀ (tv : ℕ) ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps)
         → not (elem (regName p) (scOver sc) || regName p == sp0Name) ≡ True
sigPlain _ _ _ ()

-- (the theorem's own modules, FrameWhole's, not others of the same
-- arguments: types over those differ in name, and Agda then compares
-- their programs by running the passes)
module FS = FrameWhole.FS {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
  frOf push names model fnCfg refl [] refl
  using (prog3; okOf; dseF)

-- step 1 takes both functions
known : map FS.okOf prog0 ≡ True ∷ True ∷ []
known = refl

module SC = FrameWhole.SC {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
  frOf push names model fnCfg refl [] refl
  using (okP; frC; pointedC; ownC; isC2C; module Ok)

-- and step 3 the program
taken : SC.okP ≡ True
taken = refl
