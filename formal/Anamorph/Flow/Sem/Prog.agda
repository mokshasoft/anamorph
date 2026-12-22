-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a program means (plan 0.16, section 3, the whole program, item 1):
-- its functions, a call to one of them running its blocks, a call outside
-- it an event whose effect is the environment's within the ABI.
--
-- One call rule for the code before and after framePass. The callee
-- starts from the caller's state with its stack pointer the caller's less
-- what the call pushes (the return address written there, or the link
-- register set to it), and sp0 its entry stack pointer: the caller's sp0
-- plus the depth where the call says it (its `@sp` argument), else that
-- stack pointer. At the return the stack pointer is the callee's plus what
-- was pushed, and the caller's sp0 is put back.
--
-- The calls are given by the depth of their nesting: `callsAt n` runs a
-- function whose own calls are `callsAt (n - 1)`'s; a run of the program
-- is one at some depth, so what holds of every depth (by induction on it)
-- holds of the program.
--
-- The return address is the environment's (`raOf`, of the target): the
-- IR's call does not carry its own address yet (a gap of the lifting,
-- section 5, in TRUSTED.md).
module Anamorph.Flow.Sem.Prog where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; filter; map; ⊥)
open import Haskell.Prim.List using (map; filter)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_; _^_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Base as ℤ
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; RegFile; module RegFile; Event; ECall; storeAt; Name)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Flow.Sem.Calls
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Maps using (keyed)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

-- A function: its entry and its blocks.
record Func : Set where
  constructor MkFunc
  field
    fEntry  : Integer
    fBlocks : List Block
open Func public

-- How the machine calls (from its register model).
record Proto : Set where
  field
    pSp   : Reg            -- the stack pointer
    pPush : Conv → ℕ       -- the bytes a call pushes (its return address)
    pLink : HM.Maybe Reg   -- the register a call sets to its return address
    pDown : Bool           -- the stack grows down
open Proto public

-- What is outside the program: the return addresses, and what an external
-- call does, from its target, its arguments, its entry stack pointer and
-- memory: the registers it sets (those its convention clobbers are taken)
-- and memory after it.
record Env : Set where
  field
    raOf : ℕ → ℕ
    ext  : ℕ → List ℕ → ℕ → (ℕ → ℤ) → List (Reg HT.× ℕ) HT.× (ℕ → ℤ)
open Env public

sp0Name : Name
sp0Name = "sp0"

-- The `@sp` argument's value, and the arguments without it.
depthOf : List Arg → List ℕ → HM.Maybe ℕ
depthOf (a ∷ as) (v ∷ vs) = if regName (argReg a) == "@sp" then HM.Just v else depthOf as vs
depthOf (a ∷ as) []       = HM.Nothing
depthOf [] _              = HM.Nothing

realArgs : List Arg → List ℕ → List ℕ
realArgs (a ∷ as) (v ∷ vs) = if regName (argReg a) == "@sp" then realArgs as vs else v ∷ realArgs as vs
realArgs (a ∷ as) []       = []
realArgs [] _              = []

-- A 64-bit value read as signed.
s64 : ℕ → ℤ
s64 d = DB.if d <ᵇ 2 ^ 63 then + d else + d ℤ.- + (2 ^ 64)

module Prog (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (prog : List Func) where
  open RegFile RF

  byEntry : AddrMap Func
  byEntry = keyed fEntry (λ f → f) prog

  spW : ℕ
  spW = bits (regW (pSp P))

  sp0R : Reg
  sp0R = MkReg sp0Name (regW (pSp P))

  spOf : St → ℤ
  spOf σ = regs σ (regName (pSp P))

  -- the callee's entry stack pointer
  callerBase : St → List Arg → List ℕ → ℤ
  callerBase σ args avs = HM.maybe (spOf σ) (λ d → regs σ sp0Name ℤ.+ s64 d) (depthOf args avs)

  entrySp : St → List Arg → List ℕ → Conv → ℕ
  entrySp σ args avs c =
    mod2 spW (DB.if pDown P then callerBase σ args avs ℤ.- + pPush P c else callerBase σ args avs ℤ.+ + pPush P c)

  enterRegs : St → List Arg → List ℕ → Conv → Name → ℤ
  enterRegs σ args avs c = write sp0R (entrySp σ args avs c) (write (pSp P) (entrySp σ args avs c) (regs σ))

  enter : ℕ → St → List Arg → List ℕ → Conv → St
  enter tv σ args avs c =
    st (HM.maybe (enterRegs σ args avs c) (λ l → write l (raOf E tv) (enterRegs σ args avs c)) (pLink P))
       (DB.if 0 <ᵇ pPush P c then storeAt (8 ℕ.* pPush P c) (entrySp σ args avs c) (raOf E tv) (bytes σ) else bytes σ)

  leave : St → St → Conv → St
  leave σc σe c =
    st (write sp0R (mod2 spW (regs σc sp0Name))
              (write (pSp P) (mod2 spW (DB.if pDown P then spOf σe ℤ.+ + pPush P c else spOf σe ℤ.- + pPush P c)) (regs σe)))
       (bytes σe)

  -- An external call's effect, in the callee: what it sets of what its
  -- convention clobbers, and memory.
  setsTo : Conv → List (Reg HT.× ℕ) → (Name → ℤ) → (Name → ℤ)
  setsTo c []                   ρ = ρ
  setsTo c ((r HT., v) ∷ rest) ρ =
    if elem (regName r) (lcClobbers cfg c) then setsTo c rest (write r v ρ) else setsTo c rest ρ

  extAt : Conv → ℕ → List ℕ → St → St
  extAt c tv avs σ =
    st (setsTo c (HT.fst (ext E tv avs (mod2 spW (spOf σ)) (bytes σ))) (regs σ))
       (HT.snd (ext E tv avs (mod2 spW (spOf σ)) (bytes σ)))

  -- A call outside the program.
  ExtDone : ℕ → List Arg → List ℕ → Conv → St → St → List Event → Set
  ExtDone tv args avs c σ σ′ ev =
    (lookupM (+ tv) byEntry ≡ HM.Nothing)
    × (σ′ ≡ leave σ (extAt c tv (realArgs args avs) (enter tv σ args avs c)) c)
    × (ev ≡ ECall tv (realArgs args avs) ∷ [])

  -- Running a function from its entry, with calls as Cs gives them: to a
  -- return (Just its end state), or cut (Nothing). A jump out of it to
  -- another function is a tail call, to one outside the program an
  -- external call that returns where this function would have.
  module Body (Cs : Callees) where
    open RunC cfg F RF Cs

    data Body : ℕ → St → List Event → HM.Maybe St → Set where
      bRet  : ∀ {tv f σ e xs σe} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs (fBlocks f) (fEntry f) σ e (fRet xs σe) → Body tv σ e (HM.Just σe)
      bCut  : ∀ {tv f σ e} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs (fBlocks f) (fEntry f) σ e fCut → Body tv σ e HM.Nothing
      bEnd  : ∀ {tv f σ e σe} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs (fBlocks f) (fEntry f) σ e (fEnd σe) → Body tv σ e HM.Nothing
      bTail : ∀ {tv f σ e a σ1 e′ r} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1) → Body a σ1 e′ r → Body tv σ (e ++ˡ e′) r
      bExt  : ∀ {tv σ} → lookupM (+ tv) byEntry ≡ HM.Nothing
            → Body tv σ (ECall tv [] ∷ []) (HM.Just (extAt (Std []) tv [] σ))

  callsAt : ℕ → Callees
  callsAt zero = record
    { done = ExtDone
    ; cut  = λ _ _ _ _ _ _ → ⊥ }
  callsAt (suc n) = record
    { done = λ tv args avs c σ σ′ ev →
        ExtDone tv args avs c σ σ′ ev
        ⊎ Σ St (λ σe → Body.Body (callsAt n) tv (enter tv σ args avs c) ev (HM.Just σe) × (σ′ ≡ leave σ σe c))
    ; cut  = λ tv args avs c σ ev → Body.Body (callsAt n) tv (enter tv σ args avs c) ev HM.Nothing }

  -- A run of the program from a function, its calls nested at most n deep.
  RunsAt : ℕ → ℕ → St → List Event → HM.Maybe St → Set
  RunsAt n tv σ ev r = Body.Body (callsAt n) tv σ ev r
