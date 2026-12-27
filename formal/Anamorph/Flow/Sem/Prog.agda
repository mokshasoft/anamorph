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
-- stack pointer.
--
-- The return is a relation, the convention's (`Leave`): the caller's
-- registers with each register the convention clobbers written, any value,
-- by the register file's own write (so a whole whose part is clobbered has
-- that part's bits changed, its other bits the caller's: Hexagon's
-- `r29:28`, of `r28` clobbered and the stack pointer kept); the registers
-- the callee returns (its signature's, `fRets`; for a call outside the
-- program those the environment sets) read as the callee's; every register
-- a write does not reach, the stack pointer and sp0 among them, is the
-- caller's (a checked convention keeps them); memory is the callee's.
--
-- The calls are given by the depth of their nesting: `callsAt n` runs a
-- function whose own calls are `callsAt (n - 1)`'s; a run of the program
-- is one at some depth, so what holds of every depth (by induction on it)
-- holds of the program.
--
-- Each function has its own register file (`RFof`, by entry: its names'
-- widths are its own, as C's locals' types are). It runs over it; the
-- callee starts in a state its file can be in, and the caller resumes in
-- one its own can be in (`callsAt n k`: the calls of the function at k).
--
-- The return address is the environment's (`raOf`, of the target): the
-- IR's call does not carry its own address yet (a gap of the lifting,
-- section 5, in TRUSTED.md).
module Anamorph.Flow.Sem.Prog where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; filter; map; ⊥)
open import Haskell.Prim.List using (map; filter)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Anamorph.IR.Eval using (module Meaning)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (trans; subst; sym; cong; refl)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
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
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
open import Anamorph.Flow.FixCall using (isSlot; nameOff)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers; lcParts; lcAll; lcOverlaps; lcRegAt)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; eqS)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Flow.Sem using (World; done; cut; St; st; regs; bytes; Floats; RegFile; module RegFile; Event; ECall; storeAt; storeAt-same; Name; module RunCore; mach)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Maps using (keyed; In; in-here; in-there)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

-- A function: its entry and its blocks.
record Func : Set where
  constructor MkFunc
  field
    fEntry  : Integer
    fBlocks : List Block
    fRets   : List Name    -- the registers its return gives its caller
open Func public

-- How the machine calls (from its register model).
record Proto : Set where
  field
    pSp   : Reg            -- the stack pointer
    pPush : Conv → ℕ       -- the cells a call pushes (its return address)
    pLink : HM.Maybe Reg   -- the register a call sets to its return address
    pDown : Bool           -- the stack grows down
    -- the mode registers the convention fixes, and their values: on entry
    -- to a function and after a call (the C28x's pm and ovm)
    pModes : List (Reg HT.× ℕ)
    -- registers no function's interface has (flags, addressing plumbing:
    -- the model's rmVirtual), which a jump does not give its target
    pVirtual : Name → Bool
    -- the stack: the stack pointers a function may be entered with (the
    -- world's, unknown, as the target's memory is). A run that would
    -- enter one elsewhere (the stack overflowed) is no run, as a C
    -- program that exhausts its stack has no defined behaviour.
    pStack : ℕ → Bool
open Proto public

-- What is outside the program: the return addresses, and what an external
-- call does, from its target, its arguments, its entry stack pointer and
-- memory: the registers it sets (those its convention clobbers are taken)
-- and memory after it.
-- (cp: the memory's cell, its bits less one: Floats' cellP)
record Env (cp : ℕ) : Set where
  field
    raOf : ℕ → ℕ
    ext  : ℕ → List ℕ → ℕ → (ℕ → ℤ) → List (Reg HT.× ℕ) HT.× (ℕ → ℤ)
    -- of memory's contents
    ext-cong : ∀ tv avs s μ μ′ → (∀ a → μ a ≡ μ′ a)
             → (HT.fst (ext tv avs s μ) ≡ HT.fst (ext tv avs s μ′)) × (∀ a → HT.snd (ext tv avs s μ) a ≡ HT.snd (ext tv avs s μ′) a)
    -- memory of cells it leaves of cells (the machine's memory holds
    -- cells: plan 0.16, framePass step 3's link, an external call)
    ext-bytes : ∀ tv avs s μ → (∀ a → μ a ≡ + mod2 (suc cp) (μ a)) → ∀ a → HT.snd (ext tv avs s μ) a ≡ + mod2 (suc cp) (HT.snd (ext tv avs s μ) a)
open Env public

sp0Name : Name
sp0Name = "sp0"

-- A slot argument's offset from the callee's entry stack pointer: its name
-- says it (`stk.<hex>`, `stk.m<hex>` below it: Frame.hs's `stackArg` of
-- `slotName`, the convention's naming; FixCall's nameOff, compiled: the
-- check of the program reads it alike).
slotOffOf : Name → Maybe ℤ
slotOffOf n = HM.maybe nothing just (nameOff n)

-- A call's slot arguments, each in its slot from the callee's entry stack
-- pointer (of w bits), as the machine's caller leaves them (plan 0.16, step
-- 3's link, 2).
putSlotsW : ℕ → ℕ → ℕ → List Reg → List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
putSlotsW cp w s (g ∷ gs) (v ∷ vs) μ = maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v (putSlotsW cp w s gs vs μ)) (putSlotsW cp w s gs vs μ) (slotOffOf (regName g))
putSlotsW cp w s (g ∷ gs) []       μ = μ
putSlotsW cp w s []       _        μ = μ

ps-m : ∀ cp w s (g : Reg) v (m : Maybe ℤ) {ν ν′ : ℕ → ℤ} → (∀ a → ν a ≡ ν′ a)
     → ∀ a → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
           ≡ maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν′) ν′ m a
ps-m cp w s g v nothing  h a = h a
ps-m cp w s g v (just o) h a = storeAt-same cp _ _ h (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v a

-- of memory's contents
putSlots-cong : ∀ cp w {s s′} (gs : List Reg) (vs : List ℕ) {μ μ′ : ℕ → ℤ} → s ≡ s′ → (∀ a → μ a ≡ μ′ a)
              → ∀ a → putSlotsW cp w s gs vs μ a ≡ putSlotsW cp w s′ gs vs μ′ a
putSlots-cong cp w {s} (g ∷ gs) (v ∷ vs) refl h a = ps-m cp w s g v (slotOffOf (regName g)) (putSlots-cong cp w gs vs refl h) a
putSlots-cong cp w (g ∷ gs) []       refl h a = h a
putSlots-cong cp w []       _        refl h a = h a


-- The `@sp` argument's value, and the arguments without it.
depthOf : List Reg → List ℕ → HM.Maybe ℕ
depthOf (a ∷ as) (v ∷ vs) = if regName a == "@sp" then HM.Just v else depthOf as vs
depthOf (a ∷ as) []       = HM.Nothing
depthOf [] _              = HM.Nothing

-- (a call's slot arguments are in memory at the callee's entry, not
-- among the values an external call is given: `putSlots`)
realArgs : List Reg → List ℕ → List ℕ
realArgs (a ∷ as) (v ∷ vs) = if isSlot (regName a) then realArgs as vs else v ∷ realArgs as vs
realArgs (a ∷ as) []       = []
realArgs [] _              = []

-- A 64-bit value read as signed.
s64 : ℕ → ℤ
s64 d = DB.if d <ᵇ 2 ^ 63 then + d else + d ℤ.- + (2 ^ 64)

-- Each name among its own parts (a law of the configuration: the model's
-- parts list the name first).
SelfPart : LiveCfg → Set
SelfPart cfg = ∀ n → n ∈N lcParts cfg n

-- What a return reads, of no register file.
module ProgEval (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) where
  -- The values of a list of expressions (as every world's evalAll).
  evalR : St → List Expr → Maybe (List ℕ)
  evalR σ []       = just []
  evalR σ (e ∷ es) = Meaning.eval (mach F σ) e >>= λ v → evalR σ es >>= λ vs → just (v ∷ vs)

  -- A name some register of a return wholly covers (a register is among
  -- its parts).
  coveredB : List Reg → Name → Bool
  coveredB []       n = False
  coveredB (r ∷ rs) n = elem n (lcParts cfg (regName r)) || coveredB rs n

-- What a return gives, of no program in particular.
module ProgRet (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) where
  open RegFile RF
  open ProgEval cfg F public

  -- What a return gives: each value written to its register (the
  -- register file's write, as the machine does), the rest as the function
  -- left it.
  retWrites : List Reg → List ℕ → (Name → ℤ) → (Name → ℤ)
  retWrites []       _        ρ = ρ
  retWrites (r ∷ rs) []       ρ = ρ
  retWrites (r ∷ rs) (v ∷ vs) ρ = write r v (retWrites rs vs ρ)

  retSt : List Reg → List ℕ → St → St
  retSt gs vs σ = st (retWrites gs vs (regs σ)) (bytes σ)


-- What a call clobbers, of no program: what its convention lists and
-- their parts (what writing them wholly overwrites, `clobB`), and what a
-- write of them may reach (`touchB`).
module Clob (cfg : LiveCfg) where
  partOfAny : Name → List Name → Bool
  partOfAny n []       = False
  partOfAny n (r ∷ rs) = elem n (lcParts cfg r) || partOfAny n rs

  clobB : Conv → Name → Bool
  clobB c n = elem n (lcClobbers cfg c) || partOfAny n (lcClobbers cfg c)

  -- A clobbered register, at the machine's width of its name.
  clobReg : Name → Reg
  clobReg n = MkReg n (HM.maybe W64 regW (lcRegAt cfg n))

  -- A name some register among ms overlaps (one a write of them may reach).
  anyOv : Name → List Name → Bool
  anyOv n []       = False
  anyOv n (m ∷ ms) = memberN n (lcOverlaps cfg m) || anyOv n ms

  touchB : Conv → Name → Bool
  touchB c n = anyOv n (lcClobbers cfg c)

-- The clobbered registers written, in the file of k.
module ClobWrites (cfg : LiveCfg) (RFof : ℕ → RegFile cfg) where
  open Clob cfg

  -- Each of the names written, with f's value.
  writesBy : ℕ → (Name → ℕ) → List Name → (Name → ℤ) → (Name → ℤ)
  writesBy k f []       ρ = ρ
  writesBy k f (m ∷ ms) ρ = RegFile.write (RFof k) (clobReg m) (f m) (writesBy k f ms ρ)

  -- What a call may change: each register its convention clobbers written.
  clobWrites : ℕ → Conv → (Name → ℕ) → (Name → ℤ) → (Name → ℤ)
  clobWrites k c f ρ = writesBy k f (lcClobbers cfg c) ρ

module Prog (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Clob cfg public
  open ClobWrites cfg RFof public

  -- a state the file of the function at k can be in
  OkAt : ℕ → (Name → ℤ) → Set
  OkAt k ρ = RegFile.Ok (RFof k) ρ

  -- (the values of a return's expressions: of no file)
  open ProgEval cfg F public

  -- what the return of the function at k gives
  retSt : ℕ → List Reg → List ℕ → St → St
  retSt k = ProgRet.retSt cfg F (RFof k)

  byEntry : AddrMap Func
  byEntry = keyed fEntry (λ f → f) prog

  spW : ℕ
  spW = bits (regW (pSp P))

  sp0R : Reg
  sp0R = MkReg sp0Name (regW (pSp P))

  spOf : St → ℤ
  spOf σ = regs σ (regName (pSp P))

  -- the callee's entry stack pointer
  callerBase : St → List Reg → List ℕ → ℤ
  callerBase σ args avs = HM.maybe (spOf σ) (λ d → regs σ sp0Name ℤ.+ s64 d) (depthOf args avs)

  entrySp : St → List Reg → List ℕ → Conv → ℕ
  entrySp σ args avs c =
    mod2 spW (DB.if pDown P then callerBase σ args avs ℤ.- + pPush P c else callerBase σ args avs ℤ.+ + pPush P c)

  -- A register reads as a value.
  ReadsAs : Reg → ℕ → St → Set
  ReadsAs r v σ = mod2 (bits (regW r)) (regs σ (regName r)) ≡ v

  -- each argument's register reads as its value (`@sp`'s is sp0's)
  ArgsIn : List Reg → List ℕ → St → Set
  ArgsIn (g ∷ gs) (v ∷ vs) σ = (DB.if regName g == "@sp" then ⊤ else ReadsAs g v σ) × ArgsIn gs vs σ
  ArgsIn (g ∷ gs) []       σ = ⊤
  ArgsIn []       _        σ = ⊤

  -- The mode registers read as the convention fixes them.
  ModesIn : St → Set
  ModesIn σ = ∀ r v → In (r HT., v) (pModes P) → ReadsAs r v σ

  -- After a call: those it clobbers (one it keeps, a handler returns with
  -- the caller's: as the caller left it).
  ModesAfter : Conv → St → Set
  ModesAfter c σ = ∀ r v → In (r HT., v) (pModes P) → clobB c (regName r) ≡ True → ReadsAs r v σ

  LinkIn : ℕ → St → Set
  LinkIn tv σ = HM.maybe ⊤ (λ l → ReadsAs l (raOf E tv) σ) (pLink P)

  putSlots : ℕ → List Reg → List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  putSlots = putSlotsW cp spW

  -- memory at the callee's entry: the return address pushed, the slot
  -- arguments in their slots
  -- Where the call's push puts the return address, from the callee's entry
  -- stack pointer s: the push's cells, between the caller's base and s (at
  -- s on a stack growing down, below it else: the C28x's LCR writes RPC at
  -- SP, then adds 2).
  raAt : Conv → ℕ → ℕ
  raAt c s = DB.if pDown P then s else mod2 spW (+ s ℤ.- + pPush P c)

  enterMem : ℕ → St → List Reg → List ℕ → Conv → ℕ → ℤ
  enterMem tv σ args avs c = putSlots (entrySp σ args avs c) args avs
    (DB.if 0 <ᵇ pPush P c then storeAt cp (suc cp ℕ.* pPush P c) (raAt c (entrySp σ args avs c)) (raOf E tv) (bytes σ) else bytes σ)

  -- What a callee starts from: its arguments, the stack pointer and sp0 at
  -- its entry stack pointer, the link register at the return address;
  -- every other register any value; memory with the return address pushed;
  -- the entry stack pointer in the stack.
  Enter : ℕ → St → List Reg → List ℕ → Conv → St → Set
  Enter tv σ args avs c σ′ =
    (∀ a → bytes σ′ a ≡ enterMem tv σ args avs c a) × (OkAt tv (regs σ′) × (ArgsIn args avs σ′
    × (ReadsAs (pSp P) (entrySp σ args avs c) σ′ × (ReadsAs sp0R (entrySp σ args avs c) σ′ × (LinkIn tv σ′ × (ModesIn σ′ × (pStack P (entrySp σ args avs c) ≡ True)))))))

  -- The caller's live stack: at and above its stack pointer at the call
  -- (below, where the stack grows up), the base it gives the callee
  -- (`callerBase`: after framePass the stack pointer register is no longer
  -- kept, and the call says its depth).
  Above : ℤ → ℕ → Set
  Above b a = DB.if pDown P then mod2 spW b ℕ.≤ a else a ℕ.< mod2 spW b


  -- The registers after a call: the caller's, the clobbered ones written.
  CallRegs : ℕ → Conv → St → St → Set
  CallRegs k c σc σ′ = Σ (Name → ℕ) (λ f → ∀ n → regs σ′ n ≡ clobWrites k c f (regs σc) n)

  -- Memory holds bytes (a cell, a byte: what a callee leaves below the
  -- caller's stack, any bytes).
  HoldsBytes : St → Set
  HoldsBytes σ = ∀ a → bytes σ a ≡ + mod2 (suc cp) (bytes σ a)

  Leave : ℕ → Conv → List Name → ℤ → St → St → St → Set
  Leave k c rs b σc σe σ′ =
    (∀ a → Above b a → bytes σ′ a ≡ bytes σe a)
    × (OkAt k (regs σ′) × ((CallRegs k c σc σ′ × (∀ n → elem n rs ≡ True → clobB c n ≡ True → regs σ′ n ≡ regs σe n)) × (ModesAfter c σ′ × HoldsBytes σ′)))

  -- The registers a body from tv returns: its function's, or, run out of
  -- the program (a tail call outside it), all those an external call sets.
  bodyRets : ℕ → List Name
  bodyRets tv = HM.maybe (lcClobbers cfg (Std [])) fRets (lookupM (+ tv) byEntry)

  -- An external call's effect, as the caller sees it: the caller's
  -- registers with the clobbered ones written, each it sets (and clobbers)
  -- reading as what it sets; memory at and above the caller's stack
  -- pointer its.
  SetsIn : Conv → List (Reg HT.× ℕ) → St → Set
  SetsIn c []                  σ = ⊤
  SetsIn c ((r HT., v) ∷ rest) σ = (DB.if clobB c (regName r) then ReadsAs r v σ else ⊤) × SetsIn c rest σ

  ExtLeave : ℕ → Conv → List (Reg HT.× ℕ) HT.× (ℕ → ℤ) → ℤ → St → St → Set
  ExtLeave k c r b σc σ′ =
    (∀ a → Above b a → bytes σ′ a ≡ HT.snd r a) × (OkAt k (regs σ′) × (SetsIn c (HT.fst r) σ′
    × (CallRegs k c σc σ′ × (ModesAfter c σ′ × HoldsBytes σ′))))

  -- A call outside the program: it is given its arguments' values, its
  -- entry stack pointer and memory.
  ExtDone : ℕ → ℕ → List Reg → List ℕ → Conv → St → St → List Event → Set
  ExtDone k tv args avs c σ σ′ ev =
    (lookupM (+ tv) byEntry ≡ HM.Nothing)
    × ExtLeave k c (ext E tv (realArgs args avs) (entrySp σ args avs c) (enterMem tv σ args avs c)) (callerBase σ args avs) σ σ′
    × (ev ≡ ECall tv (realArgs args avs) ∷ [])

  -- What a function jumped to starts from (a tail call): the machine's
  -- registers (lcAll) and memory as they are, sp0 at the stack pointer,
  -- the modes as the convention fixes them; every other name (the code's
  -- own variables, and the registers no interface has: flags) any value.
  TailEnter : ℕ → St → St → Set
  TailEnter a0 σ σ′ =
    (∀ a → bytes σ′ a ≡ bytes σ a) × (OkAt a0 (regs σ′)
    × ((∀ n → n ∈N lcAll cfg → pVirtual P n ≡ False → regs σ′ n ≡ regs σ n) × (ReadsAs sp0R (mod2 spW (spOf σ)) σ′ × (ModesIn σ′ × (pStack P (mod2 spW (spOf σ)) ≡ True)))))

  -- Running a function from its entry, with calls as Cs gives them: to a
  -- return (Just its end state), or cut (Nothing). A jump out of it to
  -- another function is a tail call, to one outside the program an
  -- external call that returns where this function would have.
  -- (each function over its own file, its calls Cs at its entry: the
  -- calls of the function at k)
  module Body (Cs : ℕ → World) where
    Runs : ℕ → List Block → Integer → St → List Event → Final → Set
    Runs tv = Graph.Runs cfg F (RFof tv) (Cs tv)

    data Body : ℕ → St → List Event → HM.Maybe St → Set where
      bRet  : ∀ {tv f σ e xs σe vs} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs tv (fBlocks f) (fEntry f) σ e (fRet xs σe) → evalR σe (map argVal xs) ≡ just vs
            → Body tv σ e (HM.Just (retSt tv (map argReg xs) vs σe))
      bCut  : ∀ {tv f σ e} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs tv (fBlocks f) (fEntry f) σ e fCut → Body tv σ e HM.Nothing
      bEnd  : ∀ {tv f σ e σe} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs tv (fBlocks f) (fEntry f) σ e (fEnd σe) → Body tv σ e HM.Nothing
      bTail : ∀ {tv f σ e a σ1 σ1′ e′ r} → lookupM (+ tv) byEntry ≡ HM.Just f
            → Runs tv (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1) → TailEnter a σ1 σ1′ → Body a σ1′ e′ r → Body tv σ (e ++ˡ e′) r
      bExt  : ∀ {tv σ σe} → lookupM (+ tv) byEntry ≡ HM.Nothing
            → ExtLeave tv (Std []) (ext E tv [] (mod2 spW (spOf σ)) (bytes σ)) (spOf σ) σ σe
            → Body tv σ (ECall tv [] ∷ []) (HM.Just σe)

  -- The calls of the function at k, nested at most n deep.
  callsAt : ℕ → ℕ → World
  callsAt zero k = record
    { done = ExtDone k
    ; cut  = λ _ _ _ _ _ _ → ⊥ }
  callsAt (suc n) k = record
    { done = λ tv args avs c σ σ′ ev →
        ExtDone k tv args avs c σ σ′ ev
        ⊎ Σ Func (λ f → (lookupM (+ tv) byEntry ≡ HM.Just f)
            × Σ St (λ σi → Enter tv σ args avs c σi × Σ St (λ σe → Body.Body (callsAt n) tv σi ev (HM.Just σe) × Leave k c (fRets f) (callerBase σ args avs) σ σe σ′)))
    ; cut  = λ tv args avs c σ ev → Σ St (λ σi → Enter tv σ args avs c σi × Body.Body (callsAt n) tv σi ev HM.Nothing) }

  -- A run of the program from a function, its calls nested at most n deep.
  RunsAt : ℕ → ℕ → St → List Event → HM.Maybe St → Set
  RunsAt n tv σ ev r = Body.Body (callsAt n) tv σ ev r

-- What the clobbered registers' writes give, of every file's laws: a name
-- no write reaches is as it was, each name from that name alone, and a
-- name a clobbered register wholly covers from nothing. So from a
-- caller's state after a call, another caller's is the same writes from
-- its own (`after`): alike where the call clobbers a name wholly or the
-- callers were alike, its own where no write reaches.
module ProgWrites (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog

  wb-local : ∀ k f ms ρ ρ′ n → ρ n ≡ ρ′ n → writesBy k f ms ρ n ≡ writesBy k f ms ρ′ n
  wb-local k f []       ρ ρ′ n h = h
  wb-local k f (m ∷ ms) ρ ρ′ n h =
    RegFile.local (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n (wb-local k f ms ρ ρ′ n h)

  wb-ok : ∀ k f ms ρ → OkAt k ρ → OkAt k (writesBy k f ms ρ)
  wb-ok k f []       ρ ok = ok
  wb-ok k f (m ∷ ms) ρ ok = RegFile.write-ok (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (wb-ok k f ms ρ ok)

  mutual
    wb-frame : ∀ k f ms ρ n → anyOv n ms ≡ False → writesBy k f ms ρ n ≡ ρ n
    wb-frame k f []       ρ n h = refl
    wb-frame k f (m ∷ ms) ρ n h = wbf k f m ms ρ n (memberN n (lcOverlaps cfg m)) refl h

    wbf : ∀ k f m ms ρ n (b : Bool) → memberN n (lcOverlaps cfg m) ≡ b → (b || anyOv n ms) ≡ False
        → writesBy k f (m ∷ ms) ρ n ≡ ρ n
    wbf k f m ms ρ n False e h = trans (RegFile.frame (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) n e) (wb-frame k f ms ρ n h)
    wbf k f m ms ρ n True  e ()

  mutual
    wb-covers : ∀ k f ms ρ ρ′ n → partOfAny n ms ≡ True → writesBy k f ms ρ n ≡ writesBy k f ms ρ′ n
    wb-covers k f []       ρ ρ′ n ()
    wb-covers k f (m ∷ ms) ρ ρ′ n h = wbc k f m ms ρ ρ′ n (elem n (lcParts cfg m)) refl h

    wbc : ∀ k f m ms ρ ρ′ n (b : Bool) → elem n (lcParts cfg m) ≡ b → (b || partOfAny n ms) ≡ True
        → writesBy k f (m ∷ ms) ρ n ≡ writesBy k f (m ∷ ms) ρ′ n
    wbc k f m ms ρ ρ′ n True  e h = RegFile.covers (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n e
    wbc k f m ms ρ ρ′ n False e h =
      RegFile.local (RFof k) (clobReg m) (f m) (writesBy k f ms ρ) (writesBy k f ms ρ′) n (wb-covers k f ms ρ ρ′ n h)

  -- Written what they read, the registers change nothing.
  wb-self : ∀ k f ms ρ → OkAt k ρ
          → (∀ m → In m ms → RegFile.Fits (RFof k) (clobReg m) × (mod2 (bits (regW (clobReg m))) (ρ m) ≡ f m))
          → ∀ n → writesBy k f ms ρ n ≡ ρ n
  wb-self k f []       ρ ok h n = refl
  wb-self k f (m ∷ ms) ρ ok h n =
    trans (RegFile.write-self (RFof k) (clobReg m) (writesBy k f ms ρ) (f m) n (wb-ok k f ms ρ ok) (proj₁ (h m in-here))
             (trans (cong (mod2 (bits (regW (clobReg m)))) (wb-self k f ms ρ ok (λ x i → h x (in-there i)) m)) (proj₂ (h m in-here))))
          (wb-self k f ms ρ ok (λ x i → h x (in-there i)) n)

  -- A register listed is among its own parts (the configuration's: each
  -- name's parts list it first), so what is listed is covered.
  mutual
    listed-part : (∀ n → n ∈N lcParts cfg n) → ∀ n ms → elem n ms ≡ True → partOfAny n ms ≡ True
    listed-part sp n []       ()
    listed-part sp n (m ∷ ms) h = lp2 sp n m ms (n == m) refl h

    lp2 : (∀ n → n ∈N lcParts cfg n) → ∀ n m ms (b : Bool) → (n == m) ≡ b → (b || elem n ms) ≡ True → partOfAny n (m ∷ ms) ≡ True
    lp2 sp n m ms True  e h = subst (λ x → (x || partOfAny n ms) ≡ True) (sym (subst (λ z → elem n (lcParts cfg z) ≡ True) (eqS n m e) (sp n))) refl
    lp2 sp n m ms False e h = pa-r (elem n (lcParts cfg m)) (listed-part sp n ms h)

    pa-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
    pa-r True  h = refl
    pa-r False h = h

  clob-b : (∀ n → n ∈N lcParts cfg n) → ∀ n ms (b : Bool) → elem n ms ≡ b → (b || partOfAny n ms) ≡ True → partOfAny n ms ≡ True
  clob-b sp n ms True  e h = listed-part sp n ms e
  clob-b sp n ms False e h = h

  clob-covers : (∀ n → n ∈N lcParts cfg n) → ∀ c n → clobB c n ≡ True → partOfAny n (lcClobbers cfg c) ≡ True
  clob-covers sp c n h = clob-b sp n (lcClobbers cfg c) (elem n (lcClobbers cfg c)) refl h

  -- Another caller's state after the call: the same writes from its own.
  after : ℕ → Conv → (Name → ℕ) → St → St → St
  after k c f τc σ′ = st (clobWrites k c f (regs τc)) (bytes σ′)

  after-regs : ∀ k c f τc σ′ → CallRegs k c τc (after k c f τc σ′)
  after-regs k c f τc σ′ = f , λ n → refl

  after-ok : ∀ k c f τc σ′ → OkAt k (regs τc) → OkAt k (regs (after k c f τc σ′))
  after-ok k c f τc σ′ ok = wb-ok k f (lcClobbers cfg c) (regs τc) ok

  after-keep : ∀ k c f τc σ′ n → touchB c n ≡ False → regs (after k c f τc σ′) n ≡ regs τc n
  after-keep k c f τc σ′ n h = wb-frame k f (lcClobbers cfg c) (regs τc) n h

  -- what no write reaches, a call leaves
  regs-keep : ∀ {k c σc σ′} → CallRegs k c σc σ′ → ∀ n → touchB c n ≡ False → regs σ′ n ≡ regs σc n
  regs-keep {k} {c} {σc} (f , eq) n h = trans (eq n) (wb-frame k f (lcClobbers cfg c) (regs σc) n h)

  module Same (sp : ∀ n → n ∈N lcParts cfg n) {k c σc σ′} (R : CallRegs k c σc σ′) (τc : St) where
    τ′ : St
    τ′ = after k c (proj₁ R) τc σ′

    -- a name the call wholly clobbers, alike
    same-clob : ∀ n → clobB c n ≡ True → regs σ′ n ≡ regs τ′ n
    same-clob n h = trans (proj₂ R n) (wb-covers k (proj₁ R) (lcClobbers cfg c) (regs σc) (regs τc) n (clob-covers sp c n h))

    -- a name the callers had alike, alike
    same-agree : ∀ n → regs σc n ≡ regs τc n → regs σ′ n ≡ regs τ′ n
    same-agree n h = trans (proj₂ R n) (wb-local k (proj₁ R) (lcClobbers cfg c) (regs σc) (regs τc) n h)

    same-or : ∀ n → clobB c n ≡ True ⊎ regs σc n ≡ regs τc n → regs σ′ n ≡ regs τ′ n
    same-or n (inj₁ h) = same-clob n h
    same-or n (inj₂ h) = same-agree n h

    -- the modes it clobbers, as they were set
    same-modes : ModesAfter c σ′ → ModesAfter c τ′
    same-modes mi r v i cl = trans (cong (mod2 (bits (regW r))) (sym (same-clob (regName r) cl))) (mi r v i cl)

    -- what an external call sets, read alike
    ss-b : ∀ r v (b : Bool) → clobB c (regName r) ≡ b → (DB.if b then ReadsAs r v σ′ else ⊤) → (DB.if b then ReadsAs r v τ′ else ⊤)
    ss-b r v True  e q = trans (cong (mod2 (bits (regW r))) (sym (same-clob (regName r) e))) q
    ss-b r v False e q = tt

    same-sets : ∀ xs → SetsIn c xs σ′ → SetsIn c xs τ′
    same-sets []                  h       = tt
    same-sets ((r HT., v) ∷ rest) (h , t) = ss-b r v (clobB c (regName r)) refl h , same-sets rest t

-- From callers the same and callees that agree on what they return, and
-- memory: what one return gives, the other can give, the same.
module LeaveSame (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog using (Leave; Above; spW; clobB; CallRegs; clobWrites)
  open ProgWrites cfg F RFof P E prog using (wb-local)

  above-same : ∀ {b b′} a → mod2 spW b ≡ mod2 spW b′ → Above b′ a → Above b a
  above-same {b} {b′} a hb h =
    subst (λ x → DB.if pDown P then x ℕ.≤ a else a ℕ.< x) (sym hb) h

  leave-same : ∀ {k c rs b b′ σ τ σe τe σ′} → mod2 spW b ≡ mod2 spW b′ → (∀ n → regs σ n ≡ regs τ n) → (∀ n → elem n rs ≡ True → regs σe n ≡ regs τe n)
             → (∀ a → bytes σe a ≡ bytes τe a) → Leave k c rs b σ σe σ′ → Leave k c rs b′ τ τe σ′
  leave-same {k} {c} {rs} {b} {b′} {σ} {τ} hb hc hr hm (m , ok , at , mi) =
    (λ a h → trans (m a (above-same {b} {b′} a hb h)) (hm a)) , ok ,
    ((proj₁ (proj₁ at) , λ n → trans (proj₂ (proj₁ at) n) (wb-local k (proj₁ (proj₁ at)) (lcClobbers cfg c) (regs σ) (regs τ) n (hc n))) ,
     (λ n e cl → trans (proj₂ at n e cl) (hr n e))) , mi

-- A call of the program leaves a state that can be.
module ProgOk (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func) where
  open Prog cfg F RFof P E prog

  done-ok : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → OkAt k (regs σ′)
  done-ok zero    (_ , (_ , ok , _) , _)             = ok
  done-ok (suc n) (inj₁ (_ , (_ , ok , _) , _))      = ok
  done-ok (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , ok , _))) = ok

  -- After a call the convention's mode registers it clobbers hold its modes.
  done-modes : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → ModesAfter c σ′
  done-modes zero    (_ , (_ , _ , _ , _ , mi , _) , _)        = mi
  done-modes (suc n) (inj₁ (_ , (_ , _ , _ , _ , mi , _) , _)) = mi
  done-modes (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , _ , _ , mi , _))) = mi

  -- After a call memory holds bytes.
  done-bytes : ∀ n {k tv gs avs c σ σ′ ev} → done (callsAt n k) tv gs avs c σ σ′ ev → HoldsBytes σ′
  done-bytes zero    (_ , (_ , _ , _ , _ , _ , hb) , _)        = hb
  done-bytes (suc n) (inj₁ (_ , (_ , _ , _ , _ , _ , hb) , _)) = hb
  done-bytes (suc n) (inj₂ (_ , _ , _ , _ , _ , _ , (_ , _ , _ , _ , hb))) = hb
