-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.IR.Stmt, which agda2hs compiles.)
--
-- The meaning of statements: a state is the
-- registers by name and the bytes by address; a statement takes a state to
-- a state, and a call is seen (its target and the values of its
-- arguments). It is core/Disasm/IR/Eval.hs's execStmt on the typed IR, with
-- two things that file leaves out made parameters:
--
--  * The register file. Names overlap (the C28x's AL and AH are ACC): a
--    write goes through `write`, and its laws are what the passes may
--    assume of every architecture's register model: a write leaves what it
--    does not overlap, decides what it wholly covers, and changes the rest
--    of each name from that name alone; where a register is exactly its
--    parts, the parts decide it (in the states that can be, `Ok`).
--  * The world: what a call may do, a relation (`done`: the end states and
--    events a call may give; `cut`: the events it may give before a cut
--    inside it). The program's semantics (Flow.Sem.Prog) gives it by
--    running the callee or, outside the program, by the ABI; a pass's
--    theorem takes the input's and the output's worlds and what it needs
--    of them at a call, as a relation between them, which linking
--    (Flow.Sem.Link) gives. A call gives no event of its own: an internal
--    call gives its callee's, an external one the call.
--
-- A statement that has no meaning in a block (a jump, an unlifted
-- instruction) has no step: the code has no behaviour there, and a pass may
-- give it any.
module Anamorph.Flow.Sem where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_; upTo; foldr)
import Data.List.Base as DL
open import Haskell.Prim.List using (map)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_; _%_)
open import Data.Nat.Properties using (m^n≢0)
open import Data.Char.Base using (Char)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; subst; sym)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (isSlot; lcOverlaps; lcParts; lcRegAt; lcSigs; lcSplit; LiveCfg; params; partsAt; sameReg; sigLookup; Sigs)
open import Data.Empty using (⊥)
import Haskell.Prim.Maybe as HMb
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
import Haskell.Prim.Tuple as HT
open import Anamorph.Prim.Names using (NameSet)
open import Anamorph.Word using (mod2; slice)

Name : Set
Name = List Char

-- ---------------------------------------------------------------------------
-- States

record St : Set where
  constructor st
  field
    regs  : Name → ℤ
    bytes : ℕ → ℤ
open St public

-- The float operations, as Anamorph.IR.Eval's machine has them, of a
-- machine whose memory's cell has cp + 1 bits (cp: 7, but 15 on the
-- word-addressed C28x).
record Floats (cp : ℕ) : Set where
  field
    fpArith : FpOp → ℕ → ℕ → ℕ → Maybe ℕ
    fpRel   : FpRel → ℕ → ℕ → ℕ → Maybe Bool
    fpFun   : FpFun → ℕ → Maybe ℕ
    fpArith-< : ∀ {o w x y r} → fpArith o w x y ≡ just r → r < 2 ^ w
    fpFun-<   : ∀ {o x r} → fpFun o x ≡ just r → r < 2 ^ 64
open Floats public

mach : ∀ {cp} → Floats cp → St → Machine
mach {cp} F σ = record
  { reg = regs σ ; byte = bytes σ ; cellP = cp
  ; fpArith = fpArith F ; fpRel = fpRel F ; fpFun = fpFun F
  ; fpArith-< = fpArith-< F ; fpFun-< = fpFun-< F }

-- ---------------------------------------------------------------------------
-- The register file, as the liveness of a LiveCfg names it

record RegFile (cfg : LiveCfg) : Set₁ where
  field
    Ok     : (Name → ℤ) → Set
    -- a register at its name's width (every register of a function the
    -- passes run on: Model.RegFile builds the file from the function's
    -- widths, and the width check holds each register to it)
    Fits   : Reg → Set
    -- a register's part fits
    fits-part : ∀ r o p → In (+ o HT., p) (partsAt cfg r) → Fits p
    -- the machine's register of a name fits
    fits-reg  : ∀ p → lcRegAt cfg (regName p) ≡ HMb.Just p → Fits p
    -- a part of a register that fits lies within it
    part-fit  : ∀ r o p → In (+ o HT., p) (partsAt cfg r) → Fits r → o ℕ.+ bits (regW p) ≤ bits (regW r)
    -- of the name and width alone
    fits-same : ∀ r q → regName r ≡ regName q → regW r ≡ regW q → Fits q → Fits r
    write  : Reg → ℕ → (Name → ℤ) → (Name → ℤ)
    write-ok : ∀ r v ρ → Ok ρ → Ok (write r v ρ)
    -- a write leaves what it does not overlap
    frame  : ∀ r v ρ n → n ∉N lcOverlaps cfg (regName r) → write r v ρ n ≡ ρ n
    -- each name it changes, it changes from that name alone
    local  : ∀ r v ρ ρ′ n → ρ n ≡ ρ′ n → write r v ρ n ≡ write r v ρ′ n
    -- and what it wholly covers, from nothing
    covers : ∀ r v ρ ρ′ n → n ∈N lcParts cfg (regName r) → write r v ρ n ≡ write r v ρ′ n
    -- a register that is exactly its parts is what its parts are
    halves : ∀ ρ ρ′ r h hs → Ok ρ → Ok ρ′ → lcSplit cfg r ≡ h ∷ hs
           → (∀ p → p ∈N (h ∷ hs) → ρ p ≡ ρ′ p) → ρ r ≡ ρ′ r
    -- a part, at its offset in the register, reads as those bits of it
    part-read : ∀ ρ r o p → Ok ρ → In (+ o HT., p) (partsAt cfg r) → o ℕ.+ bits (regW p) ≤ bits (regW r)
              → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (bits (regW r)) (ρ (regName r)))
    -- writing the register gives a part what writing it those bits gives it
    part-write : ∀ ρ ρ′ r o p v → Ok ρ → Ok ρ′ → In (+ o HT., p) (partsAt cfg r) → v < 2 ^ bits (regW r)
               → write r v ρ (regName p) ≡ write p (slice o (bits (regW p)) v) ρ′ (regName p)
    -- a register written reads as what was written
    write-read : ∀ r v ρ → Ok ρ → Fits r → v < 2 ^ bits (regW r) → mod2 (bits (regW r)) (write r v ρ (regName r)) ≡ v
    -- and written what it reads, nothing changes
    write-self : ∀ r ρ v n → Ok ρ → Fits r → mod2 (bits (regW r)) (ρ (regName r)) ≡ v → write r v ρ n ≡ ρ n
    -- a register with room in its name (the name's width at least its own,
    -- or the name of none): written, it reads as what was written (a
    -- passed slot argument in the callee's file)
    Room   : Reg → Set
    fits-room  : ∀ r → Fits r → Room r
    write-room : ∀ r v ρ → Ok ρ → Room r → v < 2 ^ bits (regW r) → mod2 (bits (regW r)) (write r v ρ (regName r)) ≡ v
    -- a part of a register no parts exactly make up is its low bits (the
    -- C28x's ARn of XARn: the views list a register's parts from the low
    -- bits up, and one that is not a split has the one)
    low-read : ∀ ρ w p r q → Ok ρ → lcSplit cfg w ≡ [] → p ∈N lcParts cfg w → (p ≡ w → ⊥) → lcRegAt cfg w ≡ HMb.Just r
             → lcRegAt cfg p ≡ HMb.Just q → mod2 (bits (regW q)) (ρ p) ≡ mod2 (bits (regW q)) (+ mod2 (bits (regW r)) (ρ w))

-- ---------------------------------------------------------------------------
-- What is seen

data Event : Set where
  ECall : ℕ → List ℕ → Event

-- What a call gives its callee (Flow.FixCall): a target with a signature,
-- each parameter in its order,
-- the annotated argument's value where the call has one of that register,
-- else the register's at the call (what the machine passes), then the
-- stack arguments as annotated; a target without, the annotation.
valOf : Reg → List Reg → List ℕ → HMb.Maybe ℕ
valOf p (g ∷ gs) (v ∷ vs) = if sameReg g p then HMb.Just v else valOf p gs vs
valOf p (g ∷ gs) []       = HMb.Nothing
valOf p []       _        = HMb.Nothing

paramVal : (Name → ℤ) → List Reg → List ℕ → Reg → ℕ
paramVal ρ gs vs p = HMb.maybe (mod2 (bits (regW p)) (ρ (regName p))) (λ v → v) (valOf p gs vs)

slotRegs : List Reg → List ℕ → List Reg
slotRegs (g ∷ gs) (v ∷ vs) = if isSlot (regName g) then g ∷ slotRegs gs vs else slotRegs gs vs
slotRegs (g ∷ gs) []       = []
slotRegs []       _        = []

slotVals : List Reg → List ℕ → List ℕ
slotVals (g ∷ gs) (v ∷ vs) = if isSlot (regName g) then v ∷ slotVals gs vs else slotVals gs vs
slotVals (g ∷ gs) []       = []
slotVals []       _        = []

callRegs : HMb.Maybe (List Reg) → List Reg → List ℕ → List Reg
callRegs HMb.Nothing   gs vs = gs
callRegs (HMb.Just ps) gs vs = params ps ++ slotRegs gs vs

callVals : HMb.Maybe (List Reg) → (Name → ℤ) → List Reg → List ℕ → List ℕ
callVals HMb.Nothing   ρ gs vs = vs
callVals (HMb.Just ps) ρ gs vs = map (paramVal ρ gs vs) (params ps) ++ slotVals gs vs

-- the signature at a target's value
sigAt : Sigs → ℕ → HMb.Maybe (List Reg)
sigAt sigs tv = sigLookup (+ tv) sigs

-- What a call at target value tv gives, in a model: the registers and
-- their values.
callGs : LiveCfg → ℕ → List Arg → List ℕ → List Reg
callGs cfg tv args avs = callRegs (sigAt (lcSigs cfg) tv) (map argReg args) avs

callGv : LiveCfg → (Name → ℤ) → ℕ → List Arg → List ℕ → List ℕ
callGv cfg ρ tv args avs = callVals (sigAt (lcSigs cfg) tv) ρ (map argReg args) avs

sem-just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
sem-just-inj refl = refl

-- A call's target value, where the target is a constant.
TgtVal : Expr → ℕ → Set
TgtVal t tv = ∀ w k → t ≡ Const w k → tv ≡ mod2 (bits w) k

-- What calls may do: of the target, the arguments' registers (where each
-- value goes; the `@sp` one says the callee's depth) and values, the
-- convention and the state.
record World : Set₁ where
  field
    done : ℕ → List Reg → List ℕ → Conv → St → St → List Event → Set
    cut  : ℕ → List Reg → List ℕ → Conv → St → List Event → Set
open World public

-- A store of `w` bits at `a`: w/8 bytes (at least one), little-endian,
-- each at an address reduced to 64 bits (Anamorph.IR.Eval's load, the
-- other way).
-- A store of w bits at a: w/c cells of c bits (at least one), little
-- endian (cp: a cell's bits less one, Floats' cellP).
putByte : ℕ → ℕ → ℕ → ℕ → (ℕ → ℤ) → (ℕ → ℤ)
putByte cp a v i m x = if x ≡ᵇ mod2 64 (+ a ℤ.+ + i) then + ((((v / 2 ^ (suc cp ℕ.* i)) ⦃ m^n≢0 2 (suc cp ℕ.* i) ⦄) % 2 ^ suc cp) ⦃ m^n≢0 2 (suc cp) ⦄) else m x

storeAt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℤ) → (ℕ → ℤ)
storeAt cp w a v μ = foldr (putByte cp a v) μ (upTo (ℕ._⊔_ 1 (w / suc cp)))

-- A call's results (each the callee's register and the caller's variable
-- it is given to): after the callee returns, each variable is set to its
-- register's value, read at the register's width, as wide as the variable
-- (of no world: every world's runs set them alike).
module Results (cfg : LiveCfg) (RF : RegFile cfg) where
  open RegFile RF

  -- A result's value: its register's, read at its width, as wide as the
  -- variable.
  resVal : St → Res → ℕ
  resVal σc r = mod2 (bits (regW (resVar r))) (+ mod2 (bits (regW (resReg r))) (regs σc (regName (resReg r))))

  -- The results, each read from what the callee left (σc), set in turn.
  putRes : St → List Res → St → St
  putRes σc []       σ = σ
  putRes σc (r ∷ rs) σ = putRes σc rs (st (write (resVar r) (resVal σc r) (regs σ)) (bytes σ))

  -- After a call whose callee left σc.
  afterCall : List Res → St → St
  afterCall rs σc = putRes σc rs σc

  -- Memory, and that the registers can be: kept.
  put-bytes : ∀ σc rs σ → bytes (putRes σc rs σ) ≡ bytes σ
  put-bytes σc []       σ = refl
  put-bytes σc (r ∷ rs) σ = put-bytes σc rs _

  put-ok : ∀ σc rs σ → Ok (regs σ) → Ok (regs (putRes σc rs σ))
  put-ok σc []       σ o = o
  put-ok σc (r ∷ rs) σ o = put-ok σc rs _ (write-ok (resVar r) (resVal σc r) (regs σ) o)

  -- Two callees that left the results' registers alike: the results alike,
  -- and each name alike before, alike after.
  resVal-eq : ∀ σc τc r → regs σc (regName (resReg r)) ≡ regs τc (regName (resReg r)) → resVal σc r ≡ resVal τc r
  resVal-eq σc τc r h = cong (λ z → mod2 (bits (regW (resVar r))) (+ mod2 (bits (regW (resReg r))) z)) h

  put-same : ∀ (S : Name → Set) σc τc rs σ τ → (∀ r → In r rs → regs σc (regName (resReg r)) ≡ regs τc (regName (resReg r)))
           → (∀ n → S n → regs σ n ≡ regs τ n) → ∀ n → S n → regs (putRes σc rs σ) n ≡ regs (putRes τc rs τ) n
  put-same S σc τc []       σ τ hr h = h
  put-same S σc τc (r ∷ rs) σ τ hr h =
    put-same S σc τc rs _ _ (λ r′ i → hr r′ (in-there i))
      (λ n q → trans (local (resVar r) (resVal σc r) (regs σ) (regs τ) n (h n q))
                     (cong (λ v → write (resVar r) v (regs τ) n) (resVal-eq σc τc r (hr r in-here))))

  -- A name no result's variable overlaps: as it was.
  put-frame : ∀ σc rs σ n → (∀ r → In r rs → n ∉N lcOverlaps cfg (regName (resVar r))) → regs (putRes σc rs σ) n ≡ regs σ n
  put-frame σc []       σ n h = refl
  put-frame σc (r ∷ rs) σ n h =
    trans (put-frame σc rs _ n (λ r′ i → h r′ (in-there i))) (frame (resVar r) (resVal σc r) (regs σ) n (h r in-here))

module RunCore (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open RegFile RF
  open Results cfg RF public

  evalS : St → Expr → Maybe ℕ
  evalS σ e = Meaning.eval (mach F σ) e

  evalAll : St → List Expr → Maybe (List ℕ)
  evalAll σ []       = just []
  evalAll σ (e ∷ es) = evalS σ e >>= λ v → evalAll σ es >>= λ vs → just (v ∷ vs)

  -- Arguments evaluated: a value each.
  evalAll-len1 : ∀ (m : Maybe ℕ) (r : Maybe (List ℕ)) (n : ℕ) → (∀ {ws} → r ≡ just ws → DL.length ws ≡ n)
               → ∀ {vs} → (m >>= λ v → r >>= λ ws → just (v ∷ ws)) ≡ just vs → DL.length vs ≡ suc n
  evalAll-len1 (just v) (just ws) n ih refl = cong suc (ih refl)

  evalAll-len : ∀ {σ} (es : List Expr) {vs} → evalAll σ es ≡ just vs → DL.length vs ≡ DL.length es
  evalAll-len []       refl = refl
  evalAll-len {σ} (e ∷ es) h = evalAll-len1 (evalS σ e) (evalAll σ es) (DL.length es) (λ {ws} → evalAll-len es {ws}) h

  -- A target evaluated: its value, where it is a constant.
  tgt-of : ∀ {σ t tv} → evalS σ t ≡ just tv → TgtVal t tv
  tgt-of h w k refl = sem-just-inj (sym h)

  setReg : Reg → ℕ → St → St
  setReg r v σ = st (write r v (regs σ)) (bytes σ)

  data Exec1 : St → Stmt → St → List Event → Set where
    xAssign : ∀ {σ r e v} → evalS σ e ≡ just v → Fits r → Exec1 σ (Assign r e) (setReg r v σ) []
    xStore  : ∀ {σ a e x v} → evalS σ a ≡ just x → evalS σ e ≡ just v
            → Exec1 σ (Store a e) (st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))) []
    xCall   : ∀ {σ σ′ t c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
            → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σ′ ev
            → (∀ x → In x rs → Fits (resVar x)) → Exec1 σ (Call t c args rs) (afterCall rs σ′) ev
    xComment   : ∀ {σ x} → Exec1 σ (Comment x) σ []
    xIntrinsic : ∀ {σ x} → Exec1 σ (Intrinsic x) σ []

  data Exec : St → List Stmt → St → List Event → Set where
    xNil  : ∀ {σ} → Exec σ [] σ []
    xCons : ∀ {σ σ′ σ″ s ss e e′} → Exec1 σ s σ′ e → Exec σ′ ss σ″ e′ → Exec σ (s ∷ ss) σ″ (e ++ e′)

  -- A statement cut inside: a call whose callee's run is cut.
  data Cut1 : St → Stmt → List Event → Set where
    xCallCut : ∀ {σ t c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
             → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ ev
             → Cut1 σ (Call t c args rs) ev

  -- Statements run up to one that is cut.
  data ExecCut : St → List Stmt → List Event → Set where
    cHere  : ∀ {σ s ss e} → Cut1 σ s e → ExecCut σ (s ∷ ss) e
    cThere : ∀ {σ σ′ s ss e e′} → Exec1 σ s σ′ e → ExecCut σ′ ss e′ → ExecCut σ (s ∷ ss) (e ++ e′)

-- The runs in a world, their constructors those of every world (a proof
-- about two worlds, the input's and the output's, builds runs in both with
-- the same names).
module Run (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open RunCore cfg F RF Wd public hiding (xAssign; xStore; xCall; xComment; xIntrinsic; xNil; xCons; xCallCut; cHere; cThere)
  open RunCore cfg F RF public using (xAssign; xStore; xCall; xComment; xIntrinsic; xNil; xCons; xCallCut; cHere; cThere)
