-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, the theorem (plan 0.16): where slotsRewrite gives
-- blocks, a run of the input's from related states has a run of the
-- output's, the same events, ending related. The regions' facts come from
-- the check; what is left: the frame in the address space (s0 plus each
-- region's offset), the register file's facts of the regions' names, the
-- calls' (done and cut alike, as their world does), and the run's own
-- accesses (Acc, said of the run).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Sound (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; all; List; []; _∷_; iFoldableList; Integer; if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _≤_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn
open import Anamorph.Flow.Frame.Slots.Check cp dn
open import Anamorph.Flow.Frame.Slots.Run cp dn

rw-b : ∀ {A : Set} (b : Bool) {x u : A} → (if b then HM.Just x else HM.Nothing) ≡ HM.Just u → (b ≡ True) × (u ≡ x)
rw-b True refl = refl , refl

module SlotsSound (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld Wld′ : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (bs outs : List Block) (hr : slotsRewrite sc gs so bs ≡ HM.Just outs)
  -- the frame in the address space
  (s0 : ℕ) (base : Region → ℕ)
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  -- the stale addresses (its callers' rewritten frames)
  (Dd : ℕ → Bool)
  -- the register file's, of the regions' names
  (ovR      : ∀ g r → In g gs → (regName r ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName r))
  (ovV      : ∀ g n → In g gs → (n ≡ rgName g → ⊥) → n ∉N lcOverlaps cfg (rgName g))
  (fitsV    : ∀ g → In g gs → RegFile.Fits RF (rgVar g))
  (sigNV    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → ∀ g → In g gs → (regName p ≡ rgName g → ⊥))
  (sigNS    : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
  -- what the run gives of each call's result
  (AccW : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set) where

  sok : slotsOk sc gs so bs ≡ True
  sok = proj₁ (rw-b (slotsOk sc gs so bs) hr)

  us≡ : outs ≡ HP.map (slotBlock sc gs so) bs
  us≡ = proj₂ (rw-b (slotsOk sc gs so bs) hr)

  rok : regionsOk bs gs ≡ True
  rok = &&-l (regionsOk bs gs) _ sok

  apartOk : regionsApart gs ≡ True
  apartOk = &&-l (regionsApart gs) _ rok

  open RunSim cfg F RF Wld Wld′ sc gs so s0 base base-at base-lim Dd
              (λ g → nsp-of bs gs g rok) (λ g → gpos-of bs gs g rok) (uniq-of gs apartOk) (At.sep-of s0 base gs apartOk base-at)
              ovR ovV fitsV sigNV sigNS AccW AccK public

  module Fn (prems : ∀ b → In b bs → PremL (bStmts b)) where
    open Blocks bs (&&-l (all (blockOkS sc gs so) bs) _ (&&-r (regionsOk bs gs) _ sok))
                   (&&-l (all (blockLive sc gs so) bs) _ (&&-r (all (blockOkS sc gs so) bs) _ (&&-r (regionsOk bs gs) _ sok))) prems public

    -- from states where every region's variable holds its bytes (none dead)
    sound : ∀ {a σ τ e fin} → SR [] σ τ → (r : Graph.Runs cfg F RF Wld bs a σ e fin) → AccR r
          → Σ Final (λ fin′ → OG.Runs outs a τ e fin′ × FinR fin fin′)
    sound {a} {σ} {τ} {e} {fin} R r ac =
      subst (λ u → Σ Final (λ fin′ → OG.Runs u a τ e fin′ × FinR fin fin′)) (sym us≡) (sim (sr-weak R (λ n _ → refl)) r ac)
