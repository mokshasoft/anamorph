-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's conclusion of the passes: each run of a call of `main` in
-- the lifted program, its frames in memory, is one of the last version,
-- its sum and count in variables: the same events, the same memory after
-- and the same `r0`, the sum it returns (`last-sum`). And a run cut inside
-- the call is one of the last's. Of any argument a, from a state of bytes
-- and of registers of their widths whose stack pointer is 65536.
module Anamorph.Example.Versioned where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; last; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)
import Haskell.Prelude as HPr

open import Anamorph.Example.Last using (last-is)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid using (mid; pc)
open import Anamorph.Example.Passed using (passed)
open import Anamorph.Example.Prem3b using (module FSL)
open import Anamorph.Example.Programs using (framed; last)
open import Anamorph.Example.Prop using (nf)
open import Anamorph.Example.Ran using (file-ok; ran; σ₀)
open import Anamorph.Example.Run using (G)
open import Anamorph.Example.Step3 using (step3)
open import Anamorph.Example.Versions using (framed-is)
open import Anamorph.Flow.Pipeline.Frame using (Joins)
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid; module MidInR)
open import Anamorph.Flow.Pipeline.FrameWhole 7 True using (module FrameWhole)
open import Anamorph.Flow.Sem using (Event; RegFile; St; World; cut; done; regs)
open import Anamorph.Flow.Sem.Compose using (SameEnd; backOf)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
import Anamorph.Prim.Names.NameMaps as NM

-- The theorem's conclusion: of a program pr the passes after framePass are
-- given. (A record, so that two are compared by their programs' names: a
-- definition would unfold, and Agda run the passes to compare them.)
record Concl (Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set) (pr : List Func) : Set where
  constructor concl
  field
    joins : Joins G (backOf cfg) Q (λ n k → done (Prog.callsAt cfg F RFof Pr E prog0 n k)) (λ n k → cut (Prog.callsAt cfg F RFof Pr E prog0 n k))
                      (FrameMid.Dlast F Pr E cfg RFof FO refl refl ra selfPart mid pr) (FrameMid.Klast F Pr E cfg RFof FO refl refl ra selfPart mid pr)

At3 : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set
At3 = FrameWhole.WithOk.S3.Step3At {F} {Pr} {E} cfg RFof FO refl refl refl ra selfPart prog0 rsOf sc refl refl sigPlain offsOf refl (λ _ → cfg) (λ _ → cfg)
        frOf push names model fnCfg refl [] refl taken

output-concl : Concl At3 FSL.prog6
output-concl = concl passed

to-framed : Concl At3 FSL.prog6 → Concl At3 framed
to-framed = subst (Concl At3) framed-is

-- A run of `main` in a program, and one cut inside it (the configuration
-- and register files read out of `mid`, as the theorem has them).
Run : List Func → St → ℕ → St → ℕ → List Event → Set
Run pr σ n σ′ a e = done (Prog.callsAt (MidInR.cfgF mid) F (MidInR.RFf mid) Pr E pr (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ σ′ e

Cut : List Func → St → ℕ → ℕ → List Event → Set
Cut pr σ n a e = cut (Prog.callsAt (MidInR.cfgF mid) F (MidInR.RFf mid) Pr E pr (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ e

-- the state of a call from outside
record At (σ : St) : Set where
  field
    isBytes : Prog.HoldsBytes cfg F RFof Pr E last σ
    isRegs  : RegFile.Ok RF (regs σ)
    isSp    : regs σ "sp" ≡ + 65536

caller : ∀ {a σ} → At σ → G 0 σ (r0 ∷ []) (a ∷ [])
caller s = At.isRegs s , λ { ._ NM.in-here h → nf "r0" refl h ; _ (NM.in-there ()) _ }

-- ---------------------------------------------------------------------------
-- The conclusion

framed-run : ∀ n {a σ σ′ e} → At σ → done (Prog.callsAt cfg F RFof Pr E prog0 (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ σ′ e
           → Σ St (λ τ → Run (FrameMid.progLast F Pr E cfg RFof FO refl refl ra selfPart mid framed) σ n τ a e × SameEnd (backOf cfg) (Std []) σ′ τ)
framed-run n {a} {σ} {σ′} {e} s d =
  Joins.j-done (Concl.joins (to-framed output-concl)) (suc n) 0 {16} {r0 ∷ []} {a ∷ []} {Std []} {σ} {σ′} {e}
    (caller {a} {σ} s) (step3 n {a} {σ} (At.isBytes s) (At.isRegs s) (At.isSp s)) d

framed-cut : ∀ n {a σ e} → At σ → cut (Prog.callsAt cfg F RFof Pr E prog0 (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ e
           → Cut (FrameMid.progLast F Pr E cfg RFof FO refl refl ra selfPart mid framed) σ n a e
framed-cut n {a} {σ} {e} s x =
  Joins.j-cut (Concl.joins (to-framed output-concl)) (suc n) 0 {16} {r0 ∷ []} {a ∷ []} {Std []} {σ} {e}
    (caller {a} {σ} s) (step3 n {a} {σ} (At.isBytes s) (At.isRegs s) (At.isSp s)) x

-- a run of `main` in the lifted program is one of the last version
last-run : ∀ n {a σ σ′ e} → At σ → done (Prog.callsAt cfg F RFof Pr E prog0 (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ σ′ e
         → Σ St (λ τ → Run last σ n τ a e × SameEnd (backOf cfg) (Std []) σ′ τ)
last-run n {a} {σ} {σ′} {e} s d = subst (λ pl → Σ St (λ τ → Run pl σ n τ a e × SameEnd (backOf cfg) (Std []) σ′ τ)) last-is (framed-run n {a} {σ} {σ′} {e} s d)

-- it returns the same sum
last-sum : ∀ n {a σ σ′ e} → At σ → done (Prog.callsAt cfg F RFof Pr E prog0 (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ σ′ e
         → Σ St (λ τ → Run last σ n τ a e × (regs σ′ "r0" ≡ regs τ "r0"))
last-sum n {a} {σ} {σ′} {e} s d = let (τ , r , end) = last-run n {a} {σ} {σ′} {e} s d in τ , r , SameEnd.e-regs end "r0" refl

-- and one cut inside it, one of its
last-cut : ∀ n {a σ e} → At σ → cut (Prog.callsAt cfg F RFof Pr E prog0 (suc n) 0) 16 (r0 ∷ []) (a ∷ []) (Std []) σ e → Cut last σ n a e
last-cut n {a} {σ} {e} s x = subst (λ pl → Cut pl σ n a e) last-is (framed-cut n {a} {σ} {e} s x)

-- ---------------------------------------------------------------------------
-- So of the run of `main` with 1 (Example.Ran): the last version's returns
-- 2 as well

at₀ : At σ₀
at₀ = record { isBytes = λ _ → refl ; isRegs = file-ok 1 0 65536 0 refl refl refl refl ; isSp = refl }

last-two : ∀ n → Σ St (λ τ → Run last σ₀ (suc n) τ 1 [] × (regs τ "r0" ≡ + 2))
last-two n = let (σ′ , d , two) = ran n
                 (τ , r , same) = last-sum (suc n) {1} {σ₀} {σ′} {[]} at₀ d
             in τ , r , trans (sym same) two
