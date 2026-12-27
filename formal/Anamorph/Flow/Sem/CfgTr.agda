-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A pass whose analysis has a configuration of its own (framePass's
-- second step: dse with only frame addresses to drop, and its own reads at
-- a return): the runs are the program's (plan 0.16, section 3, the whole
-- program). Where the analysis's configuration names the registers as the
-- program's does (the same overlaps, parts, splits and registers, and the
-- simplifier's machine), the program's register file is one of it too
-- (`rfA`, the same writes), and a function's runs in one are its runs in
-- the other, in any world (`T.runs`, both ways).
module Anamorph.Flow.Sem.CfgTr where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _+_)
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (Maybe; just; _>>=_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
open import Haskell.Data.Maybe using (mapMaybe)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.Prim using (addI)
open import Anamorph.IR.EvalI.Closed using (FloatsAgree)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcParts; lcSplit; lcRegAt; lcMachine; lcClobbers; lcAll; partRegs; partsAt; lcSigs)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; fa)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fRet; fEnd; fOut; fCut)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_)
open import Anamorph.Prim.Names.Maps using (In)

-- A function's runs over one register file are its runs over another,
-- where the two write alike and a call's results are set alike.
module Dir (cfg₁ cfg₂ : LiveCfg) {cp : ℕ} (F : Floats cp) (RF₁ : RegFile cfg₁) (RF₂ : RegFile cfg₂) (Wd : World)
           (set-eq : ∀ r v σ → Run.setReg cfg₂ F RF₂ Wd r v σ ≡ Run.setReg cfg₁ F RF₁ Wd r v σ)
           (put-eq : ∀ σc rs σ → Results.putRes cfg₂ RF₂ σc rs σ ≡ Results.putRes cfg₁ RF₁ σc rs σ)
           (fit-eq : ∀ r → RegFile.Fits RF₁ r → RegFile.Fits RF₂ r)
           -- the same signatures (what a call gives its callee)
           (sig-eq : lcSigs cfg₁ ≡ lcSigs cfg₂) where
  module R₁ = Run cfg₁ F RF₁ Wd
  module R₂ = Run cfg₂ F RF₂ Wd
  module G₁ = Graph cfg₁ F RF₁ Wd
  module G₂ = Graph cfg₂ F RF₂ Wd

  evs : ∀ σ es → R₁.evalAll σ es ≡ R₂.evalAll σ es
  evs σ []       = refl
  evs σ (e ∷ es) = cong (λ r → R₁.evalS σ e >>= λ v → r >>= λ vs → just (v ∷ vs)) (evs σ es)

  x1 : ∀ {σ s σ′ e} → R₁.Exec1 σ s σ′ e → R₂.Exec1 σ s σ′ e
  x1 {σ} (R₁.xAssign {r = r} {v = v} ev f) = subst (λ z → R₂.Exec1 σ (Assign r _) z []) (set-eq r v σ) (R₂.xAssign ev (fit-eq r f))
  x1 (R₁.xStore a b) = R₂.xStore a b
  x1 {σ} (R₁.xCall {σ′ = σ′} {t} {c} {args} {rs} {ev = ev} et ea d fr) =
    subst (λ z → R₂.Exec1 σ (Call t c args rs) z ev) (put-eq σ′ rs σ′) (R₂.xCall et (trans (sym (evs σ (map argVal args))) ea)
      (subst (λ sg → done Wd _ (callRegs (sigAt sg _) (map argReg args) _) (callVals (sigAt sg _) (regs σ) (map argReg args) _) c σ σ′ ev) sig-eq d)
      (λ x i → fit-eq (resVar x) (fr x i)))
  x1 R₁.xComment   = R₂.xComment
  x1 R₁.xIntrinsic = R₂.xIntrinsic

  xs : ∀ {σ ss σ′ e} → R₁.Exec σ ss σ′ e → R₂.Exec σ ss σ′ e
  xs R₁.xNil         = R₂.xNil
  xs (R₁.xCons x r)  = R₂.xCons (x1 x) (xs r)

  c1 : ∀ {σ s e} → R₁.Cut1 σ s e → R₂.Cut1 σ s e
  c1 {σ} (R₁.xCallCut {c = c} {args = args} {ev = ev} et ea k) =
    R₂.xCallCut et (trans (sym (evs σ (map argVal args))) ea)
      (subst (λ sg → cut Wd _ (callRegs (sigAt sg _) (map argReg args) _) (callVals (sigAt sg _) (regs σ) (map argReg args) _) c σ ev) sig-eq k)

  xc : ∀ {σ ss e} → R₁.ExecCut σ ss e → R₂.ExecCut σ ss e
  xc (R₁.cHere k)    = R₂.cHere (c1 k)
  xc (R₁.cThere x r) = R₂.cThere (x1 x) (xc r)

  go : ∀ {σ t nx} → G₁.Go σ t nx → G₂.Go σ t nx
  go G₁.gRet       = G₂.gRet
  go G₁.gEnd       = G₂.gEnd
  go G₁.gFall      = G₂.gFall
  go G₁.gGoto      = G₂.gGoto
  go (G₁.gIfT h)   = G₂.gIfT h
  go (G₁.gIfF h)   = G₂.gIfF h
  go (G₁.gSw h k)  = G₂.gSw h k

  mutual
    runs : ∀ {bs a σ e fin} → G₁.Runs bs a σ e fin → G₂.Runs bs a σ e fin
    runs G₁.rCut             = G₂.rCut
    runs (G₁.rStop l x)      = G₂.rStop l (xs x)
    runs (G₁.rStopIn l x)    = G₂.rStopIn l (xc x)
    runs (G₁.rOut l)         = G₂.rOut l
    runs (G₁.rBlock l x g t) = G₂.rBlock l (xs x) (go g) (thn t)

    thn : ∀ {bs nx σ e fin} → G₁.Then bs nx σ e fin → G₂.Then bs nx σ e fin
    thn (G₁.tTo r) = G₂.tTo (runs r)
    thn G₁.tRet    = G₂.tRet
    thn G₁.tEnd    = G₂.tEnd

-- An analysis's configuration naming the registers as the program's: the
-- same overlaps, parts, splits, registers, simplifier's machine and call
-- clobbers, and at least the program's machine registers where unknown
-- code reads (`Frame.hs` and `Decompile.hs` build both from the register
-- model).
record Names (cfg cfgA : LiveCfg) : Set where
  field
    ovA    : ∀ x → lcOverlaps cfgA x ≡ lcOverlaps cfg x
    partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x
    splitA : ∀ x → lcSplit cfgA x ≡ lcSplit cfg x
    regAtA : ∀ x → lcRegAt cfgA x ≡ lcRegAt cfg x
    miA    : lcMachine cfgA ≡ lcMachine cfg
    clobA  : ∀ c → lcClobbers cfgA c ≡ lcClobbers cfg c
    allA   : ∀ m → m ∈N lcAll cfg → m ∈N lcAll cfgA
    sigsA  : lcSigs cfgA ≡ lcSigs cfg

names-refl : ∀ cfg → Names cfg cfg
names-refl cfg = record { ovA = λ _ → refl ; partsA = λ _ → refl ; splitA = λ _ → refl ; regAtA = λ _ → refl
                        ; miA = refl ; clobA = λ _ → refl ; allA = λ _ h → h ; sigsA = refl }

-- The analysis's configuration, naming the registers as the program's.
module CfgTr (cfg cfgA : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg)
             (ovA : ∀ x → lcOverlaps cfgA x ≡ lcOverlaps cfg x) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x)
             (splitA : ∀ x → lcSplit cfgA x ≡ lcSplit cfg x) (regAtA : ∀ x → lcRegAt cfgA x ≡ lcRegAt cfg x)
             (miA : lcMachine cfgA ≡ lcMachine cfg) where
  open RegFile RF

  mm-cong : ∀ {A B : Set} (f g : A → HM.Maybe B) → (∀ x → f x ≡ g x) → ∀ xs → mapMaybe f xs ≡ mapMaybe g xs
  mm-cong f g h []       = refl
  mm-cong f g h (x ∷ xs) = cong₂ (λ m r → HM.maybe id _∷_ m r) (h x) (mm-cong f g h xs)

  partRegsA : ∀ r → partRegs cfgA r ≡ partRegs cfg r
  partRegsA r = trans (cong (mapMaybe (lcRegAt cfgA)) (splitA (regName r))) (mm-cong (lcRegAt cfgA) (lcRegAt cfg) regAtA (lcSplit cfg (regName r)))

  partsAtA : ∀ r → partsAt cfgA r ≡ partsAt cfg r
  partsAtA r = cong (λ ps → zip (scanl addI 0 (map (λ p → bitsI (regW p)) ps)) ps) (partRegsA r)

  -- the program's register file, of the analysis's configuration: the same writes
  rfA : RegFile cfgA
  rfA = record
    { Ok         = Ok
    ; Fits       = Fits
    ; fits-part  = λ r o p i → fits-part r o p (subst (λ l → In (+ o HT., p) l) (partsAtA r) i)
    ; fits-reg   = λ p e → fits-reg p (trans (sym (regAtA (regName p))) e)
    ; fits-same  = fits-same
    ; part-fit   = λ r o p i f → part-fit r o p (subst (λ l → In (+ o HT., p) l) (partsAtA r) i) f
    ; write      = write
    ; write-ok   = write-ok
    ; frame      = λ r v ρ n h → frame r v ρ n (subst (λ l → n ∉N l) (ovA (regName r)) h)
    ; local      = local
    ; covers     = λ r v ρ ρ′ n h → covers r v ρ ρ′ n (subst (λ l → n ∈N l) (partsA (regName r)) h)
    ; halves     = λ ρ ρ′ r h hs o o′ e → halves ρ ρ′ r h hs o o′ (trans (sym (splitA r)) e)
    ; part-read  = λ ρ r o p ok i le → part-read ρ r o p ok (subst (λ l → In (+ o HT., p) l) (partsAtA r) i) le
    ; part-write = λ ρ ρ′ r o p v ok ok′ i lt → part-write ρ ρ′ r o p v ok ok′ (subst (λ l → In (+ o HT., p) l) (partsAtA r) i) lt
    ; write-read = write-read
    ; write-self = write-self
    ; Room       = Room
    ; fits-room  = fits-room
    ; write-room = write-room
    ; low-read   = λ ρ w p r q ok e pin ne ra qa →
        low-read ρ w p r q ok (trans (sym (splitA w)) e) (subst (λ l → p ∈N l) (partsA w) pin) ne (trans (sym (regAtA w)) ra) (trans (sym (regAtA p)) qa)
    }

  foA : FloatsOK cfg F → FloatsOK cfgA F
  foA FO = record { fl = fl FO ; fa = λ σ → subst (FloatsAgree (mach F σ)) (sym miA) (fa FO σ) }

  -- a call's results, set alike
  put-A : ∀ σc rs σ → Results.putRes cfgA rfA σc rs σ ≡ Results.putRes cfg RF σc rs σ
  put-A σc []       σ = refl
  put-A σc (r ∷ rs) σ = put-A σc rs _

  -- runs, both ways
  module T (Wd : World) (sigsA : lcSigs cfgA ≡ lcSigs cfg) where
    module To   = Dir cfg cfgA F RF rfA Wd (λ r v σ → refl) put-A (λ r f → f) (sym sigsA)
    module From = Dir cfgA cfg F rfA RF Wd (λ r v σ → refl) (λ σc rs σ → sym (put-A σc rs σ)) (λ r f → f) sigsA

-- The same, of a Names.
module CfgN (cfg cfgA : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (N : Names cfg cfgA) where
  open Names N public
  open CfgTr cfg cfgA F RF ovA partsA splitA regAtA miA public
