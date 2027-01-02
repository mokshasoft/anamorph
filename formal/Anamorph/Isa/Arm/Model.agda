-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- What Anamorph.Isa.Arm.Sound assumes of a configuration, a register file
-- and the temporaries, proved of ARM's: the register model with the table's
-- registers and flags and no views, as the passes' configurations are made
-- (Anamorph.Flow.Model.Cfg), its register file, and temporaries with names
-- of their own. So `arm-ok` assumes nothing of them: whatever the calls do,
-- the floats are, and the function is.
open import Anamorph.Flow.Model using (Rows)
open import Anamorph.Flow.Model.Cfg using (FnCfg)
open import Anamorph.Flow.Sem hiding (cut)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Expr
open import Data.List.Base using (List)
open import Haskell.Prelude using (String; Bool)

module Anamorph.Isa.Arm.Model (mach : Rows) (io : String → Bool) (ioRead : Expr → Bool) (kept save regs : List String)
  (mi : MachineI) (fn : FnCfg) (F : Floats 7) (Wd : World) where

open import Data.Empty using (⊥; ⊥-elim)
import Data.Maybe.Base as M
open import Data.List.Base using ([]; _∷_; map; _++_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prelude using (True; False; Maybe; Just; Nothing; if_then_else_; _==_; Char)
import Data.Nat.Properties as NP
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcRegAt; lcSplit; lcParts)
open import Anamorph.Flow.Model using (overlapsOf; partsOf; splitOf; rowsOk)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; MkModelCfg; liveCfgOf)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Arm.A32 using (decode)
open import Anamorph.Isa.Arm.A32.Sound using (decode-good)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Arm.Spec hiding (kept; Apart; back)
open import Anamorph.Isa.Cut using (cut)
open import Anamorph.Isa.Part using (PartWrite; part-write-whole)
open import Anamorph.Isa.Writes using (together)
open import Anamorph.Isa.Writes.Sound using (Temps)
import Anamorph.Prim.Names.Maps as Ix
open import Anamorph.Prim.Names.Laws using (_∉N_; _∈N_; ∈-∷; ¬∈→∉)

-- ---------------------------------------------------------------------------
-- The registers, and the temporaries

armRegs : List Reg
armRegs = map core (R0 ∷ R1 ∷ R2 ∷ R3 ∷ R4 ∷ R5 ∷ R6 ∷ R7 ∷ R8 ∷ R9 ∷ R10 ∷ R11 ∷ R12 ∷ SP ∷ LR ∷ [])
  ++ (ccEQ ∷ ccCS ∷ ccMI ∷ ccVS ∷ ccHI ∷ ccLT ∷ ccLE ∷ [])

regIn : List Reg → String → Maybe Reg
regIn []       n = Nothing
regIn (r ∷ rs) n = if n == regName r then Just r else regIn rs n

letter : W → Char
letter W1  = 'b'
letter W8  = 'c'
letter W16 = 'h'
letter W32 = 'w'
letter W64 = 'd'

marks : ℕ → String
marks zero    = []
marks (suc k) = '\'' ∷ marks k

-- | tmpw, tmpw', tmpw'', ...
tmp : ℕ → W → Reg
tmp k w = MkReg ('t' ∷ 'm' ∷ 'p' ∷ letter w ∷ marks k) w

-- | A name's width, for those that are no machine registers.
widths : String → M.Maybe ℕ
widths ('t' ∷ 'm' ∷ 'p' ∷ 'b' ∷ _) = M.just 1
widths ('t' ∷ 'm' ∷ 'p' ∷ 'c' ∷ _) = M.just 8
widths ('t' ∷ 'm' ∷ 'p' ∷ 'h' ∷ _) = M.just 16
widths ('t' ∷ 'm' ∷ 'p' ∷ 'w' ∷ _) = M.just 32
widths ('t' ∷ 'm' ∷ 'p' ∷ 'd' ∷ _) = M.just 64
widths _                           = M.nothing

model : ModelCfg
model = MkModelCfg [] mach (regIn armRegs) io ioRead kept save regs mi

cfg : LiveCfg
cfg = liveCfgOf model fn

RF : RegFile cfg
RF = ModelRF.Proved.regFile cfg [] widths refl (λ n → refl) (λ n → refl) (λ n → refl)

PW : PartWrite cfg RF
PW = part-write-whole cfg [] widths refl (λ n → refl) (λ n → refl) (λ n → refl)

private
  marks-inj : ∀ j k → marks j ≡ marks k → j ≡ k
  marks-inj zero    zero    e = refl
  marks-inj (suc j) (suc k) e = cong suc (marks-inj j k (cong tail e))
    where tail : String → String
          tail []       = []
          tail (_ ∷ cs) = cs

  after4 : String → String
  after4 (_ ∷ _ ∷ _ ∷ _ ∷ cs) = cs
  after4 cs                   = cs

  apart : ∀ j u k w → (j ≡ k → ⊥) → regName (tmp j u) ∉N (regName (tmp k w) ∷ [])
  apart j u k w ne = ¬∈→∉ (regName (tmp j u)) (regName (tmp k w) ∷ []) (λ i → by (∈-∷ (regName (tmp j u)) (regName (tmp k w)) [] i))
    where by : regName (tmp j u) ≡ regName (tmp k w) ⊎ regName (tmp j u) ∈N [] → HP.⊥
          by (inj₁ e) = ⊥-elim (ne (marks-inj j k (cong after4 e)))
          by (inj₂ ())

  fits : ∀ k w → RegFile.Fits RF (tmp k w)
  fits k W1  = refl
  fits k W8  = refl
  fits k W16 = refl
  fits k W32 = refl
  fits k W64 = refl

T : Temps cfg F RF Wd tmp
T = record { wide = λ k w → refl ; fit = fits ; alone = apart }

open import Anamorph.Isa.State cfg F RF Wd PW using (Place; place; In; here; there)
open import Anamorph.Isa.Arm.Sound cfg F RF Wd PW tmp T
open import Anamorph.Isa.Flat cfg F RF Wd PW tmp T rows mem using (Flat; nameP)
open import Anamorph.Isa.Writes.Sound cfg F RF Wd using (old)

private
  Each : (Place State → Set) → List (Place State) → Set
  Each P []       = ⊤
  Each P (p ∷ ps) = P p × Each P ps

  each : ∀ {P} ps → Each P ps → ∀ p → In p ps → P p
  each (p ∷ ps) (x , xs) .p here      = x
  each (p ∷ ps) (x , xs) q  (there i) = each ps xs q i

  fit-rows : Each (λ p → RegFile.Fits RF (place p)) rows
  fit-rows = refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl
    , refl , refl , refl , refl , refl , refl , refl , tt

  -- no name of the table begins as the temporaries' do
  Apart : Place State → Set
  Apart p = ∀ j w → (regName (tmp j w) ∉N (nameP p ∷ [])) × (nameP p ∉N (regName (tmp j w) ∷ []))

  apart-rows : Each Apart rows
  apart-rows = (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl)
    , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl)
    , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl)
    , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl) , (λ j w → refl , refl)
    , (λ j w → refl , refl) , (λ j w → refl , refl) , tt

flat : Flat
flat = record
  { differ = all-differ
  ; own    = λ p i → refl
  ; fit    = each {λ p → RegFile.Fits RF (place p)} rows fit-rows
  ; clear  = λ p i j w → proj₁ (each {Apart} rows apart-rows p i j w)
  ; named  = λ p i → old (λ j w _ → proj₂ (each {Apart} rows apart-rows p i j w)) }

open Run cfg F RF Wd

-- | Anamorph.Isa.Arm.Sound's theorem, of ARM's registers.
arm-ok : ∀ {σ s} → σ ≈ s → ∀ {pc} → pc < 2 ^ 32 → ∀ c i {ws} → Good i → lift (+ pc) c i ≡ Just ws
       → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × τ ≈ step pc c i s
arm-ok ag pc< = lift-ok flat ag pc<

-- | From the word: what A32's decoder gives and the lifter makes of it does
-- what the manual says of it, the pc read as the address and 8.
a32-ok : ∀ {σ s} → σ ≈ s → ∀ a → a ℕ.+ 8 < 2 ^ 32 → ∀ x {c i ws} → decode (+ x) ≡ Just (c HT., i) → lift (+ (a ℕ.+ 8)) c i ≡ Just ws
       → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × τ ≈ step (a ℕ.+ 8) c i s
a32-ok ag a le x {c} {i} e l = arm-ok ag le c i (decode-good x e) l

-- ---------------------------------------------------------------------------
-- A function, from its words

open import Anamorph.Flow.Sem.Graph
open Graph cfg F RF Wd using (Runs)
open import Anamorph.Isa.Block cfg F RF Wd using (back)
open import Anamorph.Isa.Arm.Run cfg F RF Wd PW tmp T public
  using (Word; word; num; cond; insn; adr; pcOf; StepA; Walk; Heads; Listed; piecesAll; arm-returns; Callees; Agreed)

-- | Its words decoded, each with its number (a fourth of its address);
-- nothing if one is no instruction of those decoded.
decoded : List (ℕ × ℕ) → Maybe (List Word)
decoded []             = Just []
decoded ((n , x) ∷ xs) = one (decode (+ x)) (decoded xs)
  module Decoded where
  one : Maybe (Cond HT.× Insn) → Maybe (List Word) → Maybe (List Word)
  one (Just (c HT., i)) (Just ws) = Just (word n c i ∷ ws)
  one _                 _         = Nothing

-- | In the order of their addresses, from lo up and in the lower 2^32.
Rising : ℕ → List (ℕ × ℕ) → Set
Rising lo []             = ⊤
Rising lo ((n , _) ∷ xs) = lo ℕ.≤ n × n ℕ.* 4 ℕ.+ 8 < 2 ^ 32 × Rising (suc n) xs

private
  record From (lo : ℕ) (ws : List Word) : Set where
    field
      above : ∀ {w} → Ix.In w ws → lo ℕ.≤ num w
      list  : Listed ws
  open From

  from : ∀ {lo} xs {ws} → Rising lo xs → decoded xs ≡ Just ws → From lo ws
  from []             r                refl = record { above = λ () ; list = record { once = λ () ; low = λ () ; good = λ () } }
  from {lo} ((n , x) ∷ xs) (l , h , r) e = by (decode (+ x)) (decoded xs) refl refl e
    where
    by : ∀ d ds {ws} → decode (+ x) ≡ d → decoded xs ≡ ds → Decoded.one n x xs d ds ≡ Just ws → From lo ws
    by Nothing           _         _ _  ()
    by (Just _)          Nothing   _ _  ()
    by (Just (c HT., i)) (Just ws) d ds refl = record
      { above = λ { Ix.in-here → l ; (Ix.in-there j) → NP.≤-trans l (NP.≤-trans (NP.n≤1+n n) (above rest j)) }
      ; list  = record
        { once = once′
        ; low  = λ { Ix.in-here → h ; (Ix.in-there j) → Listed.low (list rest) j }
        ; good = λ { Ix.in-here → decode-good x d ; (Ix.in-there j) → Listed.good (list rest) j } } }
      where
      rest = from xs r ds
      once′ : ∀ {v w} → Ix.In v (word n c i ∷ ws) → Ix.In w (word n c i ∷ ws) → num v ≡ num w → v ≡ w
      once′ Ix.in-here      Ix.in-here      q = refl
      once′ Ix.in-here      (Ix.in-there k) q = ⊥-elim (NP.<-irrefl q (above rest k))
      once′ (Ix.in-there j) Ix.in-here      q = ⊥-elim (NP.<-irrefl (sym q) (above rest j))
      once′ (Ix.in-there j) (Ix.in-there k) q = Listed.once (list rest) j k q

-- | From the words of a function to its blocks: what ARM does with them
-- from the entry until it returns, the blocks do that are cut from what the
-- decoder and the lifter make of them, and return in the same state; if the
-- world has the calls do (cv: each target's convention) what the callees do.
a32-returns : ∀ {cv C} → Agreed cv C → ∀ {lo} xs {ws} → Rising lo xs → decoded xs ≡ Just ws → ∀ hole entry {home σ s e s′} → σ ≈ s
            → Walk cv C ws home (Heads cv C ws entry) entry s e (back s′)
            → ∃ λ rs → ∃ λ τ → Runs (cut hole entry (piecesAll cv ws)) entry σ e (fRet rs τ) × τ ≈ s′
a32-returns {cv} {C} W xs {ws} r d = arm-returns cv C ws W (list (from xs r d)) flat

private
  -- there are such runs: cmp r0, #0; bxeq lr; mov r0, #1; b to the
  -- bxeq; with r0 zero it returns at once
  small : List (ℕ × ℕ)
  small = (4 , 0xE3500000) ∷ (5 , 0x012FFF1E) ∷ (6 , 0xE3A00001) ∷ (7 , 0xEAFFFFFC) ∷ []

  small-is : ∃ λ i → ∃ λ j → decoded small ≡ Just (word 4 CAl i ∷ word 5 CEq Back ∷ word 6 CAl j ∷ word 7 CAl (Jump (HP.negate (+ 16))) ∷ [])
  small-is = _ , _ , refl

  small-runs : ∀ cv C {ws} → decoded small ≡ Just ws → ∀ s → reg s R0 ≡ 0 → ∃ λ s′ → Walk cv C ws (reg s LR) (Heads cv C ws (+ 16)) (+ 16) s [] (back s′)
  small-runs cv C refl (state r f m) z = _ , Walk.go (StepA.stepA Ix.in-here (λ { (inj₁ ()) ; (inj₂ (_ , ())) })) (Walk.left (Ix.in-there Ix.in-here) refl (cong isZero z) refl)
    where isZero : ℕ → _
          isZero v = holds CEq (fl (step 24 CAl (proj₁ small-is) (state (λ { R0 → v ; x → r x }) f m)))
