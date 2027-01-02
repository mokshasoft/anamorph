-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A run of the example's lifted program, so that what is proved of its
-- runs is of something: `main` called with 1, which goes round its loop
-- once, calls `inc` and returns 2. Every step is computed.
module Anamorph.Example.Ran where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; subst; sym; trans)
import Haskell.Prim.Maybe as HM

open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Prem1 using (one-name)
open import Anamorph.Flow.Target using (lcClobbers)
open import Anamorph.Flow.Frame.Slots.Store 7 True using (store-hb)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Prog.Laws using (module ProgOk)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

module P = Prog cfg F RFof Pr E prog0
module DK = ProgOk cfg F RFof Pr E prog0

-- registers: those named, every other 0
file : ℕ → ℕ → ℕ → ℕ → String → ℤ
file a b s e n = if n == "r0" then + a else (if n == "r1" then + b else (if n == "sp" then + s else (if n == "sp0" then + e else + 0)))

-- ---------------------------------------------------------------------------
-- Files of registers of their widths, memories of bytes: every step keeps
-- both

Bytes : St → Set
Bytes σ = ∀ a → bytes σ a ≡ + mod2 8 (bytes σ a)

Kept : St → Set
Kept σ = RegFile.Ok RF (regs σ) × Bytes σ

range : ∀ (a b c d : Bool) (x y s e : ℕ) → x ≡ mod2 32 (+ x) → y ≡ mod2 32 (+ y) → s ≡ mod2 32 (+ s) → e ≡ mod2 32 (+ e)
      → let n = if a then + x else (if b then + y else (if c then + s else (if d then + e else + 0))) in n ≡ + mod2 32 n
range True  b     c     d     x y s e hx hy hs he = cong +_ hx
range False True  c     d     x y s e hx hy hs he = cong +_ hy
range False False True  d     x y s e hx hy hs he = cong +_ hs
range False False False True  x y s e hx hy hs he = cong +_ he
range False False False False x y s e hx hy hs he = refl

file-ok : ∀ x y s e → x ≡ mod2 32 (+ x) → y ≡ mod2 32 (+ y) → s ≡ mod2 32 (+ s) → e ≡ mod2 32 (+ e) → RegFile.Ok RF (file x y s e)
file-ok x y s e hx hy hs he = record
  { ok-range = λ n w h → subst (λ u → file x y s e n ≡ + mod2 u (file x y s e n)) (just-inj (trans (sym (fits-ok (r32 n) refl)) h))
                               (range (n == "r0") (n == "r1") (n == "sp") (n == "sp0") x y s e hx hy hs he)
  ; ok-part  = λ n w o () }

module Keep {W : World} (kd : ∀ {tv gs avs c σ σ′ e} → done W tv gs avs c σ σ′ e → Kept σ′) where
  open RunCore cfg F RF

  step : ∀ {σ s σ′ e} → Kept σ → Run.Exec1 cfg F RF W σ s σ′ e → Kept σ′
  step (o , b) (xAssign {r = r} {v = n} _ _)      = RegFile.write-ok RF r n _ o , b
  step {σ} (o , b) (xStore {e = e} {x = x} {v = n} _ _) = o , store-hb (bits (widthOf e)) x n (bytes σ) b
  step k (xCall {σ′ = σ′} {rs = rs} _ _ d _)      = let (o , b) = kd d in
    Results.put-ok cfg RF σ′ rs σ′ o , subst (λ μ → ∀ a → μ a ≡ + mod2 8 (μ a)) (sym (Results.put-bytes cfg RF σ′ rs σ′)) b
  step k xComment                                 = k
  step k xIntrinsic                               = k

  steps : ∀ {σ ss σ′ e} → Kept σ → Run.Exec cfg F RF W σ ss σ′ e → Kept σ′
  steps k xNil         = k
  steps k (xCons x xs) = steps (step k x) xs

-- ---------------------------------------------------------------------------
-- The statements, computed

set : ∀ {W σ r e n} → fitsB r ≡ True → RunCore.evalS cfg F RF W σ e ≡ just n → Run.Exec1 cfg F RF W σ (Assign r e) (RunCore.setReg cfg F RF W r n σ) []
set {r = r} f e = RunCore.xAssign e (fits-ok r f)

kept-done : ∀ n k {tv gs avs c σ σ′ e} → done (P.callsAt n k) tv gs avs c σ σ′ e → Kept σ′
kept-done n k d = DK.done-ok n {k} d , DK.done-bytes n {k} d

-- What a callee leaves its caller: memory as it left it, the clobbered
-- registers as it left them, the rest the caller's.
after : ℕ → St → St → St
after k σc σe = st (P.clobWrites k (Std []) (λ n → mod2 32 (regs σe n)) (regs σc)) (bytes σe)

writes-ok : ∀ k f ns ρ → RegFile.Ok RF ρ → RegFile.Ok RF (P.writesBy k f ns ρ)
writes-ok k f []       ρ o = o
writes-ok k f (m ∷ ms) ρ o = RegFile.write-ok RF (P.clobReg m) (f m) _ (writes-ok k f ms ρ o)

leaves : ∀ k b σc σe → RegFile.Ok RF (regs σc) → Bytes σe → regs (after k σc σe) "r0" ≡ regs σe "r0"
       → P.Leave k (Std []) ("r0" ∷ []) b σc σe (after k σc σe)
leaves k b σc σe o hb e =
  (λ _ _ → refl) , writes-ok k (λ m → mod2 32 (regs σe m)) (lcClobbers cfg (Std [])) (regs σc) o
  , (((λ m → mod2 32 (regs σe m)) , λ _ → refl) , λ n i _ → subst (λ m → regs (after k σc σe) m ≡ regs σe m) (sym (one-name n "r0" i)) e) , (λ _ _ ()) , hb

-- ---------------------------------------------------------------------------
-- `inc`, called with 1 over any memory of bytes, from a stack pointer of
-- 65528: it returns 2

open GraphCore cfg F RF
open RunCore cfg F RF

incIn : (ℕ → ℤ) → St
incIn μ = st (file 1 0 65528 65528) μ

-- its statements, and its state at its return
incSteps : ∀ (W : World) μ → Σ St (λ σe → Run.Exec cfg F RF W (incIn μ) (down ∷ put 4 r0 ∷ Assign r1 (at 4) ∷ Assign r0 (Bin Add (v r1) (k 1)) ∷ up ∷ []) σe []
                                        × (P.evalR σe (v r0 ∷ []) ≡ just (2 ∷ [])))
incSteps W μ = _ , xCons (set refl refl) (xCons (xStore refl refl) (xCons (set refl refl) (xCons (set refl refl) (xCons (set refl refl) xNil)))) , refl

incDone : ∀ n σ → Kept σ → regs σ "sp" ≡ + 65528
        → Σ St (λ σ′ → done (P.callsAt (suc n) 16) 256 (r0 ∷ []) (1 ∷ []) (Std []) σ σ′ [] × (regs σ′ "r0" ≡ + 2))
incDone n σ (o , hb) e =
  let (σe , xs , r) = incSteps (P.callsAt n 256) (bytes σ)
      (oe , be)     = Keep.steps (λ {tv} {gs} {avs} {c} {σ₁} {σ₂} {e₁} → kept-done n 256 {tv} {gs} {avs} {c} {σ₁} {σ₂} {e₁}) (file-ok 1 0 65528 65528 refl refl refl refl , hb) xs
      σr            = P.retSt 256 (r0 ∷ []) (2 ∷ []) σe
      sp            = cong (λ z → mod2 32 (z ℤ.- + 0)) (sym e)
  in after 16 σ σr
   , inj₂ (inc , refl , incIn (bytes σ)
          , ((λ _ → refl) , file-ok 1 0 65528 65528 refl refl refl refl , (refl , tt) , sp , sp , tt , (λ _ _ ()) , cong (λ z → pStack Pr (mod2 32 (z ℤ.- + 0))) e)
          , σr , P.Body.bRet refl (rBlock refl xs gRet tRet) r , leaves 16 (P.callerBase σ (r0 ∷ []) (1 ∷ [])) σ σr o be refl)
   , refl

-- ---------------------------------------------------------------------------
-- `main`, called with 1: once round its loop, and 2 returned

mainIn : St
mainIn = st (file 1 0 65536 65536) (λ _ → + 0)

kept₀ : ∀ {a} → a ≡ mod2 32 (+ a) → ∀ e → e ≡ mod2 32 (+ e) → Kept (st (file a 0 65536 e) (λ _ → + 0))
kept₀ h e he = file-ok _ 0 65536 e h refl refl he , λ _ → refl

-- up to the call: the frame set up, the count found 1, and 1 passed
before : ∀ W → Σ St (λ σ₁ → Run.Exec cfg F RF W mainIn (down ∷ Assign r1 (k 0) ∷ put 0 r1 ∷ put 4 r0 ∷ []) σ₁ []
             × Σ St (λ σ₂ → Run.Exec cfg F RF W σ₁ (Assign r1 (at 4) ∷ []) σ₂ [] × (RunCore.evalS cfg F RF W σ₂ (Rel Ne (v r1) (k 0)) ≡ just 1)
             × Σ St (λ σ₃ → Run.Exec1 cfg F RF W σ₂ (Assign r0 (at 4)) σ₃ [] × (regs σ₃ "sp" ≡ + 65528) × (RunCore.evalS cfg F RF W σ₃ (v r0) ≡ just 1))))
before W = _ , xCons (set refl refl) (xCons (set refl refl) (xCons (xStore refl refl) (xCons (xStore refl refl) xNil)))
         , _ , xCons (set refl refl) xNil , refl
         , _ , set refl refl , refl , refl

resIn : ∀ x → In x (MkRes r0 r0 ∷ []) → RegFile.Fits RF (resVar x)
resIn ._ in-here = fits-ok r0 refl
resIn _  (in-there ())

-- main's blocks, each from where the one before left (a stage of its own:
-- Agda would copy the states into one term)
module Main (n : ℕ) where
  Wd : World
  Wd = P.callsAt (suc n) 16

  kds : ∀ {σ ss σ′ e} → Kept σ → Run.Exec cfg F RF Wd σ ss σ′ e → Kept σ′
  kds = Keep.steps {Wd} (λ {tv} {gs} {avs} {c} {σ} {σ′} {e} → kept-done (suc n) 16 {tv} {gs} {avs} {c} {σ} {σ′} {e})

  s₁ s₂ s₃ s₄ : St
  s₁ = proj₁ (before Wd)
  s₂ = proj₁ (proj₂ (proj₂ (before Wd)))
  s₃ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (before Wd))))))

  x₁ : Run.Exec cfg F RF Wd mainIn (down ∷ Assign r1 (k 0) ∷ put 0 r1 ∷ put 4 r0 ∷ []) s₁ []
  x₁ = proj₁ (proj₂ (before Wd))

  x₂ : Run.Exec cfg F RF Wd s₁ (Assign r1 (at 4) ∷ []) s₂ []
  x₂ = proj₁ (proj₂ (proj₂ (proj₂ (before Wd))))

  x₃ : Run.Exec1 cfg F RF Wd s₂ (Assign r0 (at 4)) s₃ []
  x₃ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (before Wd)))))))

  t₂ : RunCore.evalS cfg F RF Wd s₂ (Rel Ne (v r1) (k 0)) ≡ just 1
  t₂ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (before Wd)))))

  k₂ : Kept s₂
  k₂ = kds (kds (kept₀ refl 65536 refl) x₁) x₂

  k₃ : Kept s₃
  k₃ = kds k₂ (xCons x₃ xNil)

  s₄ = proj₁ (incDone n s₃ k₃ refl)

  d₄ : done Wd 256 (r0 ∷ []) (1 ∷ []) (Std []) s₃ s₄ []
  d₄ = proj₁ (proj₂ (incDone n s₃ k₃ refl))

  s₅ : St
  s₅ = Results.putRes cfg RF s₄ (MkRes r0 r0 ∷ []) s₄

  xc : Run.Exec1 cfg F RF Wd s₃ (Call (k 256) (Std []) (MkArg r0 (v r0) ∷ []) (MkRes r0 r0 ∷ [])) s₅ []
  xc = xCall {avs = 1 ∷ []} refl refl d₄ resIn

  -- the sum 2, the count 0
  rest : Σ St (λ σ → Run.Exec cfg F RF Wd s₅ (Assign r1 (at 0) ∷ Assign r1 (Bin Add (v r1) (v r0)) ∷ put 0 r1
                                            ∷ Assign r0 (at 4) ∷ Assign r0 (Bin Sub (v r0) (k 1)) ∷ put 4 r0 ∷ []) σ [])
  rest = _ , xCons (set refl refl) (xCons (set refl refl) (xCons (xStore refl refl) (xCons (set refl refl) (xCons (set refl refl) (xCons (xStore refl refl) xNil)))))

  s₆ : St
  s₆ = proj₁ rest

  x₄ : Run.Exec cfg F RF Wd s₂ (Assign r0 (at 4) ∷ Call (k 256) (Std []) (MkArg r0 (v r0) ∷ []) (MkRes r0 r0 ∷ [])
                               ∷ Assign r1 (at 0) ∷ Assign r1 (Bin Add (v r1) (v r0)) ∷ put 0 r1
                               ∷ Assign r0 (at 4) ∷ Assign r0 (Bin Sub (v r0) (k 1)) ∷ put 4 r0 ∷ []) s₆ []
  x₄ = xCons x₃ (xCons xc (proj₂ rest))

  -- the count found 0
  test : Σ St (λ σ → Run.Exec cfg F RF Wd s₆ (Assign r1 (at 4) ∷ []) σ [] × (RunCore.evalS cfg F RF Wd σ (Rel Ne (v r1) (k 0)) ≡ just 0))
  test = _ , xCons (set refl refl) xNil , refl

  s₇ : St
  s₇ = proj₁ test

  -- the sum read, the frame given back
  out : Σ St (λ σ → Run.Exec cfg F RF Wd s₇ (Assign r0 (at 0) ∷ up ∷ []) σ [] × (P.evalR σ (v r0 ∷ []) ≡ just (2 ∷ [])))
  out = _ , xCons (set refl refl) (xCons (set refl refl) xNil) , refl

  s₈ : St
  s₈ = proj₁ out

  runs : Graph.Runs cfg F RF Wd (fBlocks main) (+ 16) mainIn [] (fRet (MkArg r0 (v r0) ∷ []) s₈)
  runs = rBlock refl x₁ gFall (tTo (rBlock refl x₂ (gIfT t₂) (tTo (rBlock refl x₄ gGoto (tTo
           (rBlock refl (proj₁ (proj₂ test)) (gIfF (proj₂ (proj₂ test))) (tTo (rBlock refl (proj₁ (proj₂ out)) gRet tRet))))))))

  k₈ : Kept s₈
  k₈ = kds (kds (kds k₂ x₄) (proj₁ (proj₂ test))) (proj₁ (proj₂ out))

-- The whole call: from a caller's state, `main` of 1 returns 2
σ₀ : St
σ₀ = st (file 1 0 65536 0) (λ _ → + 0)

ran : ∀ n → Σ St (λ σ′ → done (P.callsAt (suc (suc n)) 0) 16 (r0 ∷ []) (1 ∷ []) (Std []) σ₀ σ′ [] × (regs σ′ "r0" ≡ + 2))
ran n = after 0 σ₀ σr
      , inj₂ (main , refl , mainIn , ((λ _ → refl) , proj₁ (kept₀ {1} refl 65536 refl) , (refl , tt) , refl , refl , tt , (λ _ _ ()) , refl)
             , σr , P.Body.bRet refl (Main.runs n) (proj₂ (proj₂ (Main.out n)))
             , leaves 0 (P.callerBase σ₀ (r0 ∷ []) (1 ∷ [])) σ₀ σr (proj₁ (kept₀ {1} refl 0 refl)) (proj₂ (Main.k₈ n)) refl)
      , refl
  where
    σr : St
    σr = P.retSt 16 (r0 ∷ []) (2 ∷ []) (Main.s₈ n)
