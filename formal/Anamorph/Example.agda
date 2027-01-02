-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- C.Whole's theorem applied to a program, every premise met: so the
-- premises hold together, and a contradiction among them would show here.
-- The machine: three registers of 32 bits, none a part of another, memory
-- of bytes, a stack growing down. The program: `main`, a loop that calls
-- `inc` and adds up what it returns, and `inc`.
-- A statement or a value is the proved printer's where it prints it
-- (`stmtP`, `exprP`, decided by running it); `main-printed` says which of
-- the program's are. The rest is the call, whose text is trusted to do what
-- the call does (`Trust`).
module Anamorph.Example where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.C.Check using (Tab; checkStruct)
open import Anamorph.C.Cont
open import Anamorph.C.Exec using (CSt; cst)
open import Anamorph.C.Link using (module CProg)
open import Anamorph.C.PrintE using (P; PCfg; prE; wBits)
open import Anamorph.C.PrintE.Sound.Base using (wBits-ok)
open import Anamorph.C.PrintLink using (module PrintLink)
open import Anamorph.C.PrintS using (prSet; prStore)
open import Anamorph.C.PrintS.Assign using (module AssignOk)
open import Anamorph.C.PrintS.Run using (module RunOk)
open import Anamorph.C.Printed using (FunP)
open import Anamorph.C.Stmt using (CS)
open import Anamorph.C.Syntax using (CTy; Ty)
open import Anamorph.C.Tree
open import Anamorph.C.Whole using (module Whole)
open import Anamorph.Example.Machine
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Pipeline.Frame using (Joins)
open import Anamorph.Flow.Sem.Compose using (backOf; same-end)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.Prim.Names.Maps using (lookup-all)
open import Anamorph.Word using (mod2)

-- ---------------------------------------------------------------------------
-- The program

k : Integer → Expr
k = Const W32

v : String → Expr
v n = RegE (r32 n)

callInc : Stmt
callInc = Call (k 256) (Std []) (MkArg r0 (v "i") ∷ []) (MkRes r0 (r32 "t") ∷ [])

setS setI addS decI : Stmt
setS = Assign (r32 "s") (k 0)
setI = Assign (r32 "i") (v "r0")
addS = Assign (r32 "s") (Bin Add (v "s") (v "t"))
decI = Assign (r32 "i") (Bin Sub (v "i") (k 1))

more : Expr
more = Rel Ne (v "i") (k 0)

main inc : Func
main = MkFunc 16
  ( MkBlock 16 (setS ∷ setI ∷ []) (TFall 32)
  ∷ MkBlock 32 [] (TIf more 48 64)
  ∷ MkBlock 48 (callInc ∷ addS ∷ decI ∷ []) (TGoto 32)
  ∷ MkBlock 64 [] (TRet (MkArg r0 (v "s") ∷ []))
  ∷ []) ("r0" ∷ [])
inc = MkFunc 256 (MkBlock 256 [] (TRet (MkArg r0 (Bin Add (v "r0") (k 1)) ∷ [])) ∷ []) ("r0" ∷ [])

prog : List Func
prog = main ∷ inc ∷ []

-- s = 0; i = r0; while (i != 0) { t = inc(i); s = s + t; i = i - 1; } return s;
body : List CTree
body = CStmt callInc ∷ CStmt addS ∷ CStmt decI ∷ []

loop ret : CTree
loop = CLoop (While (Test more)) body
ret  = CRet (MkArg r0 (v "s") ∷ [])

mainC incC : List CTree
mainC = CStmt setS ∷ CStmt setI ∷ loop ∷ ret ∷ []
incC  = CRet (MkArg r0 (Bin Add (v "r0") (k 1)) ∷ []) ∷ []

treeOf : Func → List CTree
treeOf f = if fEntry f == 16 then mainC else incC

-- where each block starts in it
tabOf : Func → Tab
tabOf f = if fEntry f == 16
  then (16 HT., At mainC Kstop) ∷ (32 HT., At (loop ∷ ret ∷ []) Kstop) ∷ (48 HT., At body (Kloop (While (Test more)) body (Kseq (ret ∷ []) Kstop))) ∷ (64 HT., At (ret ∷ []) Kstop) ∷ []
  else (256 HT., At incC Kstop) ∷ []

fuel : ℕ → Fuel
fuel ℕ.zero  = Done
fuel (suc n) = More (fuel n)

main-ok : checkStruct (fuel 12) mainC (fBlocks main) 16 (tabOf main) ≡ True
main-ok = refl

inc-ok : checkStruct (fuel 12) incC (fBlocks inc) 256 (tabOf inc) ≡ True
inc-ok = refl

-- ---------------------------------------------------------------------------
-- Its printing: each variable a uint32_t of its register's name

vty : String → CTy
vty _ = Ty False 32

vw : String → Integer
vw _ = 32

module Print (Wd : World) where
  module PL = PrintLink cfg F RF Wd 31 vty (λ _ → 0) (λ _ → False) (λ _ _ → HM.Nothing) (λ _ → False) (λ _ _ _ → HM.Nothing) (λ _ _ _ → False)
    (λ _ _ _ → HM.Nothing) (λ _ _ _ → False) (λ _ _ → False) (λ _ → HM.Nothing) (λ _ → "") vw
    (NP.≤ᵇ⇒≤ 6 31 tt) (NP.≤ᵇ⇒≤ 32 32 tt) (λ _ _ _ ()) (λ _ _ _ _ _ _ ()) (λ _ → HM.Nothing) (λ _ _ → HM.Nothing) (λ _ → refl)
  open PL using (module RO)

  -- The C's state of a machine's state: each variable its register's bits.
  cOf : St → CSt
  cOf σ = cst (λ n → mod2 32 (regs σ n)) (bytes σ)

  bits32 : ∀ q → wBits (regW q) ≡ 32 → bits (regW q) ≡ 32
  bits32 (MkReg _ W32) e = refl
  bits32 (MkReg _ W1)  ()
  bits32 (MkReg _ W8)  ()
  bits32 (MkReg _ W16) ()
  bits32 (MkReg _ W64) ()

  same-c : ∀ σ → RegFile.Ok RF (regs σ) → RO.R σ (cOf σ)
  same-c σ ok = AssignOk.holds (λ q e → cong (λ w → mod2 w (regs σ (regName q))) (sym (bits32 q e))) refl , ok

  pc : PCfg
  pc = PL.c

  -- A statement the proved printer prints, decided; else its text is
  -- trusted.
  assignP : ∀ n e (t : Bool) (w : W) → typedE e ≡ t → widthOf e ≡ w → (m : HM.Maybe CS) → prSet pc 32 n e ≡ m
          → Σ CS (RO.Printed (Assign (r32 n) e)) ⊎ ⊤
  assignP n e True W32 et ew (HM.Just cs) em = inj₁ (cs , RO.pSet (subst (e ∶_) ew (typedE-ok e et)) refl refl em)
  assignP n e _    _   _  _  _            _  = inj₂ tt

  storeP : ∀ a e (t u : Bool) → typedE a ≡ t → typedE e ≡ u → (m : HM.Maybe CS) → prStore pc (widthOf e) a e ≡ m
         → Σ CS (RO.Printed (Store a e)) ⊎ ⊤
  storeP a e True True ta te (HM.Just cs) em = inj₁ (cs , RO.pStore (typedE-ok a ta) (typedE-ok e te) em)
  storeP a e _    _    _  _  _            _  = inj₂ tt

  stmtP : ∀ x → Σ CS (RO.Printed x) ⊎ ⊤
  stmtP (Assign (MkReg n W32) e) = assignP n e (typedE e) (widthOf e) refl refl (prSet pc 32 n e) refl
  stmtP (Store a e)              = storeP a e (typedE a) (typedE e) refl refl (prStore pc (widthOf e) a e) refl
  stmtP _                        = inj₂ tt

  exprB : ∀ x (t : Bool) → typedE x ≡ t → (m : HM.Maybe P) → prE pc x ≡ m → Σ W (λ w → x ∶ w × Σ P (λ p → prE pc x ≡ HM.Just p)) ⊎ ⊤
  exprB x True et (HM.Just p) em = inj₁ (widthOf x , typedE-ok x et , p , em)
  exprB x _    _  _           _  = inj₂ tt

  exprP : ∀ x → Σ W (λ w → x ∶ w × Σ P (λ p → prE pc x ≡ HM.Just p)) ⊎ ⊤
  exprP x = exprB x (typedE x) refl (prE pc x) refl

  -- What a trusted text does: what the IR's does, from a state it stands
  -- for.
  module I = RunCore cfg F RF Wd

  TX : CSt → Stmt → CSt → List Event → Set
  TX τ x τ′ e = Σ St (λ σ → Σ St (λ σ′ → RO.R σ τ × I.Exec1 σ x σ′ e × RO.R σ′ τ′))

  TK : CSt → Stmt → List Event → Set
  TK τ x e = Σ St (λ σ → RO.R σ τ × I.Cut1 σ x e)

  TV : CSt → Expr → ℕ → Set
  TV τ x n = Σ St (λ σ → RO.R σ τ × I.evalS σ x ≡ just n)

  -- A statement leaves a state of the file's, where a call does.
  module Of (wok : ∀ {tv gs vs cv σ σ′ ev} → done Wd tv gs vs cv σ σ′ ev → RegFile.Ok RF (regs σ′)) where
    exec-ok : ∀ {σ x σ′ e} → RegFile.Ok RF (regs σ) → I.Exec1 σ x σ′ e → RegFile.Ok RF (regs σ′)
    exec-ok {σ} ok (RunCore.xAssign {r = r} {v = n} ev f) = RegFile.write-ok RF r n (regs σ) ok
    exec-ok ok (RunCore.xStore ea ev)                     = ok
    exec-ok ok (RunCore.xCall {σ′ = σ′} {rs = rs} et ea d f) = Results.put-ok cfg RF σ′ rs σ′ (wok d)
    exec-ok ok RunCore.xComment                           = ok
    exec-ok ok RunCore.xIntrinsic                         = ok

    funP : FunP cfg F RF Wd
    funP = PL.Of.funP (λ _ _ _ _ _ _ _ ()) (λ _ → ⊤) (λ _ → ⊤) TX TK TV stmtP exprP
      (λ {σ} {τ} {x} {σ′} {e} _ r h → cOf σ′ , (σ , σ′ , r , h , same-c σ′ (exec-ok (proj₂ r) h)) , same-c σ′ (exec-ok (proj₂ r) h))
      (λ {σ} r h → σ , r , h)
      (λ {σ} _ r h → σ , r , h)

-- ---------------------------------------------------------------------------
-- The theorem, of this program

module CP = CProg cfg F RFof Pr E prog treeOf

calls-ok : ∀ n m {tv gs vs cv σ σ′ ev} → done (CP.callsC n m) tv gs vs cv σ σ′ ev → RegFile.Ok RF (regs σ′)
calls-ok ℕ.zero  m (_ , (_ , ok , _) , _)                       = ok
calls-ok (suc n) m (inj₁ (_ , (_ , ok , _) , _))                = ok
calls-ok (suc n) m (inj₂ (_ , _ , _ , _ , _ , _ , (_ , ok , _))) = ok

fp : ∀ n tv → FunP cfg F (RFof tv) (CP.callsC n tv)
fp n tv = Print.Of.funP (CP.callsC n tv) (calls-ok n tv)

module Th = Whole cfg F RFof Pr E prog treeOf tabOf (fuel 12) fp
open Prog cfg F RFof Pr E prog using (callsAt; Enter; TailEnter; byEntry)

-- each function's check, all by one computation
checks : all (λ f → checkStruct (fuel 12) (treeOf f) (fBlocks f) (fEntry f) (tabOf f)) prog ≡ True
checks = refl

checked : Th.SL.AllChecked
checked tv f h = lookup-all (λ f → checkStruct (fuel 12) (treeOf f) (fBlocks f) (fEntry f) (tabOf f)) fEntry (+ tv) prog f checks h

module Pn (n tv : ℕ) = Print (CP.callsC n tv)

enters : ∀ n tv {σ args avs cv σi} → Enter tv σ args avs cv σi → Σ CSt (λ τ → FunP.R (fp n tv) σi τ)
enters n tv {σi = σi} (_ , ok , _) = Pn.cOf n tv σi , Pn.same-c n tv σi ok

tails : ∀ n tv a {σ1 σ1′ τ1} → FunP.R (fp n tv) σ1 τ1 → TailEnter a σ1 σ1′ → Σ CSt (λ τ1′ → FunP.R (fp n a) σ1′ τ1′)
tails n tv a {σ1′ = σ1′} _ (_ , ok , _) = Pn.cOf n a σ1′ , Pn.same-c n a σ1′ ok

-- The passes, here none: the program is the last version.
Calls : ℕ → ℕ → World
Calls = callsAt

none : Joins (λ _ _ _ _ → ⊤) (backOf cfg) (λ _ _ _ _ _ _ _ → ⊤) (λ n m → done (Calls n m)) (λ n m → cut (Calls n m)) (λ n m → done (Calls n m)) (λ n m → cut (Calls n m))
none = record { j-done = λ _ _ {σ′ = σ′} _ _ d → σ′ , d , same-end (λ _ → refl) (λ _ _ → refl) ; j-cut = λ _ _ _ _ x → x }

open Th.Of checked enters tails {λ _ _ _ _ → ⊤} {backOf cfg} {λ _ _ _ _ _ _ _ → ⊤} {λ n m → done (Calls n m)} {λ n m → cut (Calls n m)} none public
  using (printed-done; printed-cut)

-- ---------------------------------------------------------------------------
-- What of the program the proved printer prints: all but the call

left : ∀ {A B : Set} → A ⊎ B → Bool
left (inj₁ _) = True
left (inj₂ _) = False

main-printed : map (λ x → left (Pn.stmtP 0 16 x)) (setS ∷ setI ∷ callInc ∷ addS ∷ decI ∷ []) ≡ True ∷ True ∷ False ∷ True ∷ True ∷ []
main-printed = refl

exprs-printed : map (λ x → left (Pn.exprP 0 16 x)) (more ∷ v "s" ∷ Bin Add (v "r0") (k 1) ∷ []) ≡ True ∷ True ∷ True ∷ []
exprs-printed = refl
