-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3's link, a function left as it is (plan 0.16, "The
-- instance"): the same code, run from states alike but on a set of stale
-- addresses (its callers' frames rewritten into variables up the call
-- stack), where no access of its run reaches the set, runs alike: the same
-- values, the same calls and the same end, the states alike after.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Stale (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2; trunc)
import Anamorph.Word
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Sem using (St; regs; bytes; mach; Floats; Name)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (ld-eq; accIdx; bind-cong)

module StaleE (F : Floats cp) (Ok : (Name → ℤ) → Set) (g : ℕ → Bool) where

  ev : St → Expr → Maybe ℕ
  ev σ e = Meaning.eval (mach F σ) e

  -- Two states alike but on the stale addresses (and on registers of a
  -- slot's name: a call's slot arguments, set in the output's callee only;
  -- the code of (2) reads none, Av).
  record Alike (σ τ : St) : Set where
    constructor alike
    field
      a-regs : ∀ n → isSlot n ≡ False → regs τ n ≡ regs σ n
      a-mem  : ∀ a → g a ≡ False → bytes τ a ≡ bytes σ a
      -- both memories hold bytes (Prog's HoldsBytes)
      a-hbσ  : ∀ a → bytes σ a ≡ + mod2 (ℕ.suc cp) (bytes σ a)
      a-hbτ  : ∀ a → bytes τ a ≡ + mod2 (ℕ.suc cp) (bytes τ a)
      -- both register files well formed (the register file's Ok)
      a-okσ  : Ok (regs σ)
      a-okτ  : Ok (regs τ)
  open Alike public

  -- What the run gives of an expression: no load reaches the set.
  Av : St → Expr → Set
  Av σ (Const _ _)   = ⊤
  Av σ (RegE r)      = isSlot (regName r) ≡ False
  Av σ (MemE w a)    = (∀ x → ev σ a ≡ just x → ∀ i → In i (accIdx w) → g (mod2 64 (+ x ℤ.+ + i)) ≡ False) × Av σ a
  Av σ (Bin _ a b)   = Av σ a × Av σ b
  Av σ (Shift _ a b) = Av σ a × Av σ b
  Av σ (Rel _ a b)   = Av σ a × Av σ b
  Av σ (Logic _ a b) = Av σ a × Av σ b
  Av σ (Not a)       = Av σ a
  Av σ (Un _ a)      = Av σ a
  Av σ (ZExt _ a)    = Av σ a
  Av σ (SExt _ a)    = Av σ a
  Av σ (Trunc _ a)   = Av σ a
  Av σ (Sel c a b)   = Av σ c × (Av σ a × Av σ b)
  Av σ (Unk _ _)     = ⊤

  AvL : St → List Expr → Set
  AvL σ []       = ⊤
  AvL σ (e ∷ es) = Av σ e × AvL σ es

  module At {σ τ : St} (R : Alike σ τ) where

    open import Anamorph.Flow.Sem.Eval using (module Ops)
    open Ops F τ σ using (binOp-eq; relOp-eq; unOp-eq)
    module Eτ = Meaning (mach F τ)
    module Eσ = Meaning (mach F σ)

    ld-m : ∀ w a (m : Maybe ℕ) → ev σ a ≡ m → (∀ x → ev σ a ≡ just x → ∀ i → In i (accIdx w) → g (mod2 64 (+ x ℤ.+ + i)) ≡ False)
         → map (λ y → mod2 (bits w) (Eτ.load (bits w) y)) m ≡ map (λ y → mod2 (bits w) (Eσ.load (bits w) y)) m
    ld-m w a (just x) e h = cong (λ z → just (mod2 (bits w) z)) (ld-eq (bytes τ) (bytes σ) x (accIdx w) (λ i t → a-mem R _ (h x e i t)))
    ld-m w a nothing  e h = refl

    ev-eq : ∀ e → Av σ e → ev τ e ≡ ev σ e
    ev-eq (Const w k)   A = refl
    ev-eq (RegE r)      A = cong (λ z → just (mod2 (bits (regW r)) z)) (a-regs R (regName r) A)
    ev-eq (MemE w a)    A =
      trans (cong (map (λ y → mod2 (bits w) (Eτ.load (bits w) y))) (ev-eq a (proj₂ A)))
            (ld-m w a (ev σ a) refl (proj₁ A))
    ev-eq (Bin o a b)   A =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → Eτ.binOp o (bits (widthOf a)) x y) (ev-eq a (proj₁ A)) (ev-eq b (proj₂ A)))
            (bind-cong (ev σ a) (λ x → bind-cong (ev σ b) (λ y → binOp-eq o (bits (widthOf a)) x y)))
    ev-eq (Shift o a b) A = cong₂ (λ p q → p >>= λ x → map (Eτ.shOp o (bits (widthOf a)) x) q) (ev-eq a (proj₁ A)) (ev-eq b (proj₂ A))
    ev-eq (Rel o a b)   A =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map Eτ.bool (Eτ.relOp o (bits (widthOf a)) x y)) (ev-eq a (proj₁ A)) (ev-eq b (proj₂ A)))
            (bind-cong (ev σ a) (λ x → bind-cong (ev σ b) (λ y → cong (map Eτ.bool) (relOp-eq o (bits (widthOf a)) x y))))
    ev-eq (Logic LAnd a b) A = cong₂ (λ p q → p >>= λ x → DB.if Eτ.nonzero x then map (λ y → Eτ.bool (Eτ.nonzero y)) q else just 0) (ev-eq a (proj₁ A)) (ev-eq b (proj₂ A))
    ev-eq (Logic LOr a b)  A = cong₂ (λ p q → p >>= λ x → DB.if Eτ.nonzero x then just 1 else map (λ y → Eτ.bool (Eτ.nonzero y)) q) (ev-eq a (proj₁ A)) (ev-eq b (proj₂ A))
    ev-eq (Not a)       A = cong (map (λ x → Eτ.bool (x ℕ.≡ᵇ 0))) (ev-eq a A)
    ev-eq (Un o a)      A =
      trans (cong (λ p → p >>= Eτ.unOp o (bits (widthOf a))) (ev-eq a A))
            (bind-cong (ev σ a) (λ x → unOp-eq o (bits (widthOf a)) x))
    ev-eq (ZExt w a)    A = ev-eq a A
    ev-eq (SExt w a)    A = cong (map (Anamorph.Word.sext (bits (widthOf a)) (bits w))) (ev-eq a A)
    ev-eq (Trunc w a)   A = cong (map (trunc (bits (widthOf a)) (bits w))) (ev-eq a A)
    ev-eq (Sel c a b)   A =
      trans (cong (λ p → p >>= λ v → DB.if Eτ.nonzero v then ev τ a else ev τ b) (ev-eq c (proj₁ A)))
            (bind-cong (ev σ c) (λ v → cong₂ (λ p q → DB.if Eτ.nonzero v then p else q) (ev-eq a (proj₁ (proj₂ A))) (ev-eq b (proj₂ (proj₂ A)))))
    ev-eq (Unk w t)     A = refl

open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (World; done; cut; RegFile; module RegFile; module Run; module RunCore; callGs; callGv; callVals-cong; sigAt; Event)
open import Anamorph.Flow.Live using (lcSigs)
import Haskell.Prim.Maybe as HMb
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Frame.Slots.Store cp dn using (puts-at; puts-miss; store-hb)
open import Data.Empty using (⊥)
open import Anamorph.Flow.Sem using (storeAt; st)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Data.List.Base as DL
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Flow.Live using (byAddr)

-- What the run must give, said of it (of the run only: the link states
-- it before it has the calls' simulations).
module StaleP (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (g : ℕ → Bool)
  (AccW : Expr → Conv → List Arg → ∀ {tv gs avs c σ σ′ ev} → done Wld tv gs avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs avs c σ ev} → cut Wld tv gs avs c σ ev → Set) where

  open StaleE F (RegFile.Ok RF) g
  module I = Run cfg F RF Wld
  open Graph cfg F RF Wld

  -- What the run gives of a statement.
  -- a call's results: none of a slot's name
  ResNS : List Res → Set
  ResNS rs = ∀ r → In r rs → isSlot (regName (resReg r)) ≡ False

  AvS : St → Stmt → Set
  AvS σ (Assign _ e)     = Av σ e
  AvS σ (Store a e)      = Av σ a × Av σ e
  AvS σ (Call t _ xs rs) = Av σ t × (AvL σ (HP.map argVal xs) × ResNS rs)
  AvS σ (IfGoto c _)     = Av σ c
  AvS σ (Switch e _)     = Av σ e
  AvS σ Ret              = ⊤
  AvS σ (Goto _)         = ⊤
  AvS σ (Intrinsic _)    = ⊤
  AvS σ (Comment _)      = ⊤
  AvS σ (Todo _ _)       = ⊤

  AccE : ∀ {σ s σ′ ev} → I.Exec1 σ s σ′ ev → Set
  AccE (RunCore.xCall {t = t} {c = c} {args = xs} _ _ dn _) = AccW t c xs dn
  AccE (RunCore.xAssign _ _)    = ⊤
  AccE (RunCore.xStore _ _)     = ⊤
  AccE RunCore.xComment         = ⊤
  AccE RunCore.xIntrinsic       = ⊤

  AccE1 : ∀ {σ s ev} → I.Cut1 σ s ev → Set
  AccE1 (RunCore.xCallCut {t = t} {c = c} {args = xs} _ _ k) = AccK t c xs k

  AvX : ∀ {σ ss σ″ e} → I.Exec σ ss σ″ e → Set
  AvX RunCore.xNil = ⊤
  AvX (RunCore.xCons {σ = σ} {s = s} x xs) = AvS σ s × (AccE x × AvX xs)

  AvC : ∀ {σ ss e} → I.ExecCut σ ss e → Set
  AvC (RunCore.cHere {σ = σ} {s = s} c)      = AvS σ s × AccE1 c
  AvC (RunCore.cThere {σ = σ} {s = s} x xs) = AvS σ s × (AccE x × AvC xs)

  module BlocksP (bs : List Block) where

    mutual
      AvR : ∀ {a σ e fin} → Runs bs a σ e fin → Set
      AvR rCut                = ⊤
      AvR (rStop h x)         = AvX x
      AvR (rStopIn h c)       = AvC c
      AvR (rOut h)            = ⊤
      AvR (rBlock {_} {b} {_} {σ′} h x go th) = AvX x × (AvL σ′ (termExprs (bTerm b)) × AvTh th)

      AvTh : ∀ {nx σ e fin} → Then bs nx σ e fin → Set
      AvTh (tTo r) = AvR r
      AvTh tRet    = ⊤
      AvTh tEnd    = ⊤


module StaleS (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld Wld′ : World) (g : ℕ → Bool)
  -- no parameter of a signature has a slot's name
  (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HMb.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
  -- what the run gives of each call's result
  (AccW : Expr → Conv → List Arg → ∀ {tv gs avs c σ σ′ ev} → done Wld tv gs avs c σ σ′ ev → Set)
  (AccK : Expr → Conv → List Arg → ∀ {tv gs avs c σ ev} → cut Wld tv gs avs c σ ev → Set)
  -- a call from states alike: alike after, the same events
  (callA : ∀ {t xs tv avs c σ τ σ′ ev} → StaleE.Alike F (RegFile.Ok RF) g σ τ
         → (d : done Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ σ′ ev) → AccW t c xs d
         → Σ St (λ τ′ → done Wld′ tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c τ τ′ ev × StaleE.Alike F (RegFile.Ok RF) g σ′ τ′))
  (cutA  : ∀ {t xs tv avs c σ τ ev} → StaleE.Alike F (RegFile.Ok RF) g σ τ
         → (k : cut Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ ev) → AccK t c xs k
         → cut Wld′ tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c τ ev) where

  open StaleE F (RegFile.Ok RF) g
  open RegFile RF
  open StaleP cfg F RF Wld g AccW AccK public
  module O = Run cfg F RF Wld′
  open Graph cfg F RF Wld
  module OG = Graph cfg F RF Wld′

  -- what a call gives, from states alike: its parameters are of no slot's name
  gv-same : ∀ {σ τ} → Alike σ τ → ∀ tv xs avs → callGv cfg (regs σ) tv xs avs ≡ callGv cfg (regs τ) tv xs avs
  gv-same R tv xs avs = callVals-cong (sigAt (lcSigs cfg) tv) _ _ (HP.map argReg xs) avs
                          (λ ps e p i _ → cong (mod2 (bits (regW p))) (sym (a-regs R (regName p) (sigNS tv ps p e i))))

  ev-all : ∀ {σ τ} → Alike σ τ → ∀ (es : List Expr) → AvL σ es → I.evalAll τ es ≡ I.evalAll σ es
  ev-all R []       A = refl
  ev-all R (e ∷ es) A = cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs)) (At.ev-eq R e (proj₁ A)) (ev-all R es (proj₂ A))

  put-alike : ∀ {σc τc} → Alike σc τc → ∀ rs → ResNS rs → Alike (I.putRes σc rs σc) (O.putRes τc rs τc)
  put-alike {σc} {τc} R rs ns =
    alike (λ n nn → I.put-same (λ m → isSlot m ≡ False) τc σc rs τc σc (λ r i → a-regs R (regName (resReg r)) (ns r i)) (λ m mm → a-regs R m mm) n nn)
          (λ a ga → trans (cong (λ f → f a) (I.put-bytes τc rs τc)) (trans (a-mem R a ga) (sym (cong (λ f → f a) (I.put-bytes σc rs σc)))))
          (λ a → subst (λ μ → μ a ≡ + mod2 (ℕ.suc cp) (μ a)) (sym (I.put-bytes σc rs σc)) (a-hbσ R a))
          (λ a → subst (λ μ → μ a ≡ + mod2 (ℕ.suc cp) (μ a)) (sym (O.put-bytes τc rs τc)) (a-hbτ R a))
          (I.put-ok σc rs σc (a-okσ R)) (O.put-ok τc rs τc (a-okτ R))

  sim1 : ∀ {σ τ s σ′ ev} → Alike σ τ → AvS σ s → (x : I.Exec1 σ s σ′ ev) → AccE x → Σ St (λ τ′ → O.Exec1 τ s τ′ ev × Alike σ′ τ′)
  sim1 {σ} {τ} R A (RunCore.xAssign {r = r} {e = e} {v = v} h fr) _ =
    st (write r v (regs τ)) (bytes τ) , O.xAssign (trans (At.ev-eq R e A) h) fr ,
    alike (λ n nn → local r v (regs τ) (regs σ) n (a-regs R n nn)) (a-mem R) (a-hbσ R) (a-hbτ R)
          (write-ok r v (regs σ) (a-okσ R)) (write-ok r v (regs τ) (a-okτ R))
  sim1 {σ} {τ} R (Aa , Ae) (RunCore.xStore {a = a} {e = e} {x = x} {v = v} ha he) _ =
    st (regs τ) (storeAt cp (bits (widthOf e)) x v (bytes τ)) , O.xStore (trans (At.ev-eq R a Aa) ha) (trans (At.ev-eq R e Ae) he) ,
    alike (a-regs R) (λ y gy → puts-at x v (bytes τ) (bytes σ) (accIdx (widthOf e)) y (a-mem R y gy))
          (store-hb (bits (widthOf e)) x v (bytes σ) (a-hbσ R)) (store-hb (bits (widthOf e)) x v (bytes τ) (a-hbτ R))
          (a-okσ R) (a-okτ R)
  sim1 {σ} {τ} R (At , Axs , Rs) (RunCore.xCall {σ′ = σ′} {t = t} {c = c} {args = xs} {rs = rs} {tv = tv} {avs = avs} ht hx dn fr) aw =
    O.afterCall rs (proj₁ (callA R dn aw)) ,
    O.xCall (trans (At.ev-eq R t At) ht) (trans (ev-all R (HP.map argVal xs) Axs) hx)
            (subst (λ V → done Wld′ tv (callGs cfg tv xs avs) V c τ (proj₁ (callA R dn aw)) _) (gv-same R tv xs avs)
                   (proj₁ (proj₂ (callA R dn aw))))
            fr ,
    put-alike (proj₂ (proj₂ (callA R dn aw))) rs Rs
  sim1 R A RunCore.xComment   _ = _ , RunCore.xComment , R
  sim1 R A RunCore.xIntrinsic _ = _ , RunCore.xIntrinsic , R

  cut1 : ∀ {σ τ s ev} → Alike σ τ → AvS σ s → (k : I.Cut1 σ s ev) → AccE1 k → O.Cut1 τ s ev
  cut1 {σ} {τ} R (At , Axs , Rs) (RunCore.xCallCut {t = t} {c = c} {args = xs} {tv = tv} {avs = avs} ht hx k) ak =
    O.xCallCut (trans (At.ev-eq R t At) ht) (trans (ev-all R (HP.map argVal xs) Axs) hx)
               (subst (λ V → cut Wld′ tv (callGs cfg tv xs avs) V c τ _) (gv-same R tv xs avs) (cutA R k ak))

  consS : ∀ {τ σ′ σ″ s ss e e′} → Σ St (λ τ′ → O.Exec1 τ s τ′ e × Alike σ′ τ′)
        → (∀ {τ′} → Alike σ′ τ′ → Σ St (λ τ″ → O.Exec τ′ ss τ″ e′ × Alike σ″ τ″))
        → Σ St (λ τ″ → O.Exec τ (s ∷ ss) τ″ (e DL.++ e′) × Alike σ″ τ″)
  consS (τ′ , x′ , R′) k = proj₁ (k R′) , RunCore.xCons x′ (proj₁ (proj₂ (k R′))) , proj₂ (proj₂ (k R′))

  thereS : ∀ {τ σ′ s ss e e′} → Σ St (λ τ′ → O.Exec1 τ s τ′ e × Alike σ′ τ′)
         → (∀ {τ′} → Alike σ′ τ′ → O.ExecCut τ′ ss e′)
         → O.ExecCut τ (s ∷ ss) (e DL.++ e′)
  thereS (τ′ , x′ , R′) k = RunCore.cThere x′ (k R′)

  simX : ∀ {σ τ ss σ″ e} → Alike σ τ → (x : I.Exec σ ss σ″ e) → AvX x → Σ St (λ τ″ → O.Exec τ ss τ″ e × Alike σ″ τ″)
  simX {τ = τ} R RunCore.xNil _ = τ , RunCore.xNil , R
  simX R (RunCore.xCons x xs) (a , aw , ax) = consS (sim1 R a x aw) (λ R′ → simX R′ xs ax)

  cutX : ∀ {σ τ ss e} → Alike σ τ → (c : I.ExecCut σ ss e) → AvC c → O.ExecCut τ ss e
  cutX R (RunCore.cHere c) (a , ak) = RunCore.cHere (cut1 R a c ak)
  cutX R (RunCore.cThere x xs) (a , aw , ax) = thereS (sim1 R a x aw) (λ R′ → cutX R′ xs ax)

  -- A block's end: where it goes, the same.
  goS : ∀ {σ τ t nx} → Alike σ τ → AvL σ (termExprs t) → Go σ t nx → OG.Go τ t nx
  goS R A gRet  = gRet
  goS R A gEnd  = gEnd
  goS R A gFall = gFall
  goS R A gGoto = gGoto
  goS {t = TIf c _ _} R A (gIfT h) = gIfT (trans (At.ev-eq R c (proj₁ A)) h)
  goS {t = TIf c _ _} R A (gIfF h) = gIfF (trans (At.ev-eq R c (proj₁ A)) h)
  goS {t = TSwitch e _} R A (gSw h k) = gSw (trans (At.ev-eq R e (proj₁ A)) h) k

  -- How two runs end, alike (a return's values read alike too).
  data FinA : Final → Final → Set where
    fa-ret : ∀ {xs σ τ} → Alike σ τ → AvL σ (HP.map argVal xs) → FinA (fRet xs σ) (fRet xs τ)
    fa-out : ∀ {a σ τ} → Alike σ τ → FinA (fOut a σ) (fOut a τ)
    fa-end : ∀ {σ τ} → Alike σ τ → FinA (fEnd σ) (fEnd τ)
    fa-cut : FinA fCut fCut

  thTo : ∀ {bs a τ e fin} → Σ Final (λ fin′ → OG.Runs bs a τ e fin′ × FinA fin fin′) → Σ Final (λ fin′ → OG.Then bs (goTo a) τ e fin′ × FinA fin fin′)
  thTo (fin′ , r′ , F) = fin′ , tTo r′ , F

  blk2 : ∀ {bs a b τ τ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → O.Exec τ (bStmts b) τ′ e → OG.Go τ′ (bTerm b) nx
       → Σ Final (λ fin′ → OG.Then bs nx τ′ e′ fin′ × FinA fin fin′)
       → Σ Final (λ fin′ → OG.Runs bs a τ (e DL.++ e′) fin′ × FinA fin fin′)
  blk2 h x′ go′ (fin′ , th′ , F) = fin′ , rBlock h x′ go′ th′ , F

  module Blocks (bs : List Block) where

    open BlocksP bs public

    mutual
      sim : ∀ {a σ τ e fin} → Alike σ τ → (r : Runs bs a σ e fin) → AvR r → Σ Final (λ fin′ → OG.Runs bs a τ e fin′ × FinA fin fin′)
      sim R rCut _ = fCut , rCut , fa-cut
      sim R (rStop h x) A = fCut , rStop h (proj₁ (proj₂ (simX R x A))) , fa-cut
      sim R (rStopIn h c) A = fCut , rStopIn h (cutX R c A) , fa-cut
      sim {a} {τ = τ} R (rOut h) _ = fOut a τ , rOut h , fa-out R
      sim R (rBlock {b = b} h x go th) (Ax , At , Ath) = blk {b = b} h (simX R x Ax) go At th Ath

      blk : ∀ {a b σ′ τ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b → Σ St (λ τ′ → O.Exec τ (bStmts b) τ′ e × Alike σ′ τ′)
          → Go σ′ (bTerm b) nx → AvL σ′ (termExprs (bTerm b)) → (th : Then bs nx σ′ e′ fin) → AvTh th
          → Σ Final (λ fin′ → OG.Runs bs a τ (e DL.++ e′) fin′ × FinA fin fin′)
      blk {b = b} h (τ′ , x′ , R′) go At th Ath = blk2 {b = b} h x′ (goS R′ At go) (simTh R′ At go th Ath)

      simTh : ∀ {nx σ τ e fin t} → Alike σ τ → AvL σ (termExprs t) → Go σ t nx → (th : Then bs nx σ e fin) → AvTh th
            → Σ Final (λ fin′ → OG.Then bs nx τ e fin′ × FinA fin fin′)
      simTh R At go (tTo r) A = thTo (sim R r A)
      simTh {τ = τ} R At gRet (tRet {xs}) _ = fRet xs τ , tRet , fa-ret R At
      simTh {τ = τ} R At gEnd tEnd _ = fEnd τ , tEnd , fa-end R

t≢f : True ≡ False → ⊥
t≢f ()

-- ---------------------------------------------------------------------------
-- The keep lemma's run part: a run whose stores avoid D and whose calls
-- each keep D's bytes ends with D's bytes as it started.

module Keep (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (D : ℕ → Bool) where

  module I = Run cfg F RF Wld
  open Graph cfg F RF Wld

  record KeptAt (σ σ′ : St) : Set where
    constructor kept
    field kept-at : ∀ y → D y ≡ True → bytes σ′ y ≡ bytes σ y
  open KeptAt public

  -- What the run gives: a store's bytes not in D, each call keeping D.
  KS : ∀ {σ s σ′ ev} → I.Exec1 σ s σ′ ev → Set
  KS (RunCore.xStore {e = e} {x = x} ha he) = ∀ i → In i (accIdx (widthOf e)) → D (mod2 64 (+ x ℤ.+ + i)) ≡ False
  KS (RunCore.xCall {σ = σ} {σ′ = σ′} _ _ _ _) = KeptAt σ σ′
  KS (RunCore.xAssign _ _) = ⊤
  KS RunCore.xComment      = ⊤
  KS RunCore.xIntrinsic    = ⊤

  KX : ∀ {σ ss σ″ e} → I.Exec σ ss σ″ e → Set
  KX RunCore.xNil         = ⊤
  KX (RunCore.xCons x xs) = KS x × KX xs

  kt-trans : ∀ {σ σ′ σ″} → KeptAt σ σ′ → KeptAt σ′ σ″ → KeptAt σ σ″
  kt-trans h h′ = kept (λ y d → trans (kept-at h′ y d) (kept-at h y d))

  d-ne : ∀ {y z} → D y ≡ True → D z ≡ False → y ≡ z → ⊥
  d-ne {y} d dz refl = t≢f (trans (sym d) dz)

  keep1 : ∀ {σ s σ′ ev} → (x : I.Exec1 σ s σ′ ev) → KS x → KeptAt σ σ′
  keep1 (RunCore.xStore {σ = σ} {e = e} {x = x} {v = v} ha he) k =
    kept (λ y d → puts-miss x v (bytes σ) (accIdx (widthOf e)) y (λ i t e′ → d-ne d (k i t) e′))
  keep1 (RunCore.xCall {σ′ = σ′} {rs = rs} _ _ _ _) k = kept (λ y d → trans (cong (λ f → f y) (I.put-bytes σ′ rs σ′)) (kept-at k y d))
  keep1 (RunCore.xAssign _ _) k = kept (λ y d → refl)
  keep1 RunCore.xComment      k = kept (λ y d → refl)
  keep1 RunCore.xIntrinsic    k = kept (λ y d → refl)

  keepX : ∀ {σ ss σ″ e} → (x : I.Exec σ ss σ″ e) → KX x → KeptAt σ σ″
  keepX RunCore.xNil k = kept (λ y d → refl)
  keepX (RunCore.xCons x xs) (k , ks) = kt-trans (keep1 x k) (keepX xs ks)

  -- How a run ends: D's bytes kept to its end state.
  FinK : St → Final → Set
  FinK σ (fRet _ σ′) = KeptAt σ σ′
  FinK σ (fEnd σ′)   = KeptAt σ σ′
  FinK σ (fOut _ σ′) = KeptAt σ σ′
  FinK σ fCut        = ⊤

  module KBlocks (bs : List Block) where

    mutual
      KR : ∀ {a σ e fin} → Runs bs a σ e fin → Set
      KR rCut          = ⊤
      KR (rStop h x)   = ⊤
      KR (rStopIn h c) = ⊤
      KR (rOut h)      = ⊤
      KR (rBlock h x go th) = KX x × KTh th

      KTh : ∀ {nx σ e fin} → Then bs nx σ e fin → Set
      KTh (tTo r) = KR r
      KTh tRet    = ⊤
      KTh tEnd    = ⊤

    fin-trans : ∀ {σ σ′} fin → KeptAt σ σ′ → FinK σ′ fin → FinK σ fin
    fin-trans (fRet _ _) h h′ = kt-trans h h′
    fin-trans (fEnd _)   h h′ = kt-trans h h′
    fin-trans (fOut _ _) h h′ = kt-trans h h′
    fin-trans fCut       h h′ = tt

    mutual
      keep : ∀ {a σ e fin} → (r : Runs bs a σ e fin) → KR r → FinK σ fin
      keep rCut          _ = tt
      keep (rStop h x)   _ = tt
      keep (rStopIn h c) _ = tt
      keep (rOut h)      _ = kept (λ y d → refl)
      keep (rBlock {fin = fin} h x go th) (kx , kt) = fin-trans fin (keepX x kx) (keepTh th kt)

      keepTh : ∀ {nx σ e fin} → (th : Then bs nx σ e fin) → KTh th → FinK σ fin
      keepTh (tTo r) k = keep r k
      keepTh tRet    _ = kept (λ y d → refl)
      keepTh tEnd    _ = kept (λ y d → refl)
