-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The printed C runs as the IR does:
-- the printed C's run is Anamorph.C.Run's of the same tree, each
-- statement the printed one (`pr`) run in a C state (C.Exec's execC), each
-- test the printed one (PrintE's, exactly) valued in it. Where every
-- statement the IR runs is printed by a proved printer (`Printed`) and
-- every test the IR values is printed, the printed C's run from a state
-- that holds the IR's ends as the IR's run does, with the same events, in
-- a state that holds it (Anamorph.C.Run.Sim, at C states holding IR
-- states: PrintS.Assign's Holds, and the register file's Ok).
--
-- Not yet: calls, intrinsics, comments and the trusted statements have no
-- `Printed`, so a body with one is not covered. The float printer's
-- premise (a float's text is a variable holding its value, `fltsAll`) is
-- taken at every state (trusted, formal/TRUSTED.md).
module Anamorph.C.PrintS.Run where

open import Data.Bool.Base using (Bool)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Base as DM
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP
open import Haskell.Prelude using (String; List; []; Either; Left; Right; Integer; iIsStringString; IsString; fromString)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr using (Expr; Reg; regName; regW; widthOf; W)
open import Anamorph.IR.Stmt using (Stmt; Assign; Store)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.Flow.Target using (lcOverlaps; LiveCfg)
open import Anamorph.Flow.Sem using (Floats; St; st; regs; bytes; mach; RegFile; World; module RunCore; Event)
open import Anamorph.C.Syntax using (CTy; AtS) renaming (bits to tbits)
open import Anamorph.C.Int using (num)
open import Anamorph.C.PrintE using (P; Flt; Ix; MkIx; IxB; PCfg; prE; pe; exactP; wB; wBits)
open import Anamorph.C.PrintE.Sound.Top using (module Top)
open import Anamorph.C.PrintE.Sound.TopBase using (module TopB)
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.Stmt using (CS)
open import Anamorph.C.Exec
open import Anamorph.C.PrintS using (prSet; prSetP; prSetter; prStore)
open import Anamorph.C.PrintS.Assign using (module AssignOk)
open import Anamorph.C.PrintS.Store using (module StoreOk)
open import Anamorph.C.Run using (runK)
open import Anamorph.C.Run.Sim using (module Sim)

module RunOk (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (j : ℕ)
           (vty : String → CTy) (adr : String → ℕ)
           (sg : String → Bool) (sy : ℤ → ℤ → HM.Maybe String) (isPtr : String → Bool)
           (sa : String → ℤ → ℤ → HM.Maybe AtS) (sas : String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : String → String → Bool) (elm : String → HM.Maybe ℤ) (pty : String → String)
           (vw : String → ℤ)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → adr nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + adr nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (ixb : ℤ → ℤ → HM.Maybe IxB)
           -- the variables' file (each name overlaps itself alone)
           (flat : ∀ n → lcOverlaps cfg n ≡ n HP.∷ []) where
  open RegFile RF using (write; write-ok; Fits) renaming (Ok to ROk)
  open RunCore cfg F RF Wd using (Exec1; xAssign; xStore; evalS)
  open AssignOk cfg F RF j vty adr sg sy isPtr sa sas si sis same elm pty vw j6 j31 syms ixs fl ixb
    using (c; Holds; holds; hvar; hmem; Flts; memOf; assign-flat; setter-flat; setP-flat)
  open StoreOk cfg F RF j vty adr sg sy isPtr sa sas si sis same elm pty vw j6 j31 syms ixs fl ixb using (store-ok)
  open ExecC (suc j) F vty adr

  -- A statement printed by a proved printer, typed as the IR is.
  data Printed : Stmt → CS → Set where
    pSet    : ∀ {r e cw cs} → e ∶ regW r → wBits (regW r) ≡ vw (regName r) → tbits (vty (regName r)) ≡ + cw
            → prSet c (+ cw) (regName r) e ≡ HM.Just cs → Printed (Assign r e) cs
    pSetP   : ∀ {r e cs} → e ∶ regW r → wBits (regW r) ≡ vw (regName r)
            → prSetP c (regName r) e ≡ HM.Just cs → Printed (Assign r e) cs
    pSetter : ∀ {r f e cw cs} → e ∶ regW r → wBits (regW r) ≡ vw (regName r) → tbits (vty (regName r)) ≡ + cw
            → prSetter c (+ cw) (regName r) f e ≡ HM.Just cs → Printed (Assign r e) cs
    pStore  : ∀ {a e u cs} → a ∶ u → e ∶ widthOf e
            → prStore c (widthOf e) a e ≡ HM.Just cs → Printed (Store a e) cs

  -- The C states that hold the IR's (and the IR's register file is one).
  R : St → CSt → Set
  R σ σc = Holds σ σc ⊗ ROk (regs σ)

  -- The printed C's statements and tests: the printed statement run, the
  -- printed test's number.
  runCS : DM.Maybe CSt → Either String (CSt HP.× List Event)
  runCS (just σc′) = Right (σc′ HP., [])
  runCS nothing    = Left "no meaning"

  exeC : (Stmt → HM.Maybe CS) → Stmt → CSt → Either String (CSt HP.× List Event)
  exeC pr x σc = HP.maybe (Left "not printed") (λ cs → runCS (execC σc cs)) (pr x)

  numJ : CTy → DM.Maybe ℕ → HM.Maybe Integer
  numJ t (just y) = HM.Just (num t y)
  numJ t nothing  = HM.Nothing

  valC : Expr → CSt → HM.Maybe Integer
  valC x σc = prE c x HP.>>= λ p → numJ (tyC σc (pe (exactP (+ suc j) (wB x) p))) (evalC σc (pe (exactP (+ suc j) (wB x) p)))

  -- A printed statement and a printed value, of states related: as the
  -- relations say it (C.PrintLink's), and as the functions do (Runs).
  module Facts (fltsAll : ∀ σ σc → Holds σ σc → Flts σ σc) where
    stmtR : ∀ {x σ σc σ′ es cs} → R σ σc → Exec1 σ x σ′ es → Printed x cs
          → Σ CSt (λ σc′ → es ≡ [] ⊗ ExecS σc cs σc′ ⊗ R σ′ σc′)
    stmtR {Assign r e} {σ} {σc} {cs = cs} (H , ok) (xAssign {v = v} ev fr) (pSet h okr tv hp) =
      let (σc′ , ex , H′) = assign-flat flat σ σc r e v cs h H (fltsAll σ σc H) ok fr okr _ tv ev hp
      in σc′ , refl , ex , (H′ , write-ok r v (regs σ) ok)
    stmtR {Assign r e} {σ} {σc} {cs = cs} (H , ok) (xAssign {v = v} ev fr) (pSetP h okr hp) =
      let (σc′ , ex , H′) = setP-flat flat σ σc r e v cs h H (fltsAll σ σc H) ok fr okr ev hp
      in σc′ , refl , ex , (H′ , write-ok r v (regs σ) ok)
    stmtR {Assign r e} {σ} {σc} {cs = cs} (H , ok) (xAssign {v = v} ev fr) (pSetter {f = f} h okr tv hp) =
      let (σc′ , ex , H′) = setter-flat flat σ σc r f e v cs h H (fltsAll σ σc H) ok fr okr _ tv ev hp
      in σc′ , refl , ex , (H′ , write-ok r v (regs σ) ok)
    stmtR {Store a e} {σ} {σc} {cs = cs} (H , ok) (xStore {x = x} {v = v} ea ev) (pStore {u = u} ha he hp) =
      let (σc′ , ex , H′) = store-ok σ σc (widthOf e) a e u x v cs ha he H (fltsAll σ σc H) ea ev hp
      in σc′ , refl , ex , (H′ , ok)

    valB : ∀ x σ σc i v w p → R σ σc → x ∶ w → i ≡ + v → evalS σ x ≡ just v → prE c x ≡ HM.Just p → valC x σc ≡ HM.Just i
    valB x σ σc i v w p (H , ok) h iv ev ep =
      let o = Top.prE-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                         (memOf σ σc (hmem H)) syms ixs fl (fltsAll σ σc H) ixb h v p ev ep
          xa = TopB.exAt (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                         (memOf σ σc (hmem H)) syms ixs fl (fltsAll σ σc H) ixb w v p o
          q = exactP (+ suc j) (wBits w) p
          oq = proj₁ xa
          wq = cong (λ u → exactP (+ suc j) (wBits u) p) (widthOf-sound h)
      in trans (cong (λ m → m HP.>>= λ p′ → numJ (tyC σc (pe (exactP (+ suc j) (wB x) p′))) (evalC σc (pe (exactP (+ suc j) (wB x) p′)))) ep)
           (trans (cong (λ q′ → numJ (tyC σc (pe q′)) (evalC σc (pe q′))) wq)
             (trans (cong (numJ (tyC σc (pe q))) (Meaning.Ok.okEv oq))
               (cong HM.Just (trans (cong (λ t → num t (Meaning.Ok.okX oq)) (Meaning.Ok.okTy oq)) (trans (proj₂ xa) (sym iv))))))

  module Runs (exe : Stmt → St → Either String (St HP.× List Event)) (val : Expr → St → HM.Maybe Integer)
              (exe-ok : ∀ x σ σ2 es → exe x σ ≡ Right (σ2 HP., es) → Exec1 σ x σ2 es)
              (val-ok : ∀ x σ i → val x σ ≡ HM.Just i → Σ ℕ (λ v → i ≡ + v ⊗ evalS σ x ≡ just v))
              (pr : Stmt → HM.Maybe CS)
              -- every statement the IR runs is printed by a proved printer
              (prAll : ∀ x σ σ2 es → exe x σ ≡ Right (σ2 HP., es) → Σ CS (λ cs → pr x ≡ HM.Just cs ⊗ Printed x cs))
              -- every test the IR values is typed and printed
              (prTest : ∀ x σ i → val x σ ≡ HM.Just i → Σ W (λ w → x ∶ w ⊗ Σ P (λ p → prE c x ≡ HM.Just p)))
              -- the float printer's premise, at every state (trusted)
              (fltsAll : ∀ σ σc → Holds σ σc → Flts σ σc) where
    open Sim {v = Event} R
    open Facts fltsAll

    -- (the printed statement run: the C state after it)
    ranC : ∀ x σc cs σc′ → pr x ≡ HM.Just cs → ExecS σc cs σc′ → exeC pr x σc ≡ Right (σc′ HP., [])
    ranC x σc cs σc′ ep ex = trans (cong (HP.maybe (Left "not printed") (λ cs → runCS (execC σc cs))) ep) (cong runCS (execC-of ex))

    -- (a statement, by how it is printed and how the IR runs it)
    stmtB : ∀ x σ σc σ′ es cs → R σ σc → Exec1 σ x σ′ es → pr x ≡ HM.Just cs → Printed x cs
          → Σ CSt (λ σc′ → exeC pr x σc ≡ Right (σc′ HP., es) ⊗ R σ′ σc′)
    stmtB x σ σc σ′ es cs r h ep pd = stmtC (stmtR r h pd)
      where
        stmtC : Σ CSt (λ σc′ → es ≡ [] ⊗ ExecS σc cs σc′ ⊗ R σ′ σc′) → Σ CSt (λ σc′ → exeC pr x σc ≡ Right (σc′ HP., es) ⊗ R σ′ σc′)
        stmtC (σc′ , refl , ex , r′) = σc′ , ranC x σc cs σc′ ep ex , r′

    exeSim : ExeSim exe (exeC pr)
    exeSim x σ σc σ′ es r e =
      let (cs , ep , pd) = prAll x σ σ′ es e
      in stmtB x σ σc σ′ es cs r (exe-ok x σ σ′ es e) ep pd

    -- (a test: the printed one's number is the IR's)
    valSim : ValSim val valC
    valSim x σ σc i r e =
      let (v , iv , ev) = val-ok x σ i e
          (w , h , p , ep) = prTest x σ i e
      in valB x σ σc i v w p r h iv ev ep

    open Step exe (exeC pr) val valC exeSim valSim

    -- So: the printed C's run, from a state that holds the IR's, ends as the
    -- IR's run does, with the same events, in a state that holds it.
    printed-runs : ∀ n body p σ σc → R σ σc
                 → EndsR (runK n body exe val p σ) (runK n body (exeC pr) valC p σc)
    printed-runs n body p σ σc r = runS n body p σ σc r
