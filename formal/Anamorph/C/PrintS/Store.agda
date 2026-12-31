-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A store, printed, run (plan 0.16, section 4, C6c, step 4): the IR's
-- `*a = e` of w bits (Flow.Sem's xStore) and the C statement the statement
-- printer gives for it (PrintS.prStore: to the place PrintE prints for a
-- load from a), run in C states that hold what the IR states hold
-- (Anamorph.C.PrintS.Assign's Holds): the place is at the IR's address,
-- of w bits (Anamorph.C.PrintE.Sound.Place), the value stored is the IR's
-- (setVal-ok), so the memories after are the same.
module Anamorph.C.PrintS.Store where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP
open import Haskell.Prelude using (String)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr using (Expr; Reg; MkReg; regName; regW; widthOf; W; MemE)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.Prim using (eqI)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; St; st; regs; bytes; mach; RegFile; storeAt)
open import Anamorph.C.Syntax using (CTy; AtS; CE; EVar; Ty) renaming (bits to tbits)
open import Anamorph.C.Int using (cast)
open import Anamorph.C.PrintE using (P; MkP; pe; Flt; MkFlt; Ix; MkIx; IxB; PCfg; MkPCfg; prE; prMem; fltE; fltP; wBits; cBits)
open import Anamorph.C.PrintE.Sound.Base using (wBits-ok)
open import Anamorph.C.PrintE.Sound.TopBase using (hbind; hjust)
open import Anamorph.C.PrintE.Sound.Place using (module Place)
open import Anamorph.C.Stmt using (CS; SStore)
open import Anamorph.C.Exec
open import Anamorph.C.PrintS using (prStore; setVal; isPlace)
open import Anamorph.C.PrintS.Sound using (module SetOk)
open import Anamorph.C.PrintS.Assign using (module AssignOk)

-- (the float printer's text is a variable: no place)
notPl : ∀ (b : Bool) nm t1 t2 X Y s1 s2 n →
        isPlace (pe (HP.if b then MkP (EVar nm t1) X s1 n else MkP (EVar nm t2) Y s2 n)) ≡ false
notPl true  nm t1 t2 X Y s1 s2 n = refl
notPl false nm t1 t2 X Y s1 s2 n = refl

fltNot : ∀ c (f : Flt) w → isPlace (pe (fltP c f w)) ≡ false
fltNot c (MkFlt s b) w = notPl (b HP.&& eqI (cBits w) (wBits w)) s _ _ _ _ _ _ _

T≢F : true ≡ false → ⊥
T≢F ()

module StoreOk (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (j : ℕ)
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
           (ixb : ℤ → ℤ → HM.Maybe IxB) where
  open AssignOk cfg F RF j vty adr sg sy isPtr sa sas si sis same elm pty vw j6 j31 syms ixs fl ixb
    using (c; Holds; holds; hvar; hmem; Flts; memOf)
  open ExecC (suc j) F vty adr

  -- (what a load of w bits at a prints, a place: PrintE's load, not the
  -- float printer's variable)
  plMem : ∀ w a pl (mf : HM.Maybe P) → fltE c (MemE w a) ≡ mf → HP.maybe (prMem c w a) HM.Just mf ≡ HM.Just pl
        → isPlace (pe pl) ≡ true → prMem c w a ≡ HM.Just pl
  plMem w a pl HM.Nothing    ef e ip = e
  plMem w a pl (HM.Just f′) ef e ip =
    let (f , _ , e2) = hbind (fl (MemE w a)) _ ef
    in Data.Empty.⊥-elim (T≢F (trans (sym ip) (subst (λ q → isPlace (pe q) ≡ false) (trans (hjust e2) (hjust e)) (fltNot c f w))))

  -- (the place found, the value printed: the two states after)
  storeP : ∀ σ σc w a e u x v cs → a ∶ u → e ∶ w → Holds σ σc → Flts σ σc
         → IMeaning.eval (mach F σ) a ≡ just x → IMeaning.eval (mach F σ) e ≡ just v
         → ∀ pl → prE c (MemE w a) ≡ HM.Just pl → ∀ b → isPlace (pe pl) ≡ b
         → (HP.if b then (prE c e HP.>>= λ p → setVal (+ suc j) (wBits w) (wBits (widthOf e)) p HP.>>= λ ce → HM.Just (SStore (pe pl) ce))
            else HM.Nothing) ≡ HM.Just cs
         → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (regs σ) (storeAt cp (bits w) x v (bytes σ))) σc′)
  storeP σ σc w a e u x v cs ha he H hf ea ev pl epl false ib ()
  storeP σ σc w a e u x v cs ha he H hf ea ev pl epl true ib hp1 =
    let em = plMem w a pl (fltE c (MemE w a)) refl epl ib
        pk = Place.place-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                            (memOf σ σc (hmem H)) syms ixs fl hf ixb w ha x pl ea em
        t = proj₁ pk
        tb = trans (proj₂ (proj₂ pk)) (wBits-ok w)
        (p , ep , hp2) = hbind (prE c e) _ hp1
        (ce , es , hp3) = hbind (setVal (+ suc j) (wBits w) (wBits (widthOf e)) p) _ hp2
        es′ = subst₂ (λ A B → setVal (+ suc j) A B p ≡ HM.Just ce) (wBits-ok w) (cong wBits (widthOf-sound he)) es
        sv = SetOk.setVal-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                             (memOf σ σc (hmem H)) syms ixs fl hf ixb he v p ce (bits w) t ev ep tb es′
    in subst (λ s → Σ CSt (λ σc′ → ExecS σc s σc′ ⊗ Holds (st (regs σ) (storeAt cp (bits w) x v (bytes σ))) σc′)) (hjust hp3)
         ( setBytes (storeAt cp ℤ.∣ tbits t ∣ x (cast t (tyC σc ce) (proj₁ sv)) (cbytes σc)) σc
         , xStore (proj₁ (proj₂ pk)) (proj₁ (proj₂ sv))
         , holds (hvar H)
                 (trans (cong₂ (λ B V → storeAt cp B x V (cbytes σc)) (cong ℤ.∣_∣ tb) (proj₂ (proj₂ sv)))
                        (cong (storeAt cp (bits w) x v) (hmem H))) )

  -- A store `*a = e` of the IR (Flow.Sem's xStore: the address x, the
  -- value v, of e's w bits) and the C statement printed for it (prStore):
  -- the printed statement runs, and the states after hold as the states
  -- before did.
  store-ok : ∀ σ σc w a e u x v cs → a ∶ u → e ∶ w → Holds σ σc → Flts σ σc
           → IMeaning.eval (mach F σ) a ≡ just x → IMeaning.eval (mach F σ) e ≡ just v
           → prStore c w a e ≡ HM.Just cs
           → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (regs σ) (storeAt cp (bits w) x v (bytes σ))) σc′)
  store-ok σ σc w a e u x v cs ha he H hf ea ev hp =
    let (pl , epl , hp1) = hbind (prE c (MemE w a)) _ hp
    in storeP σ σc w a e u x v cs ha he H hf ea ev pl epl (isPlace (pe pl)) refl hp1
