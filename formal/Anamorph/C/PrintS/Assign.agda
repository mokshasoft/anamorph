-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- An assignment, printed, run: the
-- IR's `r := e` (Flow.Sem's xAssign) and the C statement the statement
-- printer gives for it (PrintS.prSet), run in a C state (C.Exec's ExecS)
-- that holds what the IR state holds, end in states that hold it again.
--
-- What a C state holds of an IR state (`Holds`): each variable declared at
-- its register's width (PCfg's pVW) holds that register's value, and the
-- memory is the same. That is PrintE's premise `regs` (and `mem`, C's load
-- being the machine's), so the printed value is the IR's (setVal-ok); a
-- write leaves every other declared variable's register as it was, if no
-- other declared variable is a part of the one written or holds it
-- (assign-ok's premise `apart`), which holds in the variables' file the
-- printed IR runs in (flatModel's: each name overlaps itself alone;
-- assign-flat).
module Anamorph.C.PrintS.Assign where

open import Data.Bool.Base using (Bool)
open import Haskell.Prelude using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_; _^_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP
open import Haskell.Prelude using (String; True; False; _==_; _∷_; [])
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr using (Expr; Reg; regName; regW; widthOf)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.IR.Range using (range; widthOf-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.Member using (_∉N_)
open import Anamorph.Prim.Names using (memberN)
open import Haskell.Prim using (magic)
open import Anamorph.Flow.Target using (lcOverlaps; LiveCfg)
open import Anamorph.Flow.Sem using (Floats; St; st; regs; bytes; mach; RegFile)
open import Anamorph.C.Syntax using (CTy; AtS; PE) renaming (bits to tbits)
open import Anamorph.C.Int using (CEnv; var; load; addr; cast)
open import Anamorph.C.PrintE using (Flt; MkFlt; Ix; MkIx; IxB; PCfg; MkPCfg; prE; prP; wBits)
open import Anamorph.C.PrintE.Sound.Base using (wBits-ok)
open import Anamorph.C.PrintE.Sound.TopBase using (hbind; hjust)
open import Anamorph.C.Stmt using (CS; SSet; SSetP; SSetter)
open import Anamorph.C.Exec
open import Anamorph.C.PrintS using (prSet; prSetP; prSetter; setVal)
open import Anamorph.C.PrintS.Sound using (module SetOk)
open import Anamorph.C.PrintE.Sound.Top using (module Top)

-- (a name compared, and not the same)
neS : ∀ (a b : String) → (a == b) ≡ False → a ≡ b → ⊥
neS a .a e refl = T≢F (eqS-refl a) e

-- (in a list of one other name, not)
apartB : ∀ (a b : String) → (a ≡ b → ⊥) → ∀ t → (a == b) ≡ t → memberN a (b ∷ []) ≡ False
apartB a b ne True e = magic (ne (eqS a b e))
apartB a b ne False e = subst (λ z → (z HP.|| False) ≡ False) (sym e) refl

module AssignOk (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (j : ℕ)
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
  open RegFile RF using (write; Fits; frame; write-read) renaming (Ok to ROk)
  open ExecC (suc j) F vty adr

  c : PCfg
  c = MkPCfg (+ suc j) sg sy isPtr sa sas si sis same elm pty fl ixb vw

  -- What a C state holds of an IR state.
  record Holds (σ : St) (σc : CSt) : Set where
    constructor holds
    field
      hvar : ∀ q → wBits (regW q) ≡ vw (regName q) → cvars σc (regName q) ≡ mod2 (bits (regW q)) (regs σ (regName q))
      hmem : cbytes σc ≡ bytes σ
  open Holds public

  -- (the float printer's premise, of these states: a float's text is a
  -- variable that holds its value)
  Flts : St → CSt → Set
  Flts σ σc = ∀ e s b x → fl e ≡ HM.Just (MkFlt s b) → IMeaning.eval (mach F σ) e ≡ just x → cvars σc s ≡ x

  -- (C's load is the machine's, of the same memory)
  memOf : ∀ σ σc → cbytes σc ≡ bytes σ → ∀ w2 x → mod2 w2 (+ load (envOf σc) w2 x) ≡ mod2 w2 (IMeaning.load (mach F σ) w2 x)
  memOf σ (cst cv μ) refl w2 x = mod2-id w2 (mod2-< w2 (IMeaning.load (mach F σ) w2 x))

  -- (a name's width: one register's of the name, another's of it too)
  bitsSame : ∀ q r → wBits (regW q) ≡ vw (regName q) → wBits (regW r) ≡ vw (regName r) → regName q ≡ regName r
           → bits (regW q) ≡ bits (regW r)
  bitsSame q r hq hr nm =
    cong ℤ.∣_∣ (trans (sym (wBits-ok (regW q))) (trans hq (trans (cong vw nm) (trans (sym hr) (wBits-ok (regW r))))))

  -- (each declared variable, after the write: the one written, by the
  -- printed value; another, as it was)
  hvarB : ∀ σ σc r v y → Holds σ σc → ROk (regs σ) → Fits r → wBits (regW r) ≡ vw (regName r) → v < 2 ^ bits (regW r)
        → (∀ q → wBits (regW q) ≡ vw (regName q) → (regName q ≡ regName r → ⊥) → regName q ∉N lcOverlaps cfg (regName r))
        → y ≡ v → ∀ q → wBits (regW q) ≡ vw (regName q) → ∀ b → (regName q == regName r) ≡ b
        → (HP.if b then y else cvars σc (regName q)) ≡ mod2 (bits (regW q)) (write r v (regs σ) (regName q))
  hvarB σ σc r v y H ok fr okr lt apart yv q okq True eb =
    let nm = eqS (regName q) (regName r) eb
    in trans yv (sym (trans (cong₂ (λ B n → mod2 B (write r v (regs σ) n)) (bitsSame q r okq okr nm) nm)
                            (write-read r v (regs σ) ok fr lt)))
  hvarB σ σc r v y H ok fr okr lt apart yv q okq False eb =
    trans (hvar H q okq)
          (cong (mod2 (bits (regW q))) (sym (frame r v (regs σ) (regName q) (apart q okq (neS (regName q) (regName r) eb)))))

  -- (the statement's value, the two states after)
  assignB : ∀ σ σc r e v → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r → wBits (regW r) ≡ vw (regName r)
          → (∀ q → wBits (regW q) ≡ vw (regName q) → (regName q ≡ regName r → ⊥) → regName q ∉N lcOverlaps cfg (regName r))
          → ∀ cw → tbits (vty (regName r)) ≡ + cw → IMeaning.eval (mach F σ) e ≡ just v
          → ∀ p ce → prE c e ≡ HM.Just p → setVal (+ suc j) (+ cw) (wBits (regW r)) p ≡ HM.Just ce
          → Σ CSt (λ σc′ → ExecS σc (SSet (regName r) ce) σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  assignB σ σc r e v h H hf ok fr okr apart cw tv ev p ce hp hs =
    let sv = SetOk.setVal-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                             (memOf σ σc (hmem H)) syms ixs fl hf ixb h v p ce cw (vty (regName r)) ev hp tv hs
    in setVar (regName r) (cast (vty (regName r)) (tyC σc ce) (proj₁ sv)) σc
     , xSet (proj₁ (proj₂ sv))
     , holds (λ q okq → hvarB σ σc r v (cast (vty (regName r)) (tyC σc ce) (proj₁ sv)) H ok fr okr (range (mach F σ) h ev) apart
                                (proj₂ (proj₂ sv)) q okq (regName q == regName r) refl)
             (hmem H)

  -- An assignment `r := e` of the IR (Flow.Sem's xAssign: its value v, the
  -- register written) and the C statement printed for it (prSet, the
  -- variable of cw bits): the printed statement runs, and the states after
  -- hold as the states before did.
  assign-ok : ∀ σ σc r e v cs → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r → wBits (regW r) ≡ vw (regName r)
            → (∀ q → wBits (regW q) ≡ vw (regName q) → (regName q ≡ regName r → ⊥) → regName q ∉N lcOverlaps cfg (regName r))
            → ∀ cw → tbits (vty (regName r)) ≡ + cw → IMeaning.eval (mach F σ) e ≡ just v
            → prSet c (+ cw) (regName r) e ≡ HM.Just cs
            → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  assign-ok σ σc r e v cs h H hf ok fr okr apart cw tv ev hp =
    let (p , ep , hp2) = hbind (prE c e) _ hp
        (ce , es , hp3) = hbind (setVal (+ suc j) (+ cw) (wBits (widthOf e)) p) _ hp2
        es′ = subst (λ w → setVal (+ suc j) (+ cw) (wBits w) p ≡ HM.Just ce) (widthOf-sound h) es
    in subst (λ s → Σ CSt (λ σc′ → ExecS σc s σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)) (hjust hp3)
             (assignB σ σc r e v h H hf ok fr okr apart cw tv ev p ce ep es′)

  -- In the variables' file (flatModel's, where the printed IR runs: each
  -- name overlaps itself alone) no other variable shares the bits of the
  -- register written, so `apart` holds.
  apartFlat : (∀ n → lcOverlaps cfg n ≡ n ∷ []) → ∀ q r → (regName q ≡ regName r → ⊥) → regName q ∉N lcOverlaps cfg (regName r)
  apartFlat flat q r ne =
    subst (λ l → memberN (regName q) l ≡ False) (sym (flat (regName r))) (apartB (regName q) (regName r) ne (regName q == regName r) refl)

  assign-flat : (∀ n → lcOverlaps cfg n ≡ n ∷ []) → ∀ σ σc r e v cs → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r
              → wBits (regW r) ≡ vw (regName r) → ∀ cw → tbits (vty (regName r)) ≡ + cw → IMeaning.eval (mach F σ) e ≡ just v
              → prSet c (+ cw) (regName r) e ≡ HM.Just cs
              → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  assign-flat flat σ σc r e v cs h H hf ok fr okr cw tv ev hp =
    assign-ok σ σc r e v cs h H hf ok fr okr (λ q _ ne → apartFlat flat q r ne) cw tv ev hp

  -- A control register set by its setter (`f(v);`, prSetter): as an
  -- assignment to its variable (the setter's meaning, trusted).
  setterB : ∀ σ σc r f e v → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r → wBits (regW r) ≡ vw (regName r)
          → (∀ q → wBits (regW q) ≡ vw (regName q) → (regName q ≡ regName r → ⊥) → regName q ∉N lcOverlaps cfg (regName r))
          → ∀ cw → tbits (vty (regName r)) ≡ + cw → IMeaning.eval (mach F σ) e ≡ just v
          → ∀ p ce → prE c e ≡ HM.Just p → setVal (+ suc j) (+ cw) (wBits (regW r)) p ≡ HM.Just ce
          → Σ CSt (λ σc′ → ExecS σc (SSetter (regName r) f ce) σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  setterB σ σc r f e v h H hf ok fr okr apart cw tv ev p ce hp hs =
    let sv = SetOk.setVal-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                             (memOf σ σc (hmem H)) syms ixs fl hf ixb h v p ce cw (vty (regName r)) ev hp tv hs
    in setVar (regName r) (cast (vty (regName r)) (tyC σc ce) (proj₁ sv)) σc
     , xSetter (proj₁ (proj₂ sv))
     , holds (λ q okq → hvarB σ σc r v (cast (vty (regName r)) (tyC σc ce) (proj₁ sv)) H ok fr okr (range (mach F σ) h ev) apart
                                (proj₂ (proj₂ sv)) q okq (regName q == regName r) refl)
             (hmem H)

  setter-flat : (∀ n → lcOverlaps cfg n ≡ n ∷ []) → ∀ σ σc r f e v cs → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r
              → wBits (regW r) ≡ vw (regName r) → ∀ cw → tbits (vty (regName r)) ≡ + cw → IMeaning.eval (mach F σ) e ≡ just v
              → prSetter c (+ cw) (regName r) f e ≡ HM.Just cs
              → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  setter-flat flat σ σc r f e v cs h H hf ok fr okr cw tv ev hp =
    let (p , ep , hp2) = hbind (prE c e) _ hp
        (ce , es , hp3) = hbind (setVal (+ suc j) (+ cw) (wBits (widthOf e)) p) _ hp2
        es′ = subst (λ w → setVal (+ suc j) (+ cw) (wBits w) p ≡ HM.Just ce) (widthOf-sound h) es
    in subst (λ s → Σ CSt (λ σc′ → ExecS σc s σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)) (hjust hp3)
             (setterB σ σc r f e v h H hf ok fr okr (λ q _ ne → apartFlat flat q r ne) cw tv ev p ce ep es′)

  -- A variable declared a pointer given an address (`v = p;`, prSetP):
  -- PrintE's pointer form's value is the address (prP-ok).
  setP-flat : (∀ n → lcOverlaps cfg n ≡ n ∷ []) → ∀ σ σc r e v cs → e ∶ regW r → Holds σ σc → Flts σ σc → ROk (regs σ) → Fits r
            → wBits (regW r) ≡ vw (regName r) → IMeaning.eval (mach F σ) e ≡ just v
            → prSetP c (regName r) e ≡ HM.Just cs
            → Σ CSt (λ σc′ → ExecS σc cs σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)
  setP-flat flat σ σc r e v cs h H hf ok fr okr ev hp =
    let (pq , ep , hp2) = hbind (prP c (regName r) e) _ hp
        xp = Top.prP-ok (mach F σ) j (envOf σc) sg sy isPtr sa sas si sis same elm pty vw j6 j31 (hvar H)
                        (memOf σ σc (hmem H)) syms ixs fl hf ixb (regName r) h v pq ev ep
    in subst (λ s → Σ CSt (λ σc′ → ExecS σc s σc′ ⊗ Holds (st (write r v (regs σ)) (bytes σ)) σc′)) (hjust hp2)
             (setVar (regName r) v σc
             , xSetP xp
             , holds (λ q okq → hvarB σ σc r v v H ok fr okr (range (mach F σ) h ev) (λ q′ _ ne → apartFlat flat q′ r ne)
                                      refl q okq (regName q == regName r) refl)
                     (hmem H))
