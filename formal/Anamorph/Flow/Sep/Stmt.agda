-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- One statement separated (plan 0.16, section 3): the syncs Sep.stmtS puts
-- before it run, the statement read through the views runs as the machine's
-- did, with the same events, and the relation holds after, with the holders
-- Sep.afterStmt gives.
module Anamorph.Flow.Sep.Stmt where

open import Haskell.Prelude using (Bool; True; False; String; any; map; fst; snd)
import           Haskell.Prelude as HP
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_; foldl to foldlˡ)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst; subst₂)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word using (mod2)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Assign; Store; Call; Ret; Goto; IfGoto; Switch; Intrinsic; Comment; Todo;
                                    Conv; Std; Own; Arg; MkArg; argReg; argVal; Res; resVar; resReg; stmtExprs)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Range using (widthOf-sound; bind-just; range)
open import Anamorph.IR.Simplify.Typing using (simplifyT-t)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Read using (module Reads)
open import Anamorph.Flow.Sep.Step using (module Merges; in-mapH)
open import Anamorph.Flow.Sep.Assign using (module Assigns)
open import Anamorph.Flow.Sep.Call using (module Calls)
open import Anamorph.Flow.Sep.Sync using (module Syncs; delsR-in)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Prop using (substWith; regsOf; mapStmtE)
open import Anamorph.Flow.Prop.Block using (foldl-same)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; subst-t)
open import Anamorph.Prim.Names.Laws using (if-T; if-F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

rin : ∀ {q rs} → q ∈R rs → In q rs
rin here      = in-here
rin (there t) = in-there (rin t)

-- What a statement asks, of the register model alone.
module StmtOKs (sc : SepCfg) (F : Floats) {cfgO cfgF : LiveCfg} {RFo : RegFile cfgO} {RFf : RegFile cfgF} (M : SepModel sc F cfgO cfgF RFo RFf) where
  open Reads sc F M using (WOK)

  -- What a statement asks: its expressions typed, the registers it reads
  -- and writes of their view's width, and the results of a call among what
  -- its convention clobbers (Sep.afterStmt writes them after the clobbers;
  -- callClobbers does not list them, so this is a premise on the input).

  record EOK (e : Expr) : Set where
    field
      e-w  : W
      e-t  : e ∶ e-w
      e-wk : ∀ q → q ∈R regsOf e → WOK q
  open EOK public

  StmtOK : Stmt → Set
  StmtOK (Assign r e)       = (e ∶ regW r) × (∀ q → q ∈R regsOf e → WOK q) × WOK r
  StmtOK (Store a e)        = EOK a × EOK e
  StmtOK (Call t c args rs) = EOK t × (∀ e → In e (map argVal args) → EOK e)
                            × (∀ x → In x rs → WOK (resVar x) × (WOK (resReg x) × K sc c (regName (resReg x)) ≡ True))
  StmtOK Ret                = ⊤
  StmtOK (Goto _)           = ⊤
  StmtOK (IfGoto _ _)       = ⊤
  StmtOK (Switch _ _)       = ⊤
  StmtOK (Intrinsic _)      = ⊤
  StmtOK (Comment _)        = ⊤
  StmtOK (Todo _ _)         = ⊤

module SepStmts (sc : SepCfg) (F : Floats) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Reads sc F (SepWorld.model SW) using (E; CA; WOK; w-part; w-whole; WholeOK; readsIn-v; fvOf; fv-t)
  open StmtOKs sc F (SepWorld.model SW) public
  open Merges sc F SW using (exec-++; SyncOK; s-τ; s-ex; s-rel; sync-ok; sync-whole; in-cmap)
  module RO = Run cfgO F RFo Wo
  module RF = Run cfgF F RFf Wf
  open Assigns sc F SW using (asg-rel)
  open Calls sc F SW using (call-rel; res-all)
  open Syncs sc F SW using (AllOK; a-τ; a-ex; a-rel; a-full; sync-all; vin)

  mi : MachineI
  mi = scMachine sc

  -- -------------------------------------------------------------------------
  -- Reading through the views keeps the width

  rt-by : ∀ σ h e {w} → e ∶ w → (b : Bool) → any (λ q → stale VS h (regName q)) (regsOf e) ≡ b → readsIn mi VS h e ∶ w
  rt-by σ h e {w} te True  eb =
    subst (_∶ w) (sym (if-T eb))
      (simplifyT-t (mach F σ) mi (CA σ) (substWith (viewFor mi VS h) e) (subst-t (viewFor mi VS h) e te (λ q _ → fv-t σ h q (fvOf h q))))
  rt-by σ h e {w} te False eb = subst (_∶ w) (sym (if-F eb)) te

  readsIn-t : ∀ σ h e {w} → e ∶ w → readsIn mi VS h e ∶ w
  readsIn-t σ h e te = rt-by σ h e te (any (λ q → stale VS h (regName q)) (regsOf e)) refl

  -- -------------------------------------------------------------------------
  -- After the syncs

  record Pre (σ τ : St) (es : List Expr) (P : List Stmt HT.× Held) : Set where
    field
      p-τ   : St
      p-ex  : RF.Exec τ (fst P) p-τ []
      p-rel : SRel (snd P) σ p-τ
      p-wh  : ∀ e → In e es → ∀ q → q ∈R regsOf e → WholeOK (snd P) q
  open Pre public

  pre-for : ∀ {h σ τ} → SRel h σ τ → ∀ es → Pre σ τ es (syncFor mi VS h es)
  pre-for {h} R es = record
    { p-τ   = s-τ (sync-ok R es)
    ; p-ex  = s-ex (sync-ok R es)
    ; p-rel = s-rel (sync-ok R es)
    ; p-wh  = λ e te q tq {u} lw →
        sync-whole R es (regName q) (in-cmap (λ e′ → map regName (regsOf e′)) es te (in-mapH regName (regsOf e) (rin tq))) u lw }

  all-np : ∀ h {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isPart (heldAt (snd (syncAll mi VS h)) (regName p)) ≡ False
  all-np h {u} {o} {p} iu t =
    cong isPart (delsR-in (HP.concatMap partNames VS) _ (regName p)
      (in-cmap partNames VS (vin iu) (in-mapH (λ op → regName (HT.snd op)) (vParts u) t)))

  pre-all : ∀ {h σ τ} → SRel h σ τ → ∀ es → Pre σ τ es (syncAll mi VS h)
  pre-all {h} R es = record
    { p-τ   = a-τ (sync-all R)
    ; p-ex  = a-ex (sync-all R)
    ; p-rel = a-rel (sync-all R)
    ; p-wh  = λ e te q tq {u} lw {o} {p} t → all-np h (proj₁ (lookupWhole-in VS (regName q) lw)) t }

  -- -------------------------------------------------------------------------
  -- The step

  record StOK (σ′ τ : St) (q : List Stmt HT.× Held) (ev : List Event) : Set where
    field
      t-τ   : St
      t-ex  : RF.Exec τ (fst q) t-τ ev
      t-rel : SRel (snd q) σ′ t-τ
  open StOK public

  fin-ex : ∀ {τ τs τ′ ss s′ ev} → RF.Exec τ ss τs [] → RF.Exec1 τs s′ τ′ ev → RF.Exec τ (ss HP.++ (s′ ∷ [])) τ′ ev
  fin-ex {τ} {τ′ = τ′} {ss} {s′} {ev} ex x = subst (RF.Exec τ (ss HP.++ (s′ ∷ [])) τ′) (++-identityʳ ev) (exec-++ ex (RF.xCons x RF.xNil))

  -- The arguments, read through the views, have the machine's values.
  rdArg : Held → Arg → Arg
  rdArg h a = MkArg (argReg a) (readsIn mi VS h (argVal a))

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) where

    rd-v : ∀ e {y} → EOK e → (∀ q → q ∈R regsOf e → WholeOK h q) → E σ e ≡ just y → E τ (readsIn mi VS h e) ≡ just y
    rd-v e ok wh ev = readsIn-v R e (e-t ok) (e-wk ok) wh ev

    mutual
      args-v : ∀ (xs : List Arg) {avs} → (∀ e → In e (map argVal xs) → EOK e) → (∀ e → In e (map argVal xs) → ∀ q → q ∈R regsOf e → WholeOK h q)
             → RO.evalAll σ (map argVal xs) ≡ just avs → RF.evalAll τ (map argVal (map (rdArg h) xs)) ≡ just avs
      args-v []       ok wh ev = ev
      args-v (x ∷ xs) ok wh ev = args-c x xs ok wh (bind-just (RO.evalS σ (argVal x)) _ ev)

      args-c : ∀ (x : Arg) (xs : List Arg) {avs} → (∀ e → In e (map argVal (x ∷ xs)) → EOK e)
             → (∀ e → In e (map argVal (x ∷ xs)) → ∀ q → q ∈R regsOf e → WholeOK h q)
             → ∃[ v ] (RO.evalS σ (argVal x) ≡ just v × (RO.evalAll σ (map argVal xs) >>= λ vs → just (v ∷ vs)) ≡ just avs)
             → RF.evalAll τ (map argVal (map (rdArg h) (x ∷ xs))) ≡ just avs
      args-c x xs ok wh (v , hv , h2) = args-d x xs ok wh v hv (bind-just (RO.evalAll σ (map argVal xs)) _ h2)

      args-d : ∀ (x : Arg) (xs : List Arg) {avs} → (∀ e → In e (map argVal (x ∷ xs)) → EOK e)
             → (∀ e → In e (map argVal (x ∷ xs)) → ∀ q → q ∈R regsOf e → WholeOK h q)
             → (v : ℕ) → RO.evalS σ (argVal x) ≡ just v
             → ∃[ vs ] (RO.evalAll σ (map argVal xs) ≡ just vs × just (v ∷ vs) ≡ just avs)
             → RF.evalAll τ (map argVal (map (rdArg h) (x ∷ xs))) ≡ just avs
      args-d x xs ok wh v hv (vs , hvs , h3) =
        trans (cong₂ (λ p q → p >>= λ v′ → q >>= λ vs′ → just (v′ ∷ vs′))
                     (rd-v (argVal x) (ok (argVal x) in-here) (wh (argVal x) in-here) hv)
                     (args-v xs (λ e t → ok e (in-there t)) (λ e t → wh e (in-there t)) hvs))
              h3

  -- An assignment.
  st-assign : ∀ {h σ τ r e v} → SRel h σ τ → StmtOK (Assign r e) → RO.evalS σ e ≡ just v → RegFile.Fits RFo r
            → (P : Pre σ τ (e ∷ []) (syncFor mi VS h (e ∷ [])))
            → StOK (RO.setReg r v σ) τ (stmtS sc VS h (Assign r e)) []
  st-assign {h} {σ} {τ} {r} {e} {v} R (te , wk , wkr) ev fo P = record
    { t-τ   = RF.setReg r v (p-τ P)
    ; t-ex  = fin-ex (p-ex P) (RF.xAssign (readsIn-v (p-rel P) e te wk (p-wh P e in-here) ev) (f-fit r fo))
    ; t-rel = asg-rel (p-rel P) r v (range (mach F σ) te ev) wkr fo }

  wq : ∀ σ h e {w} → e ∶ w → widthOf (readsIn mi VS h e) ≡ widthOf e
  wq σ h e te = trans (widthOf-sound (readsIn-t σ h e te)) (sym (widthOf-sound te))

  -- A store.
  st-store : ∀ {h σ τ a e x v} → SRel h σ τ → StmtOK (Store a e) → RO.evalS σ a ≡ just x → RO.evalS σ e ≡ just v
           → (P : Pre σ τ (a ∷ e ∷ []) (syncFor mi VS h (a ∷ e ∷ [])))
           → StOK (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) τ (stmtS sc VS h (Store a e)) []
  st-store {h} {σ} {τ} {a} {e} {x} {v} R (oka , oke) ea ee P = record
    { t-τ   = st (regs (p-τ P)) (storeAt (bits (widthOf (readsIn mi VS (snd (syncFor mi VS h (a ∷ e ∷ []))) e))) x v (bytes (p-τ P)))
    ; t-ex  = fin-ex (p-ex P) (RF.xStore (rd-v (p-rel P) a oka (p-wh P a in-here) ea) (rd-v (p-rel P) e oke (p-wh P e (in-there in-here)) ee))
    ; t-rel = record
        { r-mem   = λ m → trans (storeAt-same (bytes σ) (bytes (p-τ P)) (r-mem (p-rel P)) (bits (widthOf e)) x v m)
                                (cong (λ w → storeAt (bits w) x v (bytes (p-τ P)) m) (sym (wq (p-τ P) (snd (syncFor mi VS h (a ∷ e ∷ []))) e (e-t oke))))
        ; r-oth   = r-oth (p-rel P)
        ; r-part  = r-part (p-rel P)
        ; r-whole = r-whole (p-rel P)
        ; r-rest  = r-rest (p-rel P)
        ; r-okO   = r-okO (p-rel P)
        ; r-okF   = r-okF (p-rel P) } }

  exec-cut-h : ∀ {σ σ′ a b e e′} → RF.Exec σ a σ′ e → RF.ExecCut σ′ b e′ → RF.ExecCut σ (a HP.++ b) (e ++ˡ e′)
  exec-cut-h RF.xNil ys = ys
  exec-cut-h {σ} {σ′} {s ∷ a} {b} {e′ = e″} (RF.xCons {e = e₁} {e′ = e₂} x xs) ys =
    subst (RF.ExecCut σ (s ∷ (a HP.++ b))) (sym (++-assoc e₁ e₂ e″)) (RF.cThere x (exec-cut-h xs ys))

  cut-h : ∀ {σ a b e} → RF.ExecCut σ a e → RF.ExecCut σ (a HP.++ b) e
  cut-h (RF.cHere k)     = RF.cHere k
  cut-h (RF.cThere x xs) = RF.cThere x (cut-h xs)

  -- Reading the arguments through the views keeps where each goes.
  rdArg-regs : ∀ h (args : List Arg) → map argReg (map (rdArg h) args) ≡ map argReg args
  rdArg-regs h []       = refl
  rdArg-regs h (a ∷ as) = cong (argReg a ∷_) (rdArg-regs h as)

  -- A result's register, read at its width: alike after a callee both
  -- worlds give alike, of a register the call changes (by the view it
  -- is: a whole, a part, or none).
  part-same : ∀ {c σc τc} → SepGives sc c σc τc → ∀ (q : Reg) → K sc c (regName q) ≡ True → ∀ {u x0 p0}
            → u ∈V VS → In (x0 HT., p0) (vParts u) → regName p0 ≡ regName q → regW q ≡ regW p0 → ∃[ o0 ] (x0 ≡ + o0)
            → mod2 (bits (regW q)) (regs σc (regName q)) ≡ mod2 (bits (regW q)) (regs τc (regName q))
  part-same {σc = σc} {τc} G q kq {p0 = p0} iu t0 nm we (o0 , refl) =
    subst₂ (λ (w : W) (n : String) → mod2 (bits w) (regs σc n) ≡ mod2 (bits w) (regs τc n)) (sym we) nm
      (sp-part G iu t0 (subst (λ z → K sc _ z ≡ True) (sym nm) kq))

  reg-same-by : ∀ {c σc τc} → SepGives sc c σc τc → ∀ (q : Reg) → WOK q → K sc c (regName q) ≡ True
              → ∀ mw → lookupWhole VS (regName q) ≡ mw → ∀ mp → lookupPart VS (regName q) ≡ mp
              → mod2 (bits (regW q)) (regs σc (regName q)) ≡ mod2 (bits (regW q)) (regs τc (regName q))
  reg-same-by {σc = σc} {τc} G q wk kq (HM.Just u) ew mp ep =
    subst₂ (λ (w : W) (n : String) → mod2 (bits w) (regs σc n) ≡ mod2 (bits w) (regs τc n)) (sym (w-whole wk ew)) (proj₂ (lookupWhole-in VS (regName q) ew))
      (sp-whole G (proj₁ (lookupWhole-in VS (regName q) ew)) (subst (λ z → K sc _ z ≡ True) (sym (proj₂ (lookupWhole-in VS (regName q) ew))) kq))
  reg-same-by G q wk kq HM.Nothing ew (HM.Just (u HT., (x0 HT., p0))) ep =
    part-same G q kq (proj₁ (lookupPart-in VS (regName q) ep)) (proj₁ (proj₂ (lookupPart-in VS (regName q) ep)))
      (proj₂ (proj₂ (lookupPart-in VS (regName q) ep))) (w-part wk ep)
      (off-nat sc (proj₁ (lookupPart-in VS (regName q) ep)) (proj₁ (proj₂ (lookupPart-in VS (regName q) ep))))
  reg-same-by G q wk kq HM.Nothing ew HM.Nothing ep = cong (mod2 (bits (regW q))) (sp-give G (regName q) (ew , ep) kq)

  ResOKs : Conv → List Res → Set
  ResOKs c rs = ∀ x → In x rs → WOK (resVar x) × (WOK (resReg x) × K sc c (regName (resReg x)) ≡ True)

  -- The results set, in both worlds the same values: each a write of
  -- both (Assigns.asg-rel).
  res-sets : ∀ {c σc τc} → SepGives sc c σc τc → ∀ {h} (rs : List Res) (σ τ : St) → SRel h σ τ → ResOKs c rs
           → (∀ y → In y rs → RegFile.Fits RFo (resVar y))
           → SRel (foldlˡ (wrote VS) h (map (λ x → regName (resVar x)) rs)) (RO.putRes σc rs σ) (RF.putRes τc rs τ)
  res-sets G []       σ τ R ok F = R
  res-sets {c} {σc} {τc} G (x ∷ xs) σ τ R ok F =
    res-sets G xs _ _
      (subst (λ v → SRel (wrote VS _ (regName (resVar x))) (RO.setReg (resVar x) (RO.resVal σc x) σ) (RF.setReg (resVar x) v τ))
             (cong (λ (z : ℕ) → mod2 (bits (regW (resVar x))) (+ z))
                   (reg-same-by G (resReg x) (proj₁ (proj₂ (ok x in-here))) (proj₂ (proj₂ (ok x in-here))) _ refl _ refl))
             (asg-rel R (resVar x) (RO.resVal σc x) (mod2-< (bits (regW (resVar x))) (+ mod2 (bits (regW (resReg x))) (regs σc (regName (resReg x))))) (proj₁ (ok x in-here)) (F x in-here)))
      (λ y i → ok y (in-there i)) (λ y i → F y (in-there i))

  -- A call: the relation after the clobbers (Calls.call-rel), then after
  -- the results, set alike in both (res-sets).
  st-call2 : ∀ {h σ τ t c args rs tv avs σ′ ev} → SRel h σ τ → StmtOK (Call t c args rs)
           → RO.evalS σ t ≡ just tv → RO.evalAll σ (map argVal args) ≡ just avs → done Wo tv (map argReg args) avs c σ σ′ ev
           → (∀ y → In y rs → RegFile.Fits RFo (resVar y))
           → (P : Pre σ τ (t ∷ map argVal args) (syncsOf mi VS h (Call t c args rs)))
           → Σ St (λ τ′ → done Wf tv (map argReg args) avs c (p-τ P) τ′ ev × SepGives sc c σ′ τ′)
           → StOK (RO.afterCall rs σ′) τ (stmtS sc VS h (Call t c args rs)) ev
  st-call2 {h} {σ} {τ} {t} {c} {args} {rs} {tv} {avs} {σ′} {ev} R (okt , oka , okr) et ea d F P (τ′ , dF , G) = record
    { t-τ   = RF.afterCall rs τ′
    ; t-ex  = fin-ex (p-ex P) (RF.xCall (rd-v (p-rel P) t okt (p-wh P t in-here) et)
                                        (args-v (p-rel P) args oka (λ e te → p-wh P e (in-there te)) ea)
                                        (subst (λ z → done Wf tv z avs c (p-τ P) τ′ ev)
                                               (sym (rdArg-regs (snd (syncsOf mi VS h (Call t c args rs))) args)) dF)
                                        (λ y i → f-fit (resVar y) (F y i)))
    ; t-rel = subst (λ z → SRel z (RO.afterCall rs σ′) (RF.afterCall rs τ′))
                (sym (foldl-same (wrote VS) (clobbered VS (scClobbers sc c) (snd (syncsOf mi VS h (Call t c args rs))))
                                 (map (λ x → regName (resVar x)) rs)))
                (res-sets G rs σ′ τ′ (call-rel (p-rel P) d dF G) okr F) }

  st-call : ∀ {h σ τ t c args rs tv avs σ′ ev} → SRel h σ τ → StmtOK (Call t c args rs)
          → RO.evalS σ t ≡ just tv → RO.evalAll σ (map argVal args) ≡ just avs → done Wo tv (map argReg args) avs c σ σ′ ev
          → (∀ y → In y rs → RegFile.Fits RFo (resVar y))
          → (P : Pre σ τ (t ∷ map argVal args) (syncsOf mi VS h (Call t c args rs))) → Sees sc callNames c σ (p-τ P)
          → StOK (RO.afterCall rs σ′) τ (stmtS sc VS h (Call t c args rs)) ev
  st-call R ok et ea d F P sees = st-call2 R ok et ea d F P (c-step sees (r-okF (p-rel P)) d)

  -- A call cut inside: what Sep.stmtS gives for it is cut alike.
  record CutOK (τ : St) (q : List Stmt HT.× Held) (ev : List Event) : Set where
    field
      c-ex : RF.ExecCut τ (fst q) ev
  open CutOK public

  st-cut : ∀ {h σ τ t c args rs tv avs ev} → SRel h σ τ → StmtOK (Call t c args rs)
         → RO.evalS σ t ≡ just tv → RO.evalAll σ (map argVal args) ≡ just avs → cut Wo tv (map argReg args) avs c σ ev
         → (P : Pre σ τ (t ∷ map argVal args) (syncsOf mi VS h (Call t c args rs))) → Sees sc callNames c σ (p-τ P)
         → CutOK τ (stmtS sc VS h (Call t c args rs)) ev
  st-cut {h} {σ} {τ} {t} {c} {args} {rs} {tv} {avs} {ev} R (okt , oka , okr) et ea k P sees = record
    { c-ex = exec-cut-h (p-ex P)
               (RF.cHere (RF.xCallCut (rd-v (p-rel P) t okt (p-wh P t in-here) et)
                                      (args-v (p-rel P) args oka (λ e te → p-wh P e (in-there te)) ea)
                                      (subst (λ z → cut Wf tv z avs c (p-τ P) ev)
                                             (sym (rdArg-regs (snd (syncsOf mi VS h (Call t c args rs))) args)) (c-cut sees (r-okF (p-rel P)) k)))) }

  -- A comment or an intrinsic: nothing runs, nothing changes.
  st-nop : ∀ {h σ τ s} → SRel h σ τ → (P : Pre σ τ [] (syncFor mi VS h [])) → RF.Exec1 (p-τ P) s (p-τ P) []
         → StOK σ τ (fst (syncFor mi VS h []) HP.++ (s ∷ []) HT., snd (syncFor mi VS h [])) []
  st-nop R P x = record { t-τ = p-τ P ; t-ex = fin-ex (p-ex P) x ; t-rel = p-rel P }

  -- What every call reads as it is: the same in both (no view's).
  call-eq : ∀ {h σ τ} → SRel h σ τ → ∀ n → In n callNames → regs σ n ≡ regs τ n
  call-eq R n i = r-oth R n (proj₁ (call-nv n i)) (proj₂ (call-nv n i))

  -- One statement: as the machine runs it, so runs what Sep.stmtS gives
  -- for it, with the same events, and the relation holds after.
  stmt-ok : ∀ {h σ τ s σ′ ev} → SRel h σ τ → StmtOK s → RO.Exec1 σ s σ′ ev → StOK σ′ τ (stmtS sc VS h s) ev
  stmt-ok R ok (RO.xAssign {e = e} ev fo) = st-assign R ok ev fo (pre-for R (e ∷ []))
  stmt-ok R ok (RO.xStore {a = a} {e = e} ea ee) = st-store R ok ea ee (pre-for R (a ∷ e ∷ []))
  stmt-ok R ok (RO.xCall {t = t} {c = Std ks} {args = args} et ea d F) =
    st-call R ok et ea d F (pre-for R (t ∷ map argVal args)) (r-mem (p-rel (pre-for R (t ∷ map argVal args))) , call-eq (p-rel (pre-for R (t ∷ map argVal args))) , λ ())
  stmt-ok R ok (RO.xCall {t = t} {c = Own ks} {args = args} et ea d F) =
    st-call R ok et ea d F (pre-all R (t ∷ map argVal args)) (r-mem (p-rel (pre-all R (t ∷ map argVal args))) , call-eq (p-rel (pre-all R (t ∷ map argVal args))) , λ _ → a-full (sync-all R))
  stmt-ok R ok RO.xComment   = st-nop R (pre-for R []) RF.xComment
  stmt-ok R ok RO.xIntrinsic = st-nop R (pre-for R []) RF.xIntrinsic

  -- One statement cut inside a call: what Sep.stmtS gives for it is cut alike.
  stmt-cut : ∀ {h σ τ s ev} → SRel h σ τ → StmtOK s → RO.Cut1 σ s ev → CutOK τ (stmtS sc VS h s) ev
  stmt-cut R ok (RO.xCallCut {t = t} {c = Std ks} {args = args} et ea k) =
    st-cut R ok et ea k (pre-for R (t ∷ map argVal args)) (r-mem (p-rel (pre-for R (t ∷ map argVal args))) , call-eq (p-rel (pre-for R (t ∷ map argVal args))) , λ ())
  stmt-cut R ok (RO.xCallCut {t = t} {c = Own ks} {args = args} et ea k) =
    st-cut R ok et ea k (pre-all R (t ∷ map argVal args)) (r-mem (p-rel (pre-all R (t ∷ map argVal args))) , call-eq (p-rel (pre-all R (t ∷ map argVal args))) , λ _ → a-full (sync-all R))
