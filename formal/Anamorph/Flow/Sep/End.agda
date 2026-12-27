-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- A block's end separated (plan 0.16, section 3): Sep.endSync merges the
-- views a successor expects whole and copies the parts a successor expects
-- in their own variable. After it the relation holds with what the end
-- reads by (the holders after the body) and with what each successor
-- starts from, whatever those are: no fixpoint is needed.
module Anamorph.Flow.Sep.End where

open import Haskell.Prelude using (Bool; True; False; not; _&&_; _||_; _==_; String; any; map; filter; concatMap; fst; snd)
import           Haskell.Prelude as HP
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (foldl to foldlˡ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Assign)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Read using (whole-part)
open import Anamorph.Flow.Sep.Step using (module Merges; in-mapH)
open import Anamorph.Flow.Sep.Sync using (module Syncs; dels; dels-either; dels-in)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Prop.Block using (foldl-same)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Prim.Names.Laws using (eqS; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- Booleans and holders

and-T₁ : ∀ a b → (a && b) ≡ True → a ≡ True
and-T₁ True b e = refl

andT-F : ∀ a → (a && True) ≡ False → a ≡ False
andT-F False e = refl

not-F : ∀ a → not a ≡ False → a ≡ True
not-F True e = refl

part-is : ∀ x → isPart x ≡ True → x ≡ InPart
part-is InPart e = refl

whole-is : ∀ x → isWhole x ≡ True → x ≡ InWhole
whole-is InWhole e = refl

or-F₁ : ∀ a b → (a || b) ≡ False → a ≡ False
or-F₁ False b e = refl

or-F₂ : ∀ a b → (a || b) ≡ False → b ≡ False
or-F₂ False b e = e

anyF-in : ∀ {A : Set} (P : A → Bool) (xs : List A) {x} → any P xs ≡ False → In x xs → P x ≡ False
anyF-in P (y ∷ xs) e in-here      = or-F₁ (P y) (any P xs) e
anyF-in P (y ∷ xs) e (in-there t) = anyF-in P xs (or-F₂ (P y) (any P xs) e) t

-- In a filter: in the list, and picked.
mutual
  filter-inv : ∀ {A : Set} (P : A → Bool) xs {x} → In x (filter P xs) → In x xs × P x ≡ True
  filter-inv P (y ∷ xs) t = fv-by P y xs (P y) refl t

  fv-by : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → (b : Bool) → P y ≡ b → In x (filter P (y ∷ xs)) → In x (y ∷ xs) × P x ≡ True
  fv-by P y xs {x} True  eb t = fv-T P y xs eb (subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) eb t)
  fv-by P y xs {x} False eb t = fv-there P y xs (filter-inv P xs (subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) eb t))

  fv-T : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → P y ≡ True → In x (y ∷ filter P xs) → In x (y ∷ xs) × P x ≡ True
  fv-T P y xs eb in-here      = in-here , eb
  fv-T P y xs eb (in-there s) = fv-there P y xs (filter-inv P xs s)

  fv-there : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → In x xs × P x ≡ True → In x (y ∷ xs) × P x ≡ True
  fv-there P y xs (t , e) = in-there t , e

module Ends (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Merges sc F SW using (exec-++; SyncOK; s-τ; s-ex; s-rel; merges-ok; merges-np; merges-keep; in-cmap)
  open Syncs sc F SW using (CpOK; cp-τ; cp-ex; cp-R; mk; nm; module Copies; vin; vin-inv; in-filter; filter-in)
  module RF = Run cfgF F RFf Wf

  mi : MachineI
  mi = scMachine sc

  -- -------------------------------------------------------------------------
  -- Weaker holders: where one is not InBoth, the other the same

  wk-part : ∀ {h h′ n} → heldAt h n ≡ InBoth ⊎ heldAt h′ n ≡ heldAt h n → isWhole (heldAt h′ n) ≡ False → isWhole (heldAt h n) ≡ False
  wk-part (inj₁ e) nw = cong isWhole e
  wk-part (inj₂ e) nw = trans (cong isWhole (sym e)) nw

  wk-whole : ∀ {h h′ n} → heldAt h n ≡ InBoth ⊎ heldAt h′ n ≡ heldAt h n → isPart (heldAt h′ n) ≡ False → isPart (heldAt h n) ≡ False
  wk-whole (inj₁ e) np = cong isPart e
  wk-whole (inj₂ e) np = trans (cong isPart (sym e)) np

  weaken : ∀ {h h′ σ τ} → SRel h σ τ
         → (∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → heldAt h (regName p) ≡ InBoth ⊎ heldAt h′ (regName p) ≡ heldAt h (regName p))
         → SRel h′ σ τ
  weaken {h} {h′} R w = record
    { r-mem   = r-mem R
    ; r-oth   = r-oth R
    ; r-part  = λ {u} {o} {p} iu t nw → r-part R iu t (wk-part {h} {h′} {regName p} (w iu t) nw)
    ; r-whole = λ {u} {o} {p} iu t np → r-whole R iu t (wk-whole {h} {h′} {regName p} (w iu t) np)
    ; r-rest  = r-rest R
    ; r-okO   = r-okO R
    ; r-okF   = r-okF R }

  -- -------------------------------------------------------------------------
  -- Assignments to other names leave a name alone

  data Fr (n : String) : List Stmt → Set where
    fr-nil : Fr n []
    fr-asg : ∀ {r e ss} → ¬ (n ≡ regName r) → Fr n ss → Fr n (Assign r e ∷ ss)

  exec-frame : ∀ {n τ ss τ′ ev} → RF.Exec τ ss τ′ ev → Fr n ss → regs τ′ n ≡ regs τ n
  exec-frame RF.xNil fr-nil = refl
  exec-frame {n} {τ} (RF.xCons (RF.xAssign {r = r} {v = v} _ _) xs) (fr-asg ne fr) = trans (exec-frame xs fr) (f-frame r v (regs τ) n ne)

  fr-++ : ∀ {n a b} → Fr n a → Fr n b → Fr n (a HP.++ b)
  fr-++ fr-nil        fb = fb
  fr-++ (fr-asg ne f) fb = fr-asg ne (fr-++ f fb)

  fr-merges : ∀ n vs acc → Fr n (fst acc) → (∀ v → In v vs → ¬ (n ≡ wn v)) → Fr n (fst (foldlˡ (merge mi) acc vs))
  fr-merges n []       acc f nv = f
  fr-merges n (v ∷ vs) acc f nv = fr-merges n vs (merge mi acc v) (fr-++ f (fr-asg (nv v in-here) fr-nil)) (λ w t → nv w (in-there t))

  fr-map : ∀ n u ops → (∀ op → In op ops → ¬ (n ≡ nm op)) → Fr n (map (mk u) ops)
  fr-map n u []         nn = fr-nil
  fr-map n u (op ∷ ops) nn = fr-asg (nn op in-here) (fr-map n u ops (λ o t → nn o (in-there t)))

  fr-copies : ∀ (Q : ℤ HT.× Reg → Bool) n vs → (∀ v → In v vs → ∀ op → In op (filter Q (vParts v)) → ¬ (n ≡ nm op)) → Fr n (Copies.copies Q vs)
  fr-copies Q n []       nn = fr-nil
  fr-copies Q n (v ∷ vs) nn = fr-++ (fr-map n v (filter Q (vParts v)) (nn v in-here)) (fr-copies Q n vs (λ w t → nn w (in-there t)))

  -- -------------------------------------------------------------------------
  -- The end's syncs

  record EndOK (σ τb : St) (hb : Held) (nexts : List Held) (ss : List Stmt) : Set where
    field
      e-τ    : St
      e-ex   : RF.Exec τb ss e-τ []
      e-rel  : SRel hb σ e-τ
      e-next : ∀ n → In n nexts → SRel n σ e-τ
  open EndOK public

  module _ {hb : Held} {σ τb : St} (R : SRel hb σ τb) (nexts : List Held) where

    Lp : List View
    Lp = filter (liftFor nexts hb) VS

    q1 : List Stmt HT.× Held
    q1 = foldlˡ (merge mi) ([] HT., hb) Lp

    M1 : SyncOK σ τb q1
    M1 = merges-ok Lp ([] HT., hb) (λ u t → vin-inv (filter-in (liftFor nexts hb) VS t)) (record { s-τ = τb ; s-ex = RF.xNil ; s-rel = R })

    h1 : Held
    h1 = snd q1

    Qc : ℤ HT.× Reg → Bool
    Qc op = isWhole (heldAt h1 (nm op)) && any (λ hs → not (isWhole (heldAt hs (nm op)))) nexts

    C2 : CpOK σ (s-τ M1) (Copies.copies Qc VS) (dels (Copies.qnames Qc VS) h1)
    C2 = Copies.cp-views Qc VS (λ w → w) (s-rel M1) (λ op q → whole-part (heldAt h1 (nm op)) (and-T₁ _ _ q))

    hd : Held
    hd = dels (Copies.qnames Qc VS) h1

    -- a part the filter picks is InBoth after
    copied : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → Qc (+ o HT., p) ≡ True → heldAt hd (regName p) ≡ InBoth
    copied {u} {o} {p} iu t q =
      dels-in (Copies.qnames Qc VS) h1 (regName p)
        (in-cmap (λ v → map nm (filter Qc (vParts v))) VS (vin iu) (in-mapH nm (filter Qc (vParts u)) (in-filter Qc (vParts u) t q)))

    -- a part it does not pick: no copy writes it
    nc-uniq : ∀ {u v : View} {o o′ : ℕ} {p p′ : Reg} → u ≡ v × o ≡ o′ × p ≡ p′ → Qc (+ o HT., p) ≡ False → Qc (+ o′ HT., p′) ≡ True → HP.⊥
    nc-uniq (refl , refl , refl) f t = T≢F t f

    nc-nat : ∀ {u v o p} x p′ → u ∈V VS → v ∈V VS → In (+ o HT., p) (vParts u) → In (x HT., p′) (vParts v) → Qc (+ o HT., p) ≡ False
           → Qc (x HT., p′) ≡ True → ∃[ o′ ] (x ≡ + o′) → ¬ (regName p ≡ regName p′)
    nc-nat .(+ o′) p′ iu iv t t′ f q (o′ , refl) e = magic (nc-uniq (part-uniq iu iv t t′ e) f q)

    not-copied : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → Qc (+ o HT., p) ≡ False
               → ∀ v → In v VS → ∀ op → In op (filter Qc (vParts v)) → ¬ (regName p ≡ nm op)
    not-copied iu t f v tv (x HT., p′) top =
      nc-nat x p′ iu (vin-inv tv) t (proj₁ (filter-inv Qc (vParts v) top)) f (proj₂ (filter-inv Qc (vParts v) top))
        (off-nat sc (vin-inv tv) (proj₁ (filter-inv Qc (vParts v) top)))

    τe : St
    τe = cp-τ C2

    same-part : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → Qc (+ o HT., p) ≡ False → regs τe (regName p) ≡ regs τb (regName p)
    same-part {u} {o} {p} iu t f =
      trans (exec-frame (cp-ex C2) (fr-copies Qc (regName p) VS (not-copied iu t f)))
            (exec-frame (s-ex M1) (fr-merges (regName p) Lp ([] HT., hb) fr-nil
               (λ v tv → part-whole iu (vin-inv (filter-in (liftFor nexts hb) VS tv)) t)))

    ep-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isWhole (heldAt hb (regName p)) ≡ False → (b : Bool) → Qc (+ o HT., p) ≡ b
          → mod2 (bits (regW p)) (regs τe (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    ep-by iu t nw True  q = r-part (cp-R C2) iu t (cong isWhole (copied iu t q))
    ep-by {p = p} iu t nw False q = trans (cong (mod2 (bits (regW p))) (same-part iu t q)) (r-part R iu t nw)

    ew-np : ∀ {n} → heldAt hd n ≡ InBoth ⊎ heldAt hd n ≡ heldAt h1 n → isPart (heldAt hb n) ≡ False → isPart (heldAt hd n) ≡ False
    ew-np (inj₁ e) np = cong isPart e
    ew-np {n} (inj₂ e) np = trans (cong isPart e) (merges-keep Lp ([] HT., hb) n np)

    -- What the end reads by holds after the syncs.
    end-rel : SRel hb σ τe
    end-rel = record
      { r-mem   = r-mem (cp-R C2)
      ; r-oth   = r-oth (cp-R C2)
      ; r-part  = λ {u} {o} {p} iu t nw → ep-by iu t nw (Qc (+ o HT., p)) refl
      ; r-whole = λ {u} {o} {p} iu t np → r-whole (cp-R C2) iu t (ew-np {regName p} (dels-either (Copies.qnames Qc VS) h1 (regName p)) np)
      ; r-rest  = r-rest (cp-R C2)
      ; r-okO   = r-okO (cp-R C2)
      ; r-okF   = r-okF (cp-R C2) }

    -- What each successor starts from holds after the syncs.
    nx-part : ∀ {n u o p} → In n nexts → u ∈V VS → In (+ o HT., p) (vParts u) → heldAt h1 (regName p) ≡ InPart
            → (a : Bool) → liftFor nexts hb u ≡ a → (c : Bool) → isPart (heldAt hb (regName p)) ≡ c
            → heldAt n (regName p) ≡ InPart
    nx-part {u = u} tn iu t ep True  ea c ec = magic (T≢F (cong isPart ep) (merges-np Lp ([] HT., hb) u (in-filter (liftFor nexts hb) VS (vin iu) ea) t))
    nx-part {n} {u} {o} {p} tn iu t ep False ea True ec =
      part-is (heldAt n (regName p))
        (not-F _ (andT-F _ (subst (λ z → (not (isPart (heldAt n (regName p))) && z) ≡ False) ec
           (anyF-in (λ q → not (isPart (heldAt n q)) && isPart (heldAt hb q)) (partNames u)
              (anyF-in (λ hs → any (λ q → not (isPart (heldAt hs q)) && isPart (heldAt hb q)) (partNames u)) nexts ea tn)
              (in-mapH (λ op → regName (HT.snd op)) (vParts u) t)))))
    nx-part {p = p} tn iu t ep False ea False ec = magic (T≢F (cong isPart ep) (merges-keep Lp ([] HT., hb) (regName p) ec))

    nx-whole : ∀ {n u o p} → In n nexts → u ∈V VS → In (+ o HT., p) (vParts u) → heldAt h1 (regName p) ≡ InWhole
             → Qc (+ o HT., p) ≡ False → heldAt n (regName p) ≡ InWhole
    nx-whole {n} {u} {o} {p} tn iu t ew q =
      whole-is (heldAt n (regName p))
        (not-F _ (anyF-in (λ hs → not (isWhole (heldAt hs (regName p)))) nexts
                   (subst (λ z → (isWhole z && any (λ hs → not (isWhole (heldAt hs (regName p)))) nexts) ≡ False) ew q) tn))

    nx-by : ∀ {n u o p} → In n nexts → u ∈V VS → In (+ o HT., p) (vParts u)
          → heldAt hd (regName p) ≡ InBoth ⊎ heldAt hd (regName p) ≡ heldAt h1 (regName p)
          → (x : Holder) → heldAt h1 (regName p) ≡ x → (b : Bool) → Qc (+ o HT., p) ≡ b
          → heldAt hd (regName p) ≡ InBoth ⊎ heldAt n (regName p) ≡ heldAt hd (regName p)
    nx-by tn iu t (inj₁ e) x ex b q = inj₁ e
    nx-by tn iu t (inj₂ e) InBoth  ex b q = inj₁ (trans e ex)
    nx-by tn iu t (inj₂ e) InWhole ex True  q = inj₁ (copied iu t q)
    nx-by tn iu t (inj₂ e) InWhole ex False q = inj₂ (trans (nx-whole tn iu t ex q) (sym (trans e ex)))
    nx-by {n} {u} {o} {p} tn iu t (inj₂ e) InPart ex b q =
      inj₂ (trans (nx-part tn iu t ex (liftFor nexts hb u) refl (isPart (heldAt hb (regName p))) refl) (sym (trans e ex)))

    end-next : ∀ n → In n nexts → SRel n σ τe
    end-next n tn = weaken (cp-R C2) (λ {u} {o} {p} iu t →
      nx-by tn iu t (dels-either (Copies.qnames Qc VS) h1 (regName p)) (heldAt h1 (regName p)) refl (Qc (+ o HT., p)) refl)

    -- The end's syncs run and leave both.
    end-ok : EndOK σ τb hb nexts (endSync mi VS nexts (HP.foldl (merge mi) ([] HT., hb) Lp))
    end-ok = subst (λ z → EndOK σ τb hb nexts (endSync mi VS nexts z)) (sym (foldl-same (merge mi) ([] HT., hb) Lp)) (record
      { e-τ    = τe
      ; e-ex   = exec-++ (s-ex M1) (cp-ex C2)
      ; e-rel  = end-rel
      ; e-next = end-next })
