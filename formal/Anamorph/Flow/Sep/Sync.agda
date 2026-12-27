-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- Syncing every view (plan 0.16, section 3): before a call to the
-- function's own convention, which may read any register, Sep.syncAll
-- merges the newer parts into their wholes and copies the parts the wholes
-- hold back out; after it both worlds agree on every register.
module Anamorph.Flow.Sep.Sync where

open import Haskell.Prelude using (Bool; True; False; not; _==_; String; any; foldl; map; filter; concatMap; fst; snd)
import           Haskell.Prelude as HP
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (foldl to foldlˡ; _++_ to _++ˡ_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Assign; Conv)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Sep
open import Anamorph.Prim.Names using (deleteNM)
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Held
open import Anamorph.Flow.Sep.Read using (module Reads; whole-part)
open import Anamorph.Flow.Sep.Step using (module Merges; ne-F; in-mapH; in-mapH-inv)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Prop.Block using (foldl-same)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Bits using (bitAt)

-- Deleting names, one after another.
dels : List String → Held → Held
dels ns h = foldlˡ (λ k n → deleteNM n k) h ns

de-step : ∀ {ns h m n} → heldAt (dels ns (deleteNM m h)) n ≡ InBoth ⊎ heldAt (dels ns (deleteNM m h)) n ≡ heldAt (deleteNM m h) n
        → (b : Bool) → (n == m) ≡ b → heldAt (dels ns (deleteNM m h)) n ≡ InBoth ⊎ heldAt (dels ns (deleteNM m h)) n ≡ heldAt h n
de-step (inj₁ q) b e = inj₁ q
de-step {h = h} {m} {n} (inj₂ q) True  e = inj₁ (trans q (subst (λ z → heldAt (deleteNM m h) z ≡ InBoth) (sym (eqS n m e)) (held-del-same m h)))
de-step {h = h} {m} {n} (inj₂ q) False e = inj₂ (trans q (held-del-other n m h e))

dels-either : ∀ ns h n → heldAt (dels ns h) n ≡ InBoth ⊎ heldAt (dels ns h) n ≡ heldAt h n
dels-either []       h n = inj₂ refl
dels-either (m ∷ ns) h n = de-step {ns} {h} {m} {n} (dels-either ns (deleteNM m h) n) (n == m) refl

di-here : ∀ ns h n → heldAt (dels ns (deleteNM n h)) n ≡ InBoth ⊎ heldAt (dels ns (deleteNM n h)) n ≡ heldAt (deleteNM n h) n
        → heldAt (dels ns (deleteNM n h)) n ≡ InBoth
di-here ns h n (inj₁ q) = q
di-here ns h n (inj₂ q) = trans q (held-del-same n h)

-- A name deleted is InBoth after.
dels-in : ∀ ns h n → In n ns → heldAt (dels ns h) n ≡ InBoth
dels-in (n ∷ ns) h n in-here      = di-here ns h n (dels-either ns (deleteNM n h) n)
dels-in (m ∷ ns) h n (in-there t) = dels-in ns (deleteNM m h) n t

dels-++ : ∀ xs ys h → dels (xs HP.++ ys) h ≡ dels ys (dels xs h)
dels-++ []       ys h = refl
dels-++ (x ∷ xs) ys h = dels-++ xs ys (deleteNM x h)

-- A name deleted from the right, as Sep.syncAllWith does: InBoth after.
mutual
  delsR-in : ∀ ns h n → In n ns → heldAt (HP.foldr deleteNM h ns) n ≡ InBoth
  delsR-in (n ∷ ns) h n in-here      = held-del-same n (HP.foldr deleteNM h ns)
  delsR-in (m ∷ ns) h n (in-there t) = delsR-in-by ns h n m t (n == m) refl

  delsR-in-by : ∀ ns h n m → In n ns → (b : Bool) → (n == m) ≡ b → heldAt (deleteNM m (HP.foldr deleteNM h ns)) n ≡ InBoth
  delsR-in-by ns h n m t True  e = subst (λ z → heldAt (deleteNM m (HP.foldr deleteNM h ns)) z ≡ InBoth) (sym (eqS n m e)) (held-del-same m (HP.foldr deleteNM h ns))
  delsR-in-by ns h n m t False e = trans (held-del-other n m (HP.foldr deleteNM h ns) e) (delsR-in ns h n t)

module Syncs (sc : SepCfg) {cp : ℕ} (F : Floats cp) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F (SepWorld.model SW)
  open Reads sc F (SepWorld.model SW) using (narrow-v)
  open Merges sc F SW using (exec-++; SyncOK; s-τ; s-ex; s-rel; merges-ok; merges-np; merges-keep; in-cmap; any-F′)
  module RF = Run cfgF F RFf Wf

  -- No part newer than its whole, anywhere.
  AllNP : Held → Set
  AllNP h = ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isPart (heldAt h (regName p)) ≡ False

  np-del-by : ∀ h n q → isPart (heldAt h q) ≡ False → (b : Bool) → (q == n) ≡ b → isPart (heldAt (deleteNM n h) q) ≡ False
  np-del-by h n q np True  e = cong isPart (subst (λ z → heldAt (deleteNM n h) z ≡ InBoth) (sym (eqS q n e)) (held-del-same n h))
  np-del-by h n q np False e = trans (cong isPart (held-del-other q n h e)) np

  np-del : ∀ h n → AllNP h → AllNP (deleteNM n h)
  np-del h n a {u} {o} {p} iu t = np-del-by h n (regName p) (a iu t) (regName p == n) refl

  -- -------------------------------------------------------------------------
  -- One copy: a part the whole holds gets the whole's bits

  module _ {hc : Held} {σ τc : St} (R : SRel hc σ τc) {u : View} {o : ℕ} {p : Reg} (iu : u ∈V VS) (t : In (+ o HT., p) (vParts u))
           (np : isPart (heldAt hc (regName p)) ≡ False) where

    xv : ℕ
    xv = mod2 (bits (regW p)) (regs σ (regName p))

    τp : St
    τp = RF.setReg p xv τc

    cp-exec : RF.Exec1 τc (Assign p (narrow (scMachine sc) u (+ o) p)) τp []
    cp-exec = RF.xAssign (narrow-v R u o p p iu t refl refl np) (f-fit-p iu t)

    cp-fr : ∀ n → ¬ (n ≡ regName p) → regs τp n ≡ regs τc n
    cp-fr n ne = f-frame p xv (regs τc) n ne

    cp-same : ∀ {p′} → p′ ≡ p → mod2 (bits (regW p′)) (regs τp (regName p′)) ≡ mod2 (bits (regW p′)) (regs σ (regName p′))
    cp-same refl = RegFile.write-read RFf p xv (regs τc) (r-okF R) (f-fit-p iu t) (mod2-< (bits (regW p)) (regs σ (regName p)))

    cp-part-by : ∀ {u′ o′ p′} → u′ ∈V VS → In (+ o′ HT., p′) (vParts u′) → isWhole (heldAt (deleteNM (regName p) hc) (regName p′)) ≡ False
               → (b : Bool) → (regName p′ == regName p) ≡ b
               → mod2 (bits (regW p′)) (regs τp (regName p′)) ≡ mod2 (bits (regW p′)) (regs σ (regName p′))
    cp-part-by iu′ t′ nw True  b = cp-same (proj₂ (proj₂ (part-uniq iu′ iu t′ t (eqS _ _ b))))
    cp-part-by {p′ = p′} iu′ t′ nw False b =
      trans (cong (mod2 (bits (regW p′))) (cp-fr (regName p′) (ne-F _ _ b)))
            (r-part R iu′ t′ (trans (cong isWhole (sym (held-del-other (regName p′) (regName p) hc b))) nw))

    cp-np-by : ∀ {p′} → isPart (heldAt (deleteNM (regName p) hc) (regName p′)) ≡ False → (b : Bool) → (regName p′ == regName p) ≡ b
             → isPart (heldAt hc (regName p′)) ≡ False
    cp-np-by {p′} np′ True  b = subst (λ z → isPart (heldAt hc z) ≡ False) (sym (eqS _ _ b)) np
    cp-np-by {p′} np′ False b = trans (cong isPart (sym (held-del-other (regName p′) (regName p) hc b))) np′

    cp-wn : ∀ {u′} → u′ ∈V VS → ¬ (wn u′ ≡ regName p)
    cp-wn iu′ q = part-whole iu iu′ t (sym q)

    cp-rel : SRel (deleteNM (regName p) hc) σ τp
    cp-rel = record
      { r-mem   = r-mem R
      ; r-oth   = λ n nw np′ → trans (r-oth R n nw np′)
                     (sym (cp-fr n (λ q → magic (lookupPart-some VS iu t (subst (λ z → lookupPart VS z ≡ HM.Nothing) q np′)))))
      ; r-part  = λ {u′} {o′} {p′} iu′ t′ nw → cp-part-by iu′ t′ nw (regName p′ == regName p) refl
      ; r-whole = λ {u′} {o′} {p′} iu′ t′ np′ →
          trans (cong (λ z → slice o′ (bits (regW p′)) (mod2 (WW u′) z)) (cp-fr (wn u′) (cp-wn iu′)))
                (r-whole R iu′ t′ (cp-np-by {p′} np′ (regName p′ == regName p) refl))
      ; r-rest  = λ {u′} iu′ i lt f → trans (cong (λ z → bitAt (mod2 (WW u′) z) i) (cp-fr (wn u′) (cp-wn iu′))) (r-rest R iu′ i lt f)
      ; r-okO   = r-okO R
      ; r-okF   = RegFile.write-ok RFf p xv (regs τc) (r-okF R) }

  -- -------------------------------------------------------------------------
  -- The copies

  record CpOK (σ τc : St) (ss : List Stmt) (hd : Held) : Set where
    field
      cp-τ  : St
      cp-ex : RF.Exec τc ss cp-τ []
      cp-R  : SRel hd σ cp-τ
  open CpOK public

  mk : View → ℤ HT.× Reg → Stmt
  mk v op = Assign (HT.snd op) (narrow (scMachine sc) v (HT.fst op) (HT.snd op))

  nm : ℤ HT.× Reg → String
  nm op = regName (HT.snd op)

  isW : Held → ℤ HT.× Reg → Bool
  isW h op = isWhole (heldAt h (regName (HT.snd op)))

  cp-one-nat : ∀ {hc σ τc u} x p → u ∈V VS → In (x HT., p) (vParts u) → SRel hc σ τc → isPart (heldAt hc (regName p)) ≡ False → ∃[ o ] (x ≡ + o)
             → CpOK σ τc (mk u (x HT., p) ∷ []) (deleteNM (regName p) hc)
  cp-one-nat {hc} .(+ o) p iu t R np (o , refl) = record
    { cp-τ  = τp R iu t np
    ; cp-ex = RF.xCons (cp-exec R iu t np) RF.xNil
    ; cp-R  = cp-rel R iu t np }

  cp-one : ∀ {hc σ τc u} op → u ∈V VS → In op (vParts u) → SRel hc σ τc → isPart (heldAt hc (nm op)) ≡ False → CpOK σ τc (mk u op ∷ []) (deleteNM (nm op) hc)
  cp-one {u = u} (x HT., p) iu t R np = cp-one-nat {u = u} x p iu t R np (off-nat sc iu t)

  cp-then : ∀ {σ τc s ss h1 h2} → (C : CpOK σ τc (s ∷ []) h1) → ((D : CpOK σ τc (s ∷ []) h1) → CpOK σ (cp-τ D) ss h2) → CpOK σ τc (s ∷ ss) h2
  cp-then C k = record { cp-τ = cp-τ (k C) ; cp-ex = exec-++ (cp-ex C) (cp-ex (k C)) ; cp-R = cp-R (k C) }

  cp-cat : ∀ {σ τc xs ys hc} ns ms → (C : CpOK σ τc xs (dels ns hc)) → ((D : CpOK σ τc xs (dels ns hc)) → CpOK σ (cp-τ D) ys (dels ms (dels ns hc)))
         → CpOK σ τc (xs HP.++ ys) (dels (ns HP.++ ms) hc)
  cp-cat {σ} {hc = hc} ns ms C k = record
    { cp-τ  = cp-τ (k C)
    ; cp-ex = exec-++ (cp-ex C) (cp-ex (k C))
    ; cp-R  = subst (λ z → SRel z σ (cp-τ (k C))) (sym (dels-++ ns ms hc)) (cp-R (k C)) }

  -- The copies of the parts a filter picks, each held by its whole.
  module Copies (Q : ℤ HT.× Reg → Bool) where

    NPQ : Held → Set
    NPQ hc = ∀ op → Q op ≡ True → isPart (heldAt hc (nm op)) ≡ False

    npq-del : ∀ hc n → NPQ hc → NPQ (deleteNM n hc)
    npq-del hc n a op q = np-del-by hc n (nm op) (a op q) (nm op == n) refl

    npq-dels : ∀ ns hc → NPQ hc → NPQ (dels ns hc)
    npq-dels []       hc a = a
    npq-dels (n ∷ ns) hc a = npq-dels ns (deleteNM n hc) (npq-del hc n a)

    qnames : List View → List String
    qnames vs = concatMap (λ v → map nm (filter Q (vParts v))) vs

    copies : List View → List Stmt
    copies vs = concatMap (λ v → map (mk v) (filter Q (vParts v))) vs

    mutual
      cp-ops : ∀ {u} → u ∈V VS → ∀ ops → (∀ op → In op ops → In op (vParts u)) → ∀ {hc σ τc} → SRel hc σ τc → NPQ hc
             → CpOK σ τc (map (mk u) (filter Q ops)) (dels (map nm (filter Q ops)) hc)
      cp-ops iu []         sub {τc = τc} R a = record { cp-τ = τc ; cp-ex = RF.xNil ; cp-R = R }
      cp-ops iu (op ∷ ops) sub R a = cp-ops-by iu op ops sub R a (Q op) refl

      cp-ops-by : ∀ {u} → u ∈V VS → ∀ op ops → (∀ op′ → In op′ (op ∷ ops) → In op′ (vParts u)) → ∀ {hc σ τc} → SRel hc σ τc → NPQ hc
                → (b : Bool) → Q op ≡ b
                → CpOK σ τc (map (mk u) (if b then op ∷ filter Q ops else filter Q ops))
                            (dels (map nm (if b then op ∷ filter Q ops else filter Q ops)) hc)
      cp-ops-by iu op ops sub {hc} R a True  q =
        cp-then (cp-one op iu (sub op in-here) R (a op q))
                (λ C → cp-ops iu ops (λ o′ t → sub o′ (in-there t)) (cp-R C) (npq-del hc (nm op) a))
      cp-ops-by iu op ops sub R a False q = cp-ops iu ops (λ o′ t → sub o′ (in-there t)) R a

    cp-views : ∀ vs → (∀ {w} → w ∈V vs → w ∈V VS) → ∀ {hc σ τc} → SRel hc σ τc → NPQ hc
             → CpOK σ τc (copies vs) (dels (qnames vs) hc)
    cp-views []       sub {τc = τc} R a = record { cp-τ = τc ; cp-ex = RF.xNil ; cp-R = R }
    cp-views (v ∷ vs) sub {hc} R a =
      cp-cat (map nm (filter Q (vParts v))) (qnames vs)
        (cp-ops (sub vhere) (vParts v) (λ op t → t) R a)
        (λ C → cp-views vs (λ w → sub (vthere w)) (cp-R C) (npq-dels (map nm (filter Q (vParts v))) hc a))

  cnames : Held → List View → List String
  cnames h0 vs = Copies.qnames (isW h0) vs

  allnp-dels : ∀ ns h → AllNP h → AllNP (dels ns h)
  allnp-dels []       h a = a
  allnp-dels (n ∷ ns) h a = allnp-dels ns (deleteNM n h) (np-del h n a)

  -- -------------------------------------------------------------------------
  -- Every view synced

  vin : ∀ {v vs} → v ∈V vs → In v vs
  vin vhere      = in-here
  vin (vthere t) = in-there (vin t)

  inf-by : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → In x (filter P xs) → (b : Bool) → P y ≡ b → In x (filter P (y ∷ xs))
  inf-by P y xs {x} t True  eb = subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) (sym eb) (in-there t)
  inf-by P y xs {x} t False eb = subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) (sym eb) t

  in-filter : ∀ {A : Set} (P : A → Bool) xs {x} → In x xs → P x ≡ True → In x (filter P xs)
  in-filter P (y ∷ xs) in-here      e = subst (λ c → In y (if c then y ∷ filter P xs else filter P xs)) (sym e) in-here
  in-filter P (y ∷ xs) (in-there t) e = inf-by P y xs (in-filter P xs t e) (P y) refl

  vin-inv : ∀ {v vs} → In v vs → v ∈V vs
  vin-inv in-here      = vhere
  vin-inv (in-there t) = vthere (vin-inv t)

  mutual
    filter-in : ∀ {A : Set} (P : A → Bool) xs {x} → In x (filter P xs) → In x xs
    filter-in P (y ∷ xs) t = fi-by P y xs (P y) refl t

    fi-by : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → (b : Bool) → P y ≡ b → In x (filter P (y ∷ xs)) → In x (y ∷ xs)
    fi-by P y xs {x} True  eb t = fi-T P y xs (subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) eb t)
    fi-by P y xs {x} False eb t = in-there (filter-in P xs (subst (λ c → In x (if c then y ∷ filter P xs else filter P xs)) eb t))

    fi-T : ∀ {A : Set} (P : A → Bool) (y : A) xs {x} → In x (y ∷ filter P xs) → In x (y ∷ xs)
    fi-T P y xs in-here      = in-here
    fi-T P y xs (in-there s) = in-there (filter-in P xs s)

  record AllOK (σ τ : St) (q : List Stmt HT.× Held) : Set where
    field
      a-τ    : St
      a-ex   : RF.Exec τ (fst q) a-τ []
      a-rel  : SRel (snd q) σ a-τ
      a-full : Full sc σ a-τ
  open AllOK public

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) where

    Pm : View → Bool
    Pm v = any (λ q → isPart (heldAt h q)) (partNames v)

    Lf : List View
    Lf = filter Pm VS

    q0 : List Stmt HT.× Held
    q0 = foldlˡ (merge (scMachine sc)) ([] HT., h) Lf

    M : SyncOK σ τ q0
    M = merges-ok Lf ([] HT., h) (λ u t → vin-inv (filter-in Pm VS t)) (record { s-τ = τ ; s-ex = RF.xNil ; s-rel = R })

    h0 : Held
    h0 = snd q0

    an-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → (b : Bool) → Pm u ≡ b → isPart (heldAt h0 (regName p)) ≡ False
    an-by {u} iu t True  eb = merges-np Lf ([] HT., h) u (in-filter Pm VS (vin iu) eb) t
    an-by {u} {o} {p} iu t False eb =
      merges-keep Lf ([] HT., h) (regName p)
        (any-F′ (λ q → isPart (heldAt h q)) (partNames u) (regName p) eb (in-mapH (λ op → regName (HT.snd op)) (vParts u) t))

    anp : AllNP h0
    anp {u} iu t = an-by iu t (Pm u) refl

    C : CpOK σ (s-τ M) (copiesOf (scMachine sc) VS h0) (dels (cnames h0 VS) h0)
    C = Copies.cp-views (isW h0) VS (λ w → w) (s-rel M) (λ op q → whole-part (heldAt h0 (nm op)) q)

    C-np : AllNP (dels (cnames h0 VS) h0)
    C-np = allnp-dels (cnames h0 VS) h0 anp

    hd : Held
    hd = dels (cnames h0 VS) h0

    hd-both : ∀ {n} → heldAt hd n ≡ InBoth ⊎ heldAt hd n ≡ heldAt h0 n → heldAt h0 n ≡ InBoth → isWhole (heldAt hd n) ≡ False
    hd-both (inj₁ q) e = cong isWhole q
    hd-both (inj₂ q) e = cong isWhole (trans q e)

    hd-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → (x : Holder) → heldAt h0 (regName p) ≡ x → isWhole (heldAt hd (regName p)) ≡ False
    hd-by {u} {o} {p} iu t InWhole e =
      cong isWhole (dels-in (cnames h0 VS) h0 (regName p)
        (in-cmap (λ v → map nm (filter (isW h0) (vParts v))) VS (vin iu)
          (in-mapH nm (filter (isW h0) (vParts u)) (in-filter (isW h0) (vParts u) t (cong isWhole e)))))
    hd-by {u} {o} {p} iu t InPart  e = magic (T≢F (cong isPart e) (anp iu t))
    hd-by {u} {o} {p} iu t InBoth  e = hd-both (dels-either (cnames h0 VS) h0 (regName p)) e

    hd-nw : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → isWhole (heldAt hd (regName p)) ≡ False
    hd-nw {p = p} iu t = hd-by iu t (heldAt h0 (regName p)) refl

    hf : Held
    hf = HP.foldr deleteNM h0 (concatMap partNames VS)

    fin-rel : SRel hf σ (cp-τ C)
    fin-rel = record
      { r-mem   = r-mem (cp-R C)
      ; r-oth   = r-oth (cp-R C)
      ; r-part  = λ iu t _ → r-part (cp-R C) iu t (hd-nw iu t)
      ; r-whole = λ iu t _ → r-whole (cp-R C) iu t (C-np iu t)
      ; r-rest  = r-rest (cp-R C)
      ; r-okO   = r-okO (cp-R C)
      ; r-okF   = r-okF (cp-R C) }

    fin-full : Full sc σ (cp-τ C)
    fin-full = record
      { f-oth   = λ n nv → r-oth (cp-R C) n (proj₁ nv) (proj₂ nv)
      ; f-part  = λ iu t → sym (r-part (cp-R C) iu t (hd-nw iu t))
      ; f-whole = λ {u} iu → sym (whole-eq (cp-R C) iu (λ t → C-np iu t)) }

    all-with : AllOK σ τ (syncAllWith (scMachine sc) VS q0)
    all-with = record { a-τ = cp-τ C ; a-ex = exec-++ (s-ex M) (cp-ex C) ; a-rel = fin-rel ; a-full = fin-full }

    -- Before a call to the function's own convention: both worlds agree on
    -- every register after the copies.
    sync-all : AllOK σ τ (syncAll (scMachine sc) VS h)
    sync-all = subst (λ z → AllOK σ τ (syncAllWith (scMachine sc) VS z)) (sym (foldl-same (merge (scMachine sc)) ([] HT., h) Lf)) all-with
