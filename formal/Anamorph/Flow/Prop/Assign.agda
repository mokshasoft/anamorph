-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- An assignment, propagated (plan 0.16, section 3): the flags it would
-- lose copied first, then the value bound or written; run in the second
-- state, what is given holds of the first state after the assignment.
module Anamorph.Flow.Prop.Assign where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _<_; _^_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; reverse-++; ++-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.Emit using (Suf; suf-refl; suf-trans; suf-cons; copyFlag-suf; foldl-suf)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps

-- The register an expression is, if it is one.
regNamed-just : ∀ (e : Expr) (r : Reg) → regNamed e ≡ HM.Just r → e ≡ RegE r
regNamed-just (RegE q) r refl = refl

reg-ty : ∀ {r w} → RegE r ∶ w → regW r ≡ w
reg-ty tReg = refl

just-inj′ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj′ refl = refl

-- Names in lists.
elem-++-F : ∀ (x : String) (xs ys : List String) → elem x (xs ++ ys) ≡ False → elem x xs ≡ False
elem-++-F x []       ys h = refl
elem-++-F x (y ∷ xs) ys h = cong₂ _||_ (HT.fst (||-F {x == y} h)) (elem-++-F x xs ys (HT.snd (||-F {x == y} h)))

mutual
  any-mem-F : ∀ (f : String → Bool) (xs : List String) (n : String) → any f xs ≡ False → elem n xs ≡ True → f n ≡ False
  any-mem-F f (y ∷ xs) n h t = any-mem′ f y xs n h (||-T {n == y} t)

  any-mem′ : ∀ (f : String → Bool) (y : String) (xs : List String) (n : String) → (f y || any f xs) ≡ False
           → (n == y) ≡ True ⊎ elem n xs ≡ True → f n ≡ False
  any-mem′ f y xs n h (inj₁ e) = subst (λ z → f z ≡ False) (sym (eqS n y e)) (HT.fst (||-F {f y} h))
  any-mem′ f y xs n h (inj₂ t) = any-mem-F f xs n (HT.snd (||-F {f y} h)) t

mutual
  elem-++-T : ∀ (x : String) (xs ys : List String) → elem x xs ≡ True → elem x (xs ++ ys) ≡ True
  elem-++-T x (y ∷ xs) ys h = elem-++-T′ x y xs ys (||-T {x == y} h)

  elem-++-T′ : ∀ (x y : String) (xs ys : List String) → (x == y) ≡ True ⊎ elem x xs ≡ True → elem x (y ∷ (xs ++ ys)) ≡ True
  elem-++-T′ x y xs ys (inj₁ e) = ||-l (elem x (xs ++ ys)) e
  elem-++-T′ x y xs ys (inj₂ t) = ||-r (x == y) (elem-++-T x xs ys t)

-- What the register model and the liveness's configuration share.
record Links (cfg : LiveCfg) (pc : PropCfg) : Set where
  field
    l-overlaps : ∀ n → pcOverlaps pc n ≡ lcOverlaps cfg n
    -- a virtual register's write changes it alone
    l-virtual  : ∀ n m → pcVirtual pc m ≡ True → n ∈N lcOverlaps cfg m → n ≡ m
open Links public

module Assign (cfg : LiveCfg) (pc : PropCfg) (F : Floats) (RF : RegFile cfg) (Wd : World)
              (FK : Copy.FreshOK cfg pc F RF Wd) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
              -- (what withSplits adds holds: Prop.Splits)
              (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
              (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Copy cfg pc F RF Wd
  open Flags cfg pc F RF Wd
  open Copies FK FO pm
  open PropValues cfg pc F RF FO pm

  -- -------------------------------------------------------------------------
  -- A statement: the first state moves too, and calls are seen

  record Sim (asg : List String) (σ₁′ σ₂ : St) (tr : List Event) (sa sb : State) : Set where
    constructor sim
    field
      zs    : List Stmt
      shape : fst sb ≡ zs ++ˡ fst sa
      after : St
      ran   : Exec σ₂ (reverse zs) after tr
      kept  : Keeps asg (snd sb) σ₁′ after
  open Sim public

  -- Copies, then the statement.
  grew-sim : ∀ {asg σ₁ σ₁′ σ₂ tr sa sb sc} → (g : Grew asg σ₁ σ₂ sa sb) → Sim asg σ₁′ (Grew.after g) tr sb sc → Sim asg σ₁′ σ₂ tr sa sc
  grew-sim {sa = sa} (grew z₁ s₁ a₁ r₁ k₁ _ _) (sim z₂ s₂ a₂ r₂ k₂) =
    sim (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
        a₂ (subst (λ z → Exec _ z a₂ _) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂

  -- The statement, then copies.
  sim-grew : ∀ {asg σ₁′ σ₂ tr sa sb sc} → (s : Sim asg σ₁′ σ₂ tr sa sb) → Grew asg σ₁′ (after s) sb sc → Sim asg σ₁′ σ₂ tr sa sc
  sim-grew {tr = tr} {sa = sa} (sim z₁ s₁ a₁ r₁ k₁) (grew z₂ s₂ a₂ r₂ k₂ _ _) =
    sim (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
        a₂ (subst (λ z → Exec _ (reverse (z₂ ++ˡ z₁)) a₂ z) (++-identityʳ tr) (subst (λ z → Exec _ z a₂ (tr ++ˡ [])) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)))
        k₂

  -- -------------------------------------------------------------------------
  -- Folds of copies

  foldl-step : ∀ {A : Set} (g : State → A → State) → (∀ sa x → Step sa (g sa x)) → (∀ sa x → Suf (fst sa) (fst (g sa x)))
             → ∀ (sa : State) (xs : List A) → Step sa (foldl g sa xs)
  foldl-step g h u sa []       = step-refl sa
  foldl-step g h u sa (x ∷ xs) = step-trans (foldl-suf g u (g sa x) xs) (h sa x) (foldl-step g h u (g sa x) xs)

  -- The flags an assignment would lose, copied.
  keepBut-step : ∀ (rn : String) (sa : State) (aft : Env) → Step sa (keepBut pc rn (fst sa) (snd sa) aft)
  keepBut-step rn sa aft = foldl-step (copyFlag pc) copyFlag-step (copyFlag-suf pc) sa
    (HP.map fst (filter (λ kv → not (fst kv == rn) && keptFlag pc (fst kv) && not (isFlagCopy (fst kv) (snd kv))
                                 && not (eqMB (lookupNM (fst kv) aft) (snd kv)))
                        (toListNM (snd sa))))

  -- -------------------------------------------------------------------------
  -- The first state changed where nothing reads it

  hyb-pt : ∀ (σ₁ σ₁′ σ₂ : St) → (∀ n → regs σ₁′ n ≡ regs σ₁ n) → ∀ n → regs (hyb σ₁′ σ₂) n ≡ regs (hyb σ₁ σ₂) n
  hyb-pt σ₁ σ₁′ σ₂ eq n = cong (λ z → if pcVirtual pc n then z else regs σ₂ n) (eq n)

  keeps-σ₁ : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (σ₁′ : St) → (∀ n → regs σ₁′ n ≡ regs σ₁ n) → SameMem σ₁′ σ₁
           → Ok (regs σ₁′) → Keeps asg env σ₁′ σ₂
  keeps-σ₁ {σ₁ = σ₁} {σ₂ = σ₂} K σ₁′ eq mem ok =
    keeps (λ a → trans (mem a) (r-mem K a)) ok (r-ok₂ K)
          (λ n v nf → trans (eq n) (r-real K n v nf))
          (λ n v na → trans (eq n) (r-unas K n v na))
          (λ k b h → bind-ok (b-key (r-bind K k b h)) (b-nf (r-bind K k b h)) (b-nr (r-bind K k b h)) (b-ty (r-bind K k b h))
             (trans (eval-same F (hyb σ₁′ σ₂) (hyb σ₁ σ₂) (λ a → refl) (bVal b) (λ n t → hyb-pt σ₁ σ₁′ σ₂ eq n))
                    (trans (b-val (r-bind K k b h)) (cong (λ z → just (mod2 (bits (regW (bReg b))) z)) (sym (eq (regName (bReg b))))))))

  -- -------------------------------------------------------------------------
  -- What an assignment of the input is

  record InAssign (asg : List String) (r : Reg) (e : Expr) : Set where
    field
      a-ty    : e ∶ regW r
      a-input : Input e
      a-nf    : Fresh (regName r) → HP.⊥
      a-nr    : NoRet (regName r)
      a-asg   : pcVirtual pc (regName r) ≡ True → elem (regName r) asg ≡ True
  open InAssign public

  -- -------------------------------------------------------------------------
  -- A register set to what it holds: nothing given, nothing changed

  selfSetJ : ∀ (r r₂ : Reg) → selfSet pc r (HM.Just r₂) ≡ True
           → (regName r₂ ≡ regName r) × (pcVirtual pc (regName r) ≡ False)
  selfSetJ r r₂ t =
    eqS (regName r₂) (regName r) (HT.fst (&&-T t)) ,
    not-T (HT.snd (&&-T (HT.snd (&&-T {regName r₂ == regName r} t))))

  module Self {asg : List String} {sa : State} {σ₁ σ₂ : St} {r : Reg} {e : Expr} {v : ℕ}
              (K : Keeps asg (snd sa) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) where

    e″ : Expr
    e″ = substE pc (withSplits pc (snd sa)) e

    hv-e : ev (hyb σ₁ σ₂) e″ ≡ just v
    hv-e = substV (SP K) e (a-input A) (a-ty A) h

    ty-e : e″ ∶ regW r
    ty-e = substT (SP K) e (a-input A) (a-ty A)

    -- What the register holds, in the first state: v.
    held : ∀ (r₂ : Reg) → e″ ≡ RegE r₂ → regName r₂ ≡ regName r → pcVirtual pc (regName r) ≡ False
         → mod2 (bits (regW r)) (regs σ₁ (regName r)) ≡ v
    held r₂ eq nm nv =
      just-inj′
        (trans (cong (λ z → just (mod2 (bits (regW r)) z)) (sym (trans (if-F nv) (sym (r-real K (regName r) nv (a-nf A))))))
          (trans (cong₂ (λ w n → just (mod2 (bits w) (regs (hyb σ₁ σ₂) n))) (sym (reg-ty (subst (_∶ regW r) eq ty-e))) (sym nm))
                 (trans (cong (ev (hyb σ₁ σ₂)) (sym eq)) hv-e)))

  -- -------------------------------------------------------------------------
  -- The value bound or written; what invalidate keeps

  module SetM {asg : List String} {st0 : State} {σ₁ σ₂ : St} {r : Reg} {e : Expr} {v : ℕ}
              (K : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) where

    ov : List String
    ov = lcOverlaps cfg (regName r)

    e′ : Expr
    e′ = substE pc (withSplits pc (snd st0)) e

    env1 : Env
    env1 = invalidate pc (regName r) (snd st0)

    σ₁′ : St
    σ₁′ = setReg r v σ₁

    v-lt : v < 2 ^ bits (regW r)
    v-lt = range (mach F σ₁) (a-ty A) h

    he′ : ev (hyb σ₁ σ₂) e′ ≡ just v
    he′ = substV (SP K) e (a-input A) (a-ty A) h

    ty′ : e′ ∶ regW r
    ty′ = substT (SP K) e (a-input A) (a-ty A)

    inv-q : String HT.× Bind → Bool
    inv-q kv = notElem (HT.fst kv) (touched pc (regName r))
               && not (any (λ o → bindMentions o (HT.snd kv)) (touched pc (regName r)))

    -- A name one of the overlaps: one of what invalidate looks at.
    in-touched : ∀ n → n ∈N ov → elem n (touched pc (regName r)) ≡ True
    in-touched n t =
      elem-++-T n (pcOverlaps pc (regName r)) (concatMap (pcOverlaps pc) (pcParts pc (regName r))) (subst (λ (z : List String) → elem n z ≡ True) (sym (l-overlaps LK (regName r))) t)

    -- What invalidate keeps: its key, and what it reads, no overlap.
    inv-key : ∀ k b → Has k b env1 → k ∉N ov
    inv-key k b hb =
      subst (λ (z : List String) → elem k z ≡ False) (l-overlaps LK (regName r))
        (elem-++-F k (pcOverlaps pc (regName r)) (concatMap (pcOverlaps pc) (pcParts pc (regName r))) (not-T (HT.fst (&&-T (in-filter-pass inv-q (HT._,_ k b) (snd st0) hb)))))

    inv-names : ∀ k b → Has k b env1 → ∀ n → n ∈N namesE (bVal b) → n ∉N ov
    inv-names k b hb n t =
      ¬∈→∉ n ov (λ o → not-x FK n (bVal b) n
        (any-mem-F (λ o′ → bindMentions o′ b) (touched pc (regName r)) n
           (not-T (HT.snd (&&-T {notElem k (touched pc (regName r))} (in-filter-pass inv-q (HT._,_ k b) (snd st0) hb))))
           (in-touched n o))
        t refl)

    -- The hybrid, after: the same where the write does not reach.
    hyb-frame : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → ∀ n → n ∉N ov
              → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False → regs (hyb σ₁′ σ₂′) n ≡ regs (hyb σ₁ σ₂) n
    hyb-frame σ₂′ fr n nn (inj₁ t) = trans (if-T t) (trans (frame r v (regs σ₁) n nn) (sym (if-T t)))
    hyb-frame σ₂′ fr n nn (inj₂ f) = trans (if-F f) (trans (fr n nn) (sym (if-F f)))

    old-bind′ : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂
              → ∀ k b → Has k b env1 → BindOK k b σ₁ σ₂ → BindOK k b σ₁′ σ₂′
    old-bind′ σ₂′ fr mem k b hb B =
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B)
        (trans (eval-same F (hyb σ₁′ σ₂′) (hyb σ₁ σ₂) mem (bVal b)
                  (λ n t → hyb-frame σ₂′ fr n (inv-names k b hb n t) (bool (pcVirtual pc n))))
               (trans (b-val B)
                      (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                            (sym (frame r v (regs σ₁) (regName (bReg b))
                                   (subst (λ z → z ∉N ov) (sym (b-key B)) (inv-key k b hb)))))))

    old-bind : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂
             → ∀ k b → Has k b env1 → BindOK k b σ₁′ σ₂′
    old-bind σ₂′ fr mem k b hb = old-bind′ σ₂′ fr mem k b hb (r-bind K k b (in-filter inv-q (HT._,_ k b) (snd st0) hb))

    -- The binding made: what it reads, no overlap; its value, v.
    ok-names : okBind pc r e′ ≡ True → ∀ n → n ∈N namesE e′ → n ∉N ov
    ok-names okb n t =
      ¬∈→∉ n ov (λ o → not-x FK n e′ n
        (any-mem-F (λ o′ → mentions o′ e′) (pcOverlaps pc (regName r)) n
           (not-T (HT.fst (&&-T (HT.snd (&&-T {not (pcIO pc (regName r))} okb)))))
           (subst (λ (z : List String) → elem n z ≡ True) (sym (l-overlaps LK (regName r))) o))
        t refl)

    new-bind : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂ → okBind pc r e′ ≡ True
             → BindOK (regName r) (MkBind r e′) σ₁′ σ₂′
    new-bind σ₂′ fr mem okb =
      bind-ok refl (a-nf A) (a-nr A) ty′
        (trans (trans (eval-same F (hyb σ₁′ σ₂′) (hyb σ₁ σ₂) mem e′
                         (λ n t → hyb-frame σ₂′ fr n (ok-names okb n t) (bool (pcVirtual pc n))))
                      he′)
               (cong just (sym (write-read r v (regs σ₁) (r-ok₁ K) v-lt))))

    -- Every binding after.
    env′ : Env
    env′ = envSet pc r e′ env1

    bind-new : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂ → okBind pc r e′ ≡ True
             → ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r e′) ⊎ Has k b env1 → BindOK k b σ₁′ σ₂′
    bind-new σ₂′ fr mem c .(regName r) .(MkBind r e′) (inj₁ refl) = new-bind σ₂′ fr mem c
    bind-new σ₂′ fr mem c k b (inj₂ hb) = old-bind σ₂′ fr mem k b hb

    bind-if : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂ → (c : Bool) → okBind pc r e′ ≡ c
            → ∀ k b → Has k b (if c then bind r e′ env1 else env1) → BindOK k b σ₁′ σ₂′
    bind-if σ₂′ fr mem False c k b hb = old-bind σ₂′ fr mem k b hb
    bind-if σ₂′ fr mem True  c k b hb = bind-new σ₂′ fr mem c k b (in-insert (HT._,_ k b) (regName r) (MkBind r e′) env1 hb)

    all-bind : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → SameMem σ₂′ σ₂
             → ∀ k b → Has k b env′ → BindOK k b σ₁′ σ₂′
    all-bind σ₂′ fr mem = bind-if σ₂′ fr mem (okBind pc r e′) refl

    -- Written: both states write r.
    written : (pcVirtual pc (regName r) && okBind pc r e′) ≡ False → OutOK asg (outSet pc r e′ (fst st0))
            → Sim asg σ₁′ σ₂ [] st0 (HT._,_ (outSet pc r e′ (fst st0)) env′)
    written c O =
      sim (Assign r e′ ∷ []) (if-F c) (setReg r v σ₂)
          (xCons (xAssign (trans (hyb-same K e′ (proj₁ (ok-stmt {asg} (Assign r e′) (O (Assign r e′) (subst (In (Assign r e′)) (sym (if-F c)) in-here)) (λ t → a-nf A (ret-fresh r e′ t))) e′ in-here)) he′)) xNil)
          (keeps (r-mem K) (write-ok r v (regs σ₁) (r-ok₁ K)) (write-ok r v (regs σ₂) (r-ok₂ K))
                 (λ n nv nf → local r v (regs σ₁) (regs σ₂) n (r-real K n nv nf))
                 (λ n nv na → local r v (regs σ₁) (regs σ₂) n (r-unas K n nv na))
                 (all-bind (setReg r v σ₂) (λ n nn → frame r v (regs σ₂) n nn) (λ a → refl)))

    -- Bound: a virtual register, written in the first state alone.
    not-ov-real : pcVirtual pc (regName r) ≡ True → ∀ n → pcVirtual pc n ≡ False → n ∉N ov
    not-ov-real vr n nv = ¬∈→∉ n ov (λ t → T≢F (subst (λ z → pcVirtual pc z ≡ True) (sym (l-virtual LK n (regName r) vr t)) vr) nv)

    not-ov-unas : pcVirtual pc (regName r) ≡ True → ∀ n → elem n asg ≡ False → n ∉N ov
    not-ov-unas vr n na = ¬∈→∉ n ov (λ t → T≢F (subst (λ z → elem z asg ≡ True) (sym (l-virtual LK n (regName r) vr t)) (a-asg A vr)) na)

    bound : (pcVirtual pc (regName r) && okBind pc r e′) ≡ True
          → Sim asg σ₁′ σ₂ [] st0 (HT._,_ (outSet pc r e′ (fst st0)) env′)
    bound c =
      sim [] (if-T c) σ₂ xNil
          (keeps (r-mem K) (write-ok r v (regs σ₁) (r-ok₁ K)) (r-ok₂ K)
                 (λ n nv nf → trans (frame r v (regs σ₁) n (not-ov-real (HT.fst (&&-T c)) n nv)) (r-real K n nv nf))
                 (λ n nv na → trans (frame r v (regs σ₁) n (not-ov-unas (HT.fst (&&-T c)) n na)) (r-unas K n nv na))
                 (all-bind σ₂ (λ n nn → refl) (λ a → refl)))

    set-sim′ : (c : Bool) → (pcVirtual pc (regName r) && okBind pc r e′) ≡ c → OutOK asg (outSet pc r e′ (fst st0))
             → Sim asg σ₁′ σ₂ [] st0 (HT._,_ (outSet pc r e′ (fst st0)) env′)
    set-sim′ True  c O = bound c
    set-sim′ False c O = written c O

    set-sim : OutOK asg (outSet pc r e′ (fst st0)) → Sim asg σ₁′ σ₂ [] st0 (HT._,_ (outSet pc r e′ (fst st0)) env′)
    set-sim = set-sim′ (pcVirtual pc (regName r) && okBind pc r e′) refl

  -- -------------------------------------------------------------------------
  -- The whole assignment

  -- What setWith is given, before the flag's own copy.
  pset : State → Reg → Expr → State
  pset st0 r e = HT._,_ (outSet pc r (substE pc (withSplits pc (snd st0)) e) (fst st0))
                        (envSet pc r (substE pc (withSplits pc (snd st0)) e) (invalidate pc (regName r) (snd st0)))

  outSet-suf′ : ∀ (r : Reg) (e : Expr) (out : List Stmt) (c : Bool) → (pcVirtual pc (regName r) && okBind pc r e) ≡ c
              → Suf out (outSet pc r e out)
  outSet-suf′ r e out True  c = subst (Suf out) (sym (if-T c)) (suf-refl out)
  outSet-suf′ r e out False c = subst (Suf out) (sym (if-F c)) (suf-cons (Assign r e) out)

  outSet-suf : ∀ (r : Reg) (e : Expr) (out : List Stmt) → Suf out (outSet pc r e out)
  outSet-suf r e out = outSet-suf′ r e out (pcVirtual pc (regName r) && okBind pc r e) refl

  setWith-suf : ∀ (st0 : State) (r : Reg) (e : Expr) (c : Bool)
              → Suf (fst st0) (fst (if c then copyFlag pc (pset st0 r e) (regName r) else pset st0 r e))
  setWith-suf st0 r e True  = suf-trans (outSet-suf r (substE pc (withSplits pc (snd st0)) e) (fst st0)) (copyFlag-suf pc (pset st0 r e) (regName r))
  setWith-suf st0 r e False = outSet-suf r (substE pc (withSplits pc (snd st0)) e) (fst st0)

  setWith-c : ∀ {asg st0 σ₁ σ₂ r e v} (K0 : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (c : Bool)
            → OutOK asg (fst (if c then copyFlag pc (pset st0 r e) (regName r) else pset st0 r e))
            → Sim asg (setReg r v σ₁) σ₂ [] st0 (if c then copyFlag pc (pset st0 r e) (regName r) else pset st0 r e)
  setWith-c {asg = asg} K0 A h False O = SetM.set-sim {asg} K0 A h O
  setWith-c {asg = asg} {st0 = st0} {r = r} {e = e} K0 A h True O =
    sim-grew (SetM.set-sim {asg} K0 A h (out-suf {asg} (copyFlag-suf pc (pset st0 r e) (regName r)) O))
             (copyFlag-step (pset st0 r e) (regName r) (kept (SetM.set-sim {asg} K0 A h (out-suf {asg} (copyFlag-suf pc (pset st0 r e) (regName r)) O))) O)

  -- The value a flag would be bound to: once the copies before are done.
  keptBig : Reg → Expr → Bool
  keptBig r e′ = keptFlag pc (regName r) && (not (small e′) || hasMem e′)

  setAfter-sim : ∀ {asg σ₁ σ₂ r e v} (st0 : State) (K0 : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v)
               → OutOK asg (fst (setAfter pc r e st0)) → Sim asg (setReg r v σ₁) σ₂ [] st0 (setAfter pc r e st0)
  setAfter-sim {asg = asg} {r = r} {e = e} st0 K0 A h O = setWith-c {asg = asg} K0 A h (keptBig r (substE pc (withSplits pc (snd st0)) e)) O

  setAfter-suf : ∀ (st0 : State) (r : Reg) (e : Expr) → Suf (fst st0) (fst (setAfter pc r e st0))
  setAfter-suf st0 r e = setWith-suf st0 r e (keptBig r (substE pc (withSplits pc (snd st0)) e))

  -- The flags it would lose copied, then the set.
  copies-then : ∀ {asg σ₁ σ₂ r e v} (sa : State) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v)
              → (g : Grew asg σ₁ σ₂ sa (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
              → OutOK asg (fst (setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa)))))
              → Sim asg (setReg r v σ₁) σ₂ [] sa (setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
  copies-then {asg = asg} sa A h g O = grew-sim g (setAfter-sim {asg = asg} _ (Grew.kept g) A h O)

  -- Set to itself: nothing.
  self-sim : ∀ {asg σ₁ σ₂ r e v} (sa : State) (K : Keeps asg (snd sa) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v)
           → (m : HM.Maybe Reg) → regNamed (substE pc (withSplits pc (snd sa)) e) ≡ m → selfSet pc r m ≡ True
           → Sim asg (setReg r v σ₁) σ₂ [] sa sa
  self-sim sa K A h HM.Nothing  eq ()
  self-sim {asg = asg} {σ₁ = σ₁} {σ₂ = σ₂} {r = r} {e = e} {v = v} sa K A h (HM.Just r₂) eq t =
    sim [] refl σ₂ xNil
      (keeps-σ₁ K (setReg r v σ₁)
         (λ n → write-self r (regs σ₁) v n (r-ok₁ K)
                  (Self.held {asg} {sa} K A h r₂ (regNamed-just _ r₂ eq) (proj₁ (selfSetJ r r₂ t)) (proj₂ (selfSetJ r r₂ t))))
         (λ a → refl) (write-ok r v (regs σ₁) (r-ok₁ K)))

  assign-c : ∀ {asg σ₁ σ₂ r e v} (sa : State) (K : Keeps asg (snd sa) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v)
           → (c : Bool) → selfSet pc r (regNamed (substE pc (withSplits pc (snd sa)) e)) ≡ c
           → OutOK asg (fst (if c then sa else setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa)))))
           → Sim asg (setReg r v σ₁) σ₂ [] sa (if c then sa else setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
  assign-c {asg = asg} {r = r} {e = e} sa K A h True  c O = self-sim {asg = asg} sa K A h (regNamed (substE pc (withSplits pc (snd sa)) e)) refl c
  assign-c {asg = asg} {r = r} {e = e} sa K A h False c O =
    copies-then {asg = asg} sa A h
      (keepBut-step (regName r) sa (invalidate pc (regName r) (snd sa)) K
         (out-suf {asg} (setAfter-suf (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))) r e) O))
      O

  -- An assignment of the input, propagated.
  assign-sim : ∀ {asg σ₁ σ₂ r e v} (sa : State) → Keeps asg (snd sa) σ₁ σ₂ → InAssign asg r e → ev σ₁ e ≡ just v
             → OutOK asg (fst (stepSet pc sa r e)) → Sim asg (setReg r v σ₁) σ₂ [] sa (stepSet pc sa r e)
  assign-sim {asg = asg} {r = r} {e = e} sa K A h O = assign-c {asg = asg} sa K A h (selfSet pc r (regNamed (substE pc (withSplits pc (snd sa)) e))) refl O
