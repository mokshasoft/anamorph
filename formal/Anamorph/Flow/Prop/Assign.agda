-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- An assignment, propagated: the flags it would
-- lose copied first, then the value bound or written; run in the second
-- state, what is given holds of the first state after the assignment.
module Anamorph.Flow.Prop.Assign where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _^_)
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
open import Anamorph.Flow.Target using (lcMachine; lcOverlaps; lcParts; lcRegAt; lcSplit; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.EqE using (Alike; nm)
open import Anamorph.Flow.Prop.Keep
open import Anamorph.Flow.Prop.Emit using (Suf; suf-refl; suf-trans; suf-cons; copyFlag-suf; foldl-suf)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here)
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

-- What no name of a list makes true, any of them does not.
any-F : ∀ (f : String → Bool) (ts : List String) → (∀ o → elem o ts ≡ True → f o ≡ False) → any f ts ≡ False
any-F f []       h = refl
any-F f (t ∷ ts) h = cong₂ _||_ (h t (||-l (elem t ts) (eqS-refl t))) (any-F f ts (λ o e → h o (||-r (o == t) e)))

mutual
  elem-++-T : ∀ (x : String) (xs ys : List String) → elem x xs ≡ True → elem x (xs ++ ys) ≡ True
  elem-++-T x (y ∷ xs) ys h = elem-++-T′ x y xs ys (||-T {x == y} h)

  elem-++-T′ : ∀ (x y : String) (xs ys : List String) → (x == y) ≡ True ⊎ elem x xs ≡ True → elem x (y ∷ (xs ++ ys)) ≡ True
  elem-++-T′ x y xs ys (inj₁ e) = ||-l (elem x (xs ++ ys)) e
  elem-++-T′ x y xs ys (inj₂ t) = ||-r (x == y) (elem-++-T x xs ys t)

-- The widths of registers so named, added up.
sumW : LiveCfg → List String → ℕ
sumW cfg []       = 0
sumW cfg (h ∷ hs) = HP.maybe 0 (λ q → bits (regW q)) (lcRegAt cfg h) ℕ.+ sumW cfg hs

-- What the register model and the liveness's configuration share.
record Links (cfg : LiveCfg) (pc : PropCfg) : Set where
  field
    l-overlaps : ∀ n → pcOverlaps pc n ≡ lcOverlaps cfg n
    -- a virtual register's write changes it alone
    l-virtual  : ∀ n m → pcVirtual pc m ≡ True → n ∈N lcOverlaps cfg m → n ≡ m
    -- the registers, their parts and splits, as the liveness has them
    l-regAt    : ∀ n → pcRegAt pc n ≡ lcRegAt cfg n
    l-split    : ∀ n → pcSplit pc n ≡ lcSplit cfg n
    l-parts    : ∀ n → pcParts pc n ≡ lcParts cfg n
    -- a split's parts are registers of the model
    l-split-reg : ∀ w h → h ∈N lcSplit cfg w → Σ Reg (λ q → lcRegAt cfg h ≡ HM.Just q)
    -- and make it up exactly (rmSplit)
    l-split-w  : ∀ w r h hs → lcRegAt cfg w ≡ HM.Just r → lcSplit cfg w ≡ h ∷ hs → sumW cfg (h ∷ hs) ≡ bits (regW r)
open Links public

module Assign (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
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
  open Keep cfg pc F RF Wd FK FO pm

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
  grew-sim : ∀ {asg σ₁ σ₁′ σ₂ tr sa sb sc} → (g : Grew asg σ₁ σ₂ sa sb) → Sim asg σ₁′ (Grew′.after g) tr sb sc → Sim asg σ₁′ σ₂ tr sa sc
  grew-sim {sa = sa} (grew z₁ s₁ a₁ r₁ k₁ _ _ _ _ _ _) (sim z₂ s₂ a₂ r₂ k₂) =
    sim (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
        a₂ (subst (λ z → Exec _ z a₂ _) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂

  -- The statement, then copies.
  sim-grew : ∀ {asg σ₁′ σ₂ tr sa sb sc} → (s : Sim asg σ₁′ σ₂ tr sa sb) → Grew asg σ₁′ (after s) sb sc → Sim asg σ₁′ σ₂ tr sa sc
  sim-grew {tr = tr} {sa = sa} (sim z₁ s₁ a₁ r₁ k₁) (grew z₂ s₂ a₂ r₂ k₂ _ _ _ _ _ _) =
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

  flag-σ₁ : ∀ (σ₁ σ₁′ σ₂ : St) (k : String) (q : Reg) → (∀ n → regs σ₁′ n ≡ regs σ₁ n) → InVar σ₁ σ₂ k q ⊎ NoP k → InVar σ₁′ σ₂ k q ⊎ NoP k
  flag-σ₁ σ₁ σ₁′ σ₂ k q eq (inj₁ iv) = inj₁ (trans iv (cong (mod2 (bits (regW q))) (sym (eq k))))
  flag-σ₁ σ₁ σ₁′ σ₂ k q eq (inj₂ ())

  keeps-σ₁ : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (σ₁′ : St) → (∀ n → regs σ₁′ n ≡ regs σ₁ n) → SameMem σ₁′ σ₁
           → Ok (regs σ₁′) → Keeps asg env σ₁′ σ₂
  keeps-σ₁ {σ₁ = σ₁} {σ₂ = σ₂} K σ₁′ eq mem ok =
    keeps (λ a → trans (mem a) (r-mem K a)) ok (r-ok₂ K)
          (λ n v nf → trans (eq n) (r-real K n v nf))
          (λ n v na → trans (eq n) (r-unas K n v na))
          (λ k b h → bind-ok (b-key (r-bind K k b h)) (b-nf (r-bind K k b h)) (b-nr (r-bind K k b h)) (b-ty (r-bind K k b h)) (b-w (r-bind K k b h))
             (trans (eval-same F (hyb σ₁′ σ₂) (hyb σ₁ σ₂) (λ a → refl) (bVal b) (λ n t → hyb-pt σ₁ σ₁′ σ₂ eq n))
                    (trans (b-val (r-bind K k b h)) (cong (λ z → just (mod2 (bits (regW (bReg b))) z)) (sym (eq (regName (bReg b))))))) (b-fit (r-bind K k b h)))
          (λ k q kf pq n → flag-σ₁ σ₁ σ₁′ σ₂ k q eq (r-flag K k q kf pq n))

  -- -------------------------------------------------------------------------
  -- What an assignment of the input is

  record InAssign (asg : List String) (r : Reg) (e : Expr) : Set where
    field
      a-ty    : e ∶ regW r
      a-input : Input e
      a-nf    : Fresh (regName r) → HP.⊥
      a-nr    : NoRet (regName r)
      a-asg   : pcVirtual pc (regName r) ≡ True → elem (regName r) asg ≡ True
      a-w     : FlagW (regName r) r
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

  -- What invalidate keeps.
  invQ : String → String HT.× Bind → Bool
  invQ rn kv = notElem (HT.fst kv) (touched pc rn) && not (any (λ o → bindMentions o (HT.snd kv)) (touched pc rn))

  module SetM {asg : List String} {st0 : State} {σ₁ σ₂ : St} {r : Reg} {e : Expr} {v : ℕ}
              (K : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
              -- the copies before: every other flag bound to a name they make, or kept
              (KBs : ∀ k b → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → lookupNM k (snd st0) ≡ HM.Just b
                     → FreshRef b ⊎ invQ (regName r) (HT._,_ k b) ≡ True) where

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
    inv-q = invQ (regName r)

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
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B)
        (trans (eval-same F (hyb σ₁′ σ₂′) (hyb σ₁ σ₂) mem (bVal b)
                  (λ n t → hyb-frame σ₂′ fr n (inv-names k b hb n t) (bool (pcVirtual pc n))))
               (trans (b-val B)
                      (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                            (sym (frame r v (regs σ₁) (regName (bReg b))
                                   (subst (λ z → z ∉N ov) (sym (b-key B)) (inv-key k b hb))))))) (b-fit B)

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
      bind-ok refl (a-nf A) (a-nr A) ty′ (a-w A)
        (trans (trans (eval-same F (hyb σ₁′ σ₂′) (hyb σ₁ σ₂) mem e′
                         (λ n t → hyb-frame σ₂′ fr n (ok-names okb n t) (bool (pcVirtual pc n))))
                      he′)
               (cong just (sym (write-read r v (regs σ₁) (r-ok₁ K) fit v-lt)))) fit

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

    -- A flag not bound after, but r: not bound before, and the write
    -- reaches neither it nor its variable.
    k-untouched′ : ∀ k → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → elem k (touched pc (regName r)) ≡ True ⊎ elem k (touched pc (regName r)) ≡ False
                 → elem k (touched pc (regName r)) ≡ False
    k-untouched′ k kf ne (inj₁ t) = magic (ne (touched-flag FK k (regName r) kf t))
    k-untouched′ k kf ne (inj₂ f) = f

    k-untouched : ∀ k → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → elem k (touched pc (regName r)) ≡ False
    k-untouched k kf ne = k-untouched′ k kf ne (bool (elem k (touched pc (regName r))))

    fresh-out : ∀ (m : String) → Fresh m → elem m (touched pc (regName r)) ≡ True → HP.⊥
    fresh-out m fm t = a-nf A (subst Fresh (touched-fresh FK m (regName r) fm t) fm)

    ment-x : ∀ (x : Reg) (o : String) → Fresh (regName x) → elem o (touched pc (regName r)) ≡ True → (c : Bool) → (o == regName x) ≡ c
           → (c || False) ≡ False
    ment-x x o fx t True  c = magic (fresh-out (regName x) fx (subst (λ z → elem z (touched pc (regName r)) ≡ True) (eqS o (regName x) c) t))
    ment-x x o fx t False c = refl

    fresh-unment : ∀ (b : Bind) (x : Reg) → bVal b ≡ RegE x → Fresh (regName x)
                 → any (λ o → bindMentions o b) (touched pc (regName r)) ≡ False
    fresh-unment b x eq fx =
      any-F (λ o → bindMentions o b) (touched pc (regName r))
        (λ o t → trans (cong (mentions o) eq) (ment-x x o fx t (o == regName x) refl))

    fr-inv : ∀ k b → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → FreshRef b ⊎ inv-q (HT._,_ k b) ≡ True → inv-q (HT._,_ k b) ≡ True
    fr-inv k b kf ne (inj₂ t)             = t
    fr-inv k b kf ne (inj₁ (x , eq , fx)) = &&-I (not-I (k-untouched k kf ne)) (not-I (fresh-unment b x eq fx))

    not-ov-k : ∀ k → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → k ∉N ov
    not-ov-k k kf ne = ¬∈→∉ k ov (λ t → T≢F (in-touched k t) (k-untouched k kf ne))

    not-ov-var : ∀ k → flagVar k ∉N ov
    not-ov-var k = ¬∈→∉ (flagVar k) ov (λ t → fresh-out (flagVar k) (k , inj₁ refl) (in-touched (flagVar k) t))

    env1-none : ∀ k → (k ≡ regName r → HP.⊥) → (c : Bool) → okBind pc r e′ ≡ c
              → lookupNM k (if c then bind r e′ env1 else env1) ≡ HM.Nothing → lookupNM k env1 ≡ HM.Nothing
    env1-none k ne True  c n = trans (sym (if-F (bool-ne k (regName r) ne))) (trans (sym (lookup-insert k (regName r) (MkBind r e′) env1)) n)
    env1-none k ne False c n = n

    flag-moved : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → ∀ k q → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥)
               → InVar σ₁ σ₂ k q ⊎ NoP k → InVar σ₁′ σ₂′ k q ⊎ NoP k
    flag-moved σ₂′ fr k q kf ne (inj₁ iv) =
      inj₁ (trans (cong (mod2 (bits (regW q))) (fr (flagVar k) (not-ov-var k)))
                  (trans iv (cong (mod2 (bits (regW q))) (sym (frame r v (regs σ₁) k (not-ov-k k kf ne))))))
    flag-moved σ₂′ fr k q kf ne (inj₂ ())

    flag-old : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n) → ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q
             → (k ≡ regName r → HP.⊥) → (m : HM.Maybe Bind) → lookupNM k (snd st0) ≡ m → lookupNM k env1 ≡ HM.Nothing → InVar σ₁′ σ₂′ k q ⊎ NoP k
    flag-old σ₂′ fr k q kf pq ne HM.Nothing  eq n = flag-moved σ₂′ fr k q kf ne (r-flag K k q kf pq eq)
    flag-old σ₂′ fr k q kf pq ne (HM.Just b) eq n =
      magic (T≢F (fr-inv k b kf ne (KBs k b kf ne eq)) (lookup-filter-out inv-q k (snd st0) b eq n))

    flag-after : ∀ (σ₂′ : St) → (∀ n → n ∉N ov → regs σ₂′ n ≡ regs σ₂ n)
               → (∀ k → keptFlag pc k ≡ True → k ≡ regName r → lookupNM k env′ ≡ HM.Nothing → HP.⊥)
               → ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → lookupNM k env′ ≡ HM.Nothing → InVar σ₁′ σ₂′ k q ⊎ NoP k
    flag-after σ₂′ fr rr k q kf pq n =
      flag-old σ₂′ fr k q kf pq (λ e → rr k kf e n) (lookupNM k (snd st0)) refl (env1-none k (λ e → rr k kf e n) (okBind pc r e′) refl n)

    nothing-just‴ : ∀ {b : Bind} → HM.Nothing ≡ HM.Just b → HP.⊥
    nothing-just‴ ()

    rr-bound : ∀ k → k ≡ regName r → okBind pc r e′ ≡ True → lookupNM k env′ ≡ HM.Nothing → HP.⊥
    rr-bound k e okb n =
      nothing-just‴ (trans (sym (subst (λ z → lookupNM k (if z then bind r e′ env1 else env1) ≡ HM.Nothing) okb n))
                           (trans (lookup-insert k (regName r) (MkBind r e′) env1) (if-T (subst (λ z → (k == z) ≡ True) e (eqS-refl k)))))

    -- Written: both states write r.
    written : (pcVirtual pc (regName r) && okBind pc r e′) ≡ False → OutOK asg (outSet pc r e′ (fst st0))
            → Sim asg σ₁′ σ₂ [] st0 (HT._,_ (outSet pc r e′ (fst st0)) env′)
    written c O =
      sim (Assign r e′ ∷ []) (if-F c) (setReg r v σ₂)
          (xCons (xAssign (trans (hyb-same K e′ (proj₁ (ok-stmt {asg} (Assign r e′) (O (Assign r e′) (subst (In (Assign r e′)) (sym (if-F c)) in-here)) (λ t → a-nf A (ret-fresh r e′ t))) e′ in-here)) he′) fit) xNil)
          (keeps (r-mem K) (write-ok r v (regs σ₁) (r-ok₁ K)) (write-ok r v (regs σ₂) (r-ok₂ K))
                 (λ n nv nf → local r v (regs σ₁) (regs σ₂) n (r-real K n nv nf))
                 (λ n nv na → local r v (regs σ₁) (regs σ₂) n (r-unas K n nv na))
                 (all-bind (setReg r v σ₂) (λ n nn → frame r v (regs σ₂) n nn) (λ a → refl))
                 (flag-after (setReg r v σ₂) (λ n nn → frame r v (regs σ₂) n nn)
                    (λ k kf e n → T≢F (kept-virtual k kf)
                                      (subst (λ z → pcVirtual pc z ≡ False) (sym e)
                                             (proj₂ (ok-stmt {asg} (Assign r e′) (O (Assign r e′) (subst (In (Assign r e′)) (sym (if-F c)) in-here))
                                                       (λ t → a-nf A (ret-fresh r e′ t))) r here)))))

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
                 (all-bind σ₂ (λ n nn → refl) (λ a → refl))
                 (flag-after σ₂ (λ n nn → refl) (λ k kf e n → rr-bound k e (HT.snd (&&-T {pcVirtual pc (regName r)} c)) n)))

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

  setWith-c : ∀ {asg st0 σ₁ σ₂ r e v} (K0 : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
            → (KBs : ∀ k b → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → lookupNM k (snd st0) ≡ HM.Just b → FreshRef b ⊎ invQ (regName r) (HT._,_ k b) ≡ True) → (c : Bool)
            → OutOK asg (fst (if c then copyFlag pc (pset st0 r e) (regName r) else pset st0 r e))
            → Sim asg (setReg r v σ₁) σ₂ [] st0 (if c then copyFlag pc (pset st0 r e) (regName r) else pset st0 r e)
  setWith-c {asg = asg} K0 A h fit KBs False O = SetM.set-sim {asg} K0 A h fit KBs O
  setWith-c {asg = asg} {st0 = st0} {r = r} {e = e} K0 A h fit KBs True O =
    sim-grew (SetM.set-sim {asg} K0 A h fit KBs (out-suf {asg} (copyFlag-suf pc (pset st0 r e) (regName r)) O))
             (copyFlag-step (pset st0 r e) (regName r) (kept (SetM.set-sim {asg} K0 A h fit KBs (out-suf {asg} (copyFlag-suf pc (pset st0 r e) (regName r)) O))) O)

  -- The value a flag would be bound to: once the copies before are done.
  keptBig : Reg → Expr → Bool
  keptBig r e′ = keptFlag pc (regName r) && (not (small e′) || hasMem e′)

  setAfter-sim : ∀ {asg σ₁ σ₂ r e v} (st0 : State) (K0 : Keeps asg (snd st0) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
               → (KBs : ∀ k b → keptFlag pc k ≡ True → (k ≡ regName r → HP.⊥) → lookupNM k (snd st0) ≡ HM.Just b → FreshRef b ⊎ invQ (regName r) (HT._,_ k b) ≡ True)
               → OutOK asg (fst (setAfter pc r e st0)) → Sim asg (setReg r v σ₁) σ₂ [] st0 (setAfter pc r e st0)
  setAfter-sim {asg = asg} {r = r} {e = e} st0 K0 A h fit KBs O = setWith-c {asg = asg} K0 A h fit KBs (keptBig r (substE pc (withSplits pc (snd st0)) e)) O

  setAfter-suf : ∀ (st0 : State) (r : Reg) (e : Expr) → Suf (fst st0) (fst (setAfter pc r e st0))
  setAfter-suf st0 r e = setWith-suf st0 r e (keptBig r (substE pc (withSplits pc (snd st0)) e))

  -- The flags it would lose copied, then the set.
  copies-then : ∀ {asg σ₁ σ₂ r e v} (sa : State) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
              → Σ (Grew asg σ₁ σ₂ sa (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
                  (λ _ → KB (regName r) (snd sa) (invQ (regName r)) (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
              → OutOK asg (fst (setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa)))))
              → Sim asg (setReg r v σ₁) σ₂ [] sa (setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
  copies-then {asg = asg} sa A h fit (g , kb) O = grew-sim g (setAfter-sim {asg = asg} _ (Grew′.kept g) A h fit kb O)

  -- What invalidate keeps, it keeps of what reads alike.
  inv-resp : ∀ (rn : String) k b b′ → Alike (bVal b′) (bVal b) → invQ rn (HT._,_ k b′) ≡ True → invQ rn (HT._,_ k b) ≡ True
  inv-resp rn k b b′ al t =
    trans (cong (λ L → notElem k (touched pc rn) && not (any (λ o → elem o L) (touched pc rn))) (sym (proj₁ al))) t

  -- Set to itself: nothing.
  self-sim : ∀ {asg σ₁ σ₂ r e v} (sa : State) (K : Keeps asg (snd sa) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
           → (m : HM.Maybe Reg) → regNamed (substE pc (withSplits pc (snd sa)) e) ≡ m → selfSet pc r m ≡ True
           → Sim asg (setReg r v σ₁) σ₂ [] sa sa
  self-sim sa K A h fit HM.Nothing  eq ()
  self-sim {asg = asg} {σ₁ = σ₁} {σ₂ = σ₂} {r = r} {e = e} {v = v} sa K A h fit (HM.Just r₂) eq t =
    sim [] refl σ₂ xNil
      (keeps-σ₁ K (setReg r v σ₁)
         (λ n → write-self r (regs σ₁) v n (r-ok₁ K) fit
                  (Self.held {asg} {sa} K A h r₂ (regNamed-just _ r₂ eq) (proj₁ (selfSetJ r r₂ t)) (proj₂ (selfSetJ r r₂ t))))
         (λ a → refl) (write-ok r v (regs σ₁) (r-ok₁ K)))

  assign-c : ∀ {asg σ₁ σ₂ r e v} (sa : State) (K : Keeps asg (snd sa) σ₁ σ₂) (A : InAssign asg r e) (h : ev σ₁ e ≡ just v) (fit : Fits r)
           → (c : Bool) → selfSet pc r (regNamed (substE pc (withSplits pc (snd sa)) e)) ≡ c
           → OutOK asg (fst (if c then sa else setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa)))))
           → Sim asg (setReg r v σ₁) σ₂ [] sa (if c then sa else setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))))
  assign-c {asg = asg} {r = r} {e = e} sa K A h fit True  c O = self-sim {asg = asg} sa K A h fit (regNamed (substE pc (withSplits pc (snd sa)) e)) refl c
  assign-c {asg = asg} {r = r} {e = e} sa K A h fit False c O =
    copies-then {asg = asg} sa A h fit
      (keepBut-kb (regName r) sa (invQ (regName r)) (inv-resp (regName r)) K
         (out-suf {asg} (setAfter-suf (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))) r e) O))
      O

  -- An assignment of the input, propagated.
  assign-sim : ∀ {asg σ₁ σ₂ r e v} (sa : State) → Keeps asg (snd sa) σ₁ σ₂ → InAssign asg r e → ev σ₁ e ≡ just v → Fits r
             → OutOK asg (fst (stepSet pc sa r e)) → Sim asg (setReg r v σ₁) σ₂ [] sa (stepSet pc sa r e)
  assign-sim {asg = asg} {r = r} {e = e} sa K A h fit O = assign-c {asg = asg} sa K A h fit (selfSet pc r (regNamed (substE pc (withSplits pc (snd sa)) e))) refl O
