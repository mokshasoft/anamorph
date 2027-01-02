-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bits.Live, which agda2hs compiles.)
--
-- One statement, and a list of them, as Flow.Bits.Live's stepB and backB
-- leave them: from two states alike on what is asked before, what the
-- statement does in the one, what is left of it does in the other, the
-- same seen, to states alike on what is asked after.
--
-- In a file where a name overlaps itself alone (Flat).
module Anamorph.Flow.Bits.Step where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; _^_; ⊥)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (fromMaybe)
open import Haskell.Prim.List using (map)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂; subst)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Bits.Asks
open import Anamorph.Flow.Bits.Live
open import Anamorph.Flow.Bits.Sound using (Alike; AskOn; needs-ok; NN)
open import Anamorph.Flow.Bits.Trim using (as; runs; trim-ok; typ; val)
open import Anamorph.Flow.Live using (callBefore)
open import Anamorph.Flow.Live.Agree using (Agree; agree)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem hiding (done)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval using (SameOn)
open import Anamorph.Flow.Sem.Laws using (storeAt-same)
open import Anamorph.Flow.Target
open import Anamorph.IR.Expr
open import Anamorph.IR.Range using (range; widthOf-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing
open import Anamorph.Prim using (leI)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; eqS; eqS-refl; if-F; if-T; ∈-here; ∈-there; ∈-∷)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Mask

-- A file where a name overlaps itself alone: a write leaves every other
-- name, decides its own from nothing, and bits alike written are bits alike
-- there.
record Flat (cfg : LiveCfg) (RF : RegFile cfg) : Set where
  open RegFile RF
  field
    apart : ∀ r n → (n == regName r) ≡ False → n ∉N lcOverlaps cfg (regName r)
    own   : ∀ r v ρ ρ′ → write r v ρ (regName r) ≡ write r v ρ′ (regName r)
    bitsW : ∀ r v v′ ρ ρ′ m → Fits r → v ℕ.< 2 ^ bits (regW r) → v′ ℕ.< 2 ^ bits (regW r) → On m v v′
          → On m (mod2 64 (write r v ρ (regName r))) (mod2 64 (write r v′ ρ′ (regName r)))

on-trans : ∀ a {x y z} → AskOn a x y → AskOn a y z → AskOn a x z
on-trans Every    p q = trans p q
on-trans (Only m) p q i t = trans (p i t) (q i t)

-- A name deleted, the others stay.
delete-other : ∀ (k n : String) (l : LiveB) → (n == k) ≡ False → lookupNM n (deleteNM k l) ≡ lookupNM n l
delete-other k n []              h = refl
delete-other k n ((j HT., a) ∷ l) h = by (bool (j == k)) (bool (n == j))
  where
  ih = delete-other k n l h
  none : ∀ {A : Set} → True ≡ False → A
  none ()
  by : (j == k) ≡ True ⊎ (j == k) ≡ False → (n == j) ≡ True ⊎ (n == j) ≡ False
     → lookupNM n (deleteNM k ((j HT., a) ∷ l)) ≡ lookupNM n ((j HT., a) ∷ l)
  by (inj₁ t) (inj₁ u) = none (trans (sym u) (trans (cong (n ==_) (eqS j k t)) h))
  by (inj₁ t) (inj₂ u) = trans (cong (lookupNM n) (if-F (cong not t))) (trans ih (sym (if-F u)))
  by (inj₂ f) (inj₁ u) = trans (cong (lookupNM n) (if-T (cong not f))) (trans (if-T u) (sym (if-T u)))
  by (inj₂ f) (inj₂ u) = trans (cong (lookupNM n) (if-T (cong not f))) (trans (if-F u) (trans ih (sym (if-F u))))

key-in : ∀ n (l : LiveB) a → lookupNM n l ≡ HM.Just a → n ∈N keysNM l
key-in n ((j HT., b) ∷ l) a h = by (bool (n == j))
  where
  by : (n == j) ≡ True ⊎ (n == j) ≡ False → n ∈N (j ∷ keysNM l)
  by (inj₁ t) = subst (λ z → n ∈N (z ∷ keysNM l)) (eqS n j t) (∈-here n (keysNM l))
  by (inj₂ f) = ∈-there n j (keysNM l) (key-in n l a (trans (sym (if-F f)) h))

mask-nn : ∀ a → NN (maskAsk a)
mask-nn Every            = tt
mask-nn (Only (+ m))     = tt
mask-nn (Only -[1+ m ])  = tt

module BitSteps (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (FL : Flat cfg RF) where
  open RegFile RF
  open Flat FL
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd′ using (call-cut; call-exec; callReads; CallGives; CallKills; CallsOK; CallSpec; cutC; g-mem; g-ok₁; g-ok₂; g-regs
                                   ; after-or; liveAfter; own-name; own-reads; params-same; resNames; resRegs; sees; std-name; std-reads; stepC)
  module O = Run cfg F RF Wd′

  -- Alike on what is asked, memory the same, both states that can be.
  record AgreeB (l : LiveB) (σ τ : St) : Set where
    constructor agreeB
    field
      asks : Alikes l σ τ
      memB : SameMem σ τ
      okB₁ : Ok (regs σ)
      okB₂ : Ok (regs τ)
  open AgreeB public

  record OutB (τ : St) (s : Stmt) (e : List Event) (l : LiveB) (σ′ : St) : Set where
    constructor outB-ok
    field
      τ′   : St
      runB : O.Exec1 τ s τ′ e
      agrB : AgreeB l σ′ τ′

  -- -------------------------------------------------------------------------
  -- A register write

  ask-nn : ∀ r l → NN (askSet cfg r l)
  ask-nn r l = by (bool (lcIO cfg (regName r)))
    where
    by : lcIO cfg (regName r) ≡ True ⊎ lcIO cfg (regName r) ≡ False → NN (askSet cfg r l)
    by (inj₁ t) = subst NN (sym (if-T t)) tt
    by (inj₂ f) = subst NN (sym (if-F f)) (mask-nn (askAt (regName r) l))

  -- What is written alike as asked reads alike as asked after.
  written : ∀ r a {v v′} ρ ρ′ → Fits r → v ℕ.< 2 ^ bits (regW r) → v′ ℕ.< 2 ^ bits (regW r) → AskOn (maskAsk a) v v′
          → AskEq a (write r v ρ (regName r)) (write r v′ ρ′ (regName r))
  written r Every           ρ ρ′ f lt lt′ refl = own r _ ρ ρ′
  written r (Only (+ m))    ρ ρ′ f lt lt′ p    = bitsW r _ _ ρ ρ′ m f lt lt′ p
  written r (Only -[1+ m ]) ρ ρ′ f lt lt′ refl = own r _ ρ ρ′

  set-written : ∀ r l {v v′} ρ ρ′ → Fits r → v ℕ.< 2 ^ bits (regW r) → v′ ℕ.< 2 ^ bits (regW r) → AskOn (askSet cfg r l) v v′
              → AskEq (askAt (regName r) l) (write r v ρ (regName r)) (write r v′ ρ′ (regName r))
  set-written r l {v} {v′} ρ ρ′ f lt lt′ p = by (bool (lcIO cfg (regName r)))
    where
    by : lcIO cfg (regName r) ≡ True ⊎ lcIO cfg (regName r) ≡ False
       → AskEq (askAt (regName r) l) (write r v ρ (regName r)) (write r v′ ρ′ (regName r))
    by (inj₁ t) = same-ask (askAt (regName r) l)
                    (trans (own r v ρ ρ′) (cong (λ z → write r z ρ′ (regName r)) (subst (λ a → AskOn a v v′) (if-T t) p)))
    by (inj₂ u) = written r (askAt (regName r) l) ρ ρ′ f lt lt′ (subst (λ a → AskOn a v v′) (if-F u) p)

  assign-sim : ∀ r e l {σ τ σ′ ev} → e ∶ regW r
             → AgreeB (addNeed (needs (trim e (askSet cfg r l)) (askSet cfg r l)) (deleteNM (regName r) l)) σ τ
             → Exec1 σ (Assign r e) σ′ ev → OutB τ (Assign r (trim e (askSet cfg r l))) ev l σ′
  assign-sim r e l {σ} {τ} te ag (xAssign {v = v} h f) =
    outB-ok (O.setReg r v′ τ) (xAssign h′ f) (agreeB after (memB ag) (write-ok r v (regs σ) (okB₁ ag)) (write-ok r v′ (regs τ) (okB₂ ag)))
    where
    ask = askSet cfg r l
    nn  = ask-nn r l
    lf  = trim-ok F σ e ask te nn h
    pr  = need-alike {σ} {τ} (needs (trim e ask) ask) (deleteNM (regName r) l) (asks ag)
    nd  = needs-ok F σ τ (memB ag) (trim e ask) ask nn (proj₁ pr) (runs lf)
    v′  = proj₁ nd
    h′  = proj₁ (proj₂ nd)
    te′ : trim e ask ∶ regW r
    te′ = subst (trim e ask ∶_) (widthOf-sound te) (typ lf)
    after : Alikes l (setReg r v σ) (O.setReg r v′ τ)
    after n = by (bool (n == regName r))
      where
      by : (n == regName r) ≡ True ⊎ (n == regName r) ≡ False → AskEq (askAt n l) (write r v (regs σ) n) (write r v′ (regs τ) n)
      by (inj₁ t) = subst (λ k → AskEq (askAt k l) (write r v (regs σ) k) (write r v′ (regs τ) k)) (sym (eqS n (regName r) t))
                      (set-written r l (regs σ) (regs τ) f (range (mach F σ) te h) (range (mach F τ) te′ h′)
                        (on-trans ask (as lf) (proj₂ (proj₂ nd))))
      by (inj₂ u) = subst₂′ (sym (frame r v (regs σ) n (apart r n u))) (sym (frame r v′ (regs τ) n (apart r n u)))
                      (subst (λ m → AskEq (fromMaybe (Only (+ 0)) m) (regs σ n) (regs τ n)) (delete-other (regName r) n l u) (proj₂ pr n))
        where subst₂′ : ∀ {a x y x′ y′} → x ≡ x′ → y ≡ y′ → AskEq a x y → AskEq a x′ y′
              subst₂′ refl refl q = q

  -- -------------------------------------------------------------------------
  -- Expressions asked whole

  whole-ev : ∀ e l {σ τ v} → Alikes (addNeed (needs e Every) l) σ τ → SameMem σ τ → evalS σ e ≡ just v → (O.evalS τ e ≡ just v) × Alikes l σ τ
  whole-ev e l {σ} {τ} h m ev with need-alike {σ} {τ} (needs e Every) l h
  ... | al , rest with needs-ok F σ τ m e Every tt al ev
  ...   | _ , ev′ , refl = ev′ , rest

  store-sim : ∀ a e l {σ τ σ′ ev} → AgreeB (wholeE (a ∷ e ∷ []) l) σ τ → Exec1 σ (Store a e) σ′ ev → OutB τ (Store a e) ev l σ′
  store-sim a e l {σ} {τ} ag (xStore {x = x} {v = v} ea ee) =
    let (ea′ , r₁) = whole-ev a (addNeed (needs e Every) l) (asks ag) (memB ag) ea
        (ee′ , r₂) = whole-ev e l r₁ (memB ag) ee
    in outB-ok _ (xStore ea′ ee′) (agreeB r₂ (λ y → storeAt-same cp (bytes σ) (bytes τ) (memB ag) (bits (widthOf e)) x v y) (okB₁ ag) (okB₂ ag))

  -- -------------------------------------------------------------------------
  -- A call

  live : LiveB → NameSet
  live l = fromListN (keysNM l)

  -- The results set alike, of a name that is one or was alike before.
  put-alike : ∀ σc τc rs σ τ n → (∀ x → In x rs → regs σc (regName (resReg x)) ≡ regs τc (regName (resReg x)))
            → n ∈N resNames rs ⊎ regs σ n ≡ regs τ n → regs (putRes σc rs σ) n ≡ regs (putRes τc rs τ) n
  put-alike σc τc []       σ τ n h (inj₂ e) = e
  put-alike σc τc (x ∷ rs) σ τ n h c = put-alike σc τc rs _ _ n (λ y i → h y (in-there i)) (by c)
    where
    N = regName (resVar x)
    S T : St
    S = st (write (resVar x) (resVal σc x) (regs σ)) (bytes σ)
    T = st (write (resVar x) (resVal τc x) (regs τ)) (bytes τ)
    hit : n ≡ N → regs S n ≡ regs T n
    hit refl = trans (own (resVar x) (resVal σc x) (regs σ) (regs τ))
                     (cong (λ v → write (resVar x) v (regs τ) N) (resVal-eq σc τc x (h x in-here)))
    by′ : n ≡ N ⊎ n ∈N resNames rs → n ∈N resNames rs ⊎ regs S n ≡ regs T n
    by′ (inj₁ e) = inj₂ (hit e)
    by′ (inj₂ i) = inj₁ i
    by : n ∈N resNames (x ∷ rs) ⊎ regs σ n ≡ regs τ n → n ∈N resNames rs ⊎ regs S n ≡ regs T n
    by (inj₁ i) = by′ (∈-∷ n N (resNames rs) i)
    by (inj₂ e) = inj₂ (trans (local (resVar x) (resVal σc x) (regs σ) (regs τ) n e)
                              (cong (λ v → write (resVar x) v (regs τ) n) (resVal-eq σc τc x (h x in-here))))

  res-in : ∀ x rs → In x rs → regName (resReg x) ∈N resRegs rs
  res-in x (x ∷ rs) in-here      = ∈-here (regName (resReg x)) (resRegs rs)
  res-in x (y ∷ rs) (in-there i) = ∈-there (regName (resReg x)) (regName (resReg y)) (resRegs rs) (res-in x rs i)

  call-after : ∀ {c rs σ τ σ′ τ′} l → CallGives c rs σ τ σ′ τ′
             → (∀ n → n ∈N live l → n ∈N resNames rs ⊎ CallKills c n ⊎ regs σ n ≡ regs τ n)
             → Alikes l (afterCall rs σ′) (O.afterCall rs τ′)
  call-after {c} {rs} {σ} {τ} {σ′} {τ′} l g nm n = by (lookupNM n l) refl
    where
    from : n ∈N resNames rs ⊎ CallKills c n ⊎ regs σ n ≡ regs τ n → n ∈N resNames rs ⊎ regs σ′ n ≡ regs τ′ n
    from (inj₁ r) = inj₁ r
    from (inj₂ k) = inj₂ (g-regs g n (inj₂ k))
    by : ∀ m → lookupNM n l ≡ m → AskEq (fromMaybe (Only (+ 0)) m) (regs (afterCall rs σ′) n) (regs (O.afterCall rs τ′) n)
    by HM.Nothing  _ = no-ask (Only (+ 0)) refl {regs (afterCall rs σ′) n} {regs (O.afterCall rs τ′) n}
    by (HM.Just a) e = same-ask a (put-alike σ′ τ′ rs σ′ τ′ n (λ x i → g-regs g (regName (resReg x)) (inj₁ (res-in x rs i)))
                                     (from (nm n (key-in n l a e))))

  before : Expr → Conv → List Arg → List Res → LiveB → NameSet
  before t c args rs l = callBefore cfg c (liveAfter rs (live l)) t args

  sets : ∀ {t c args rs l σ τ} → AgreeB (wholeS (before t c args rs l)) σ τ → Agree cfg RF (before t c args rs l) σ τ
  sets {t} {c} {args} {rs} {l} {σ} {τ} ag = agree (whole-alike {σ} {τ} (before t c args rs l) (asks ag)) (memB ag) (okB₁ ag) (okB₂ ag)

  reads : ∀ t c args rs l {σ τ} → Agree cfg RF (before t c args rs l) σ τ → SameOn (callReads t c args) σ τ
  reads t (Std ks) args rs l = std-reads t ks args rs (live l)
  reads t (Own ks) args rs l = own-reads t ks args rs (live l)

  names : ∀ t c args rs l {σ τ} → Agree cfg RF (before t c args rs l) σ τ → ∀ n → n ∈N live l
        → n ∈N resNames rs ⊎ CallKills c n ⊎ regs σ n ≡ regs τ n
  names t (Std ks) args rs l a n i = std-name t ks args rs (live l) a n (after-or rs (live l) n i)
  names t (Own ks) args rs l a n i = own-name t ks args rs (live l) a n (after-or rs (live l) n i)

  call-sim : ∀ t c args rs l {σ τ σ′ ev} → CallSpec t c args rs → AgreeB (wholeS (before t c args rs l)) σ τ
           → Exec1 σ (Call t c args rs) σ′ ev → OutB τ (Call t c args rs) ev l σ′
  call-sim t c args rs l {σ} {τ} cs ag (xCall {σ′ = σ′} {tv = tv} {avs = avs} {ev = ev} et ea d fs) = go (stepC cs et so (memB ag) (okB₁ ag) (okB₂ ag) d)
    where
    sa = sets {t} {c} {args} {rs} {l} ag
    so = reads t c args rs l sa
    go : Σ St (λ τ′ → World.done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c τ τ′ ev HT.× CallGives c rs σ τ σ′ τ′)
       → OutB τ (Call t c args rs) ev l (afterCall rs σ′)
    go (τ′ , (d′ HT., g)) =
      outB-ok (O.afterCall rs τ′)
        (call-exec t c args rs rs (λ n u → so n (sees cs n u)) (memB ag) et ea
          (subst (λ vs → World.done Wd′ tv (callGs cfg tv args avs) vs c τ τ′ ev) (params-same {σ} {τ} t c args so et ea) d′) fs)
        (agreeB (call-after l g (names t c args rs l sa))
          (λ x → trans (cong (λ b → b x) (put-bytes σ′ rs σ′)) (trans (g-mem g x) (sym (cong (λ b → b x) (put-bytes τ′ rs τ′)))))
          (put-ok σ′ rs σ′ (g-ok₁ g)) (put-ok τ′ rs τ′ (g-ok₂ g)))

  -- -------------------------------------------------------------------------
  -- Every statement

  left : Stmt → LiveB → Stmt
  left (Assign r e) l = Assign r (trim e (askSet cfg r l))
  left s            l = s

  lv : Stmt → LiveB → LiveB
  lv s l = HT.snd (stepB cfg s ([] HT., l))

  step-is : ∀ s acc l → stepB cfg s (acc HT., l) ≡ ((left s l ∷ acc) HT., lv s l)
  step-is (Assign r e)            acc l = refl
  step-is (Store a e)             acc l = refl
  step-is Ret                     acc l = refl
  step-is (Call t c args rs)      acc l = refl
  step-is (Goto g)                acc l = refl
  step-is (IfGoto c g)            acc l = refl
  step-is (Switch e ts)           acc l = refl
  step-is (Intrinsic x)           acc l = refl
  step-is (Comment x)             acc l = refl
  step-is (Todo x ReadsAny)       acc l = refl
  step-is (Todo x (ReadsRegs rs)) acc l = refl

  step-sim : ∀ s l {σ τ σ′ ev} → CallsOK s → AgreeB (lv s l) σ τ → Exec1 σ s σ′ ev → OutB τ (left s l) ev l σ′
  step-sim (Assign r e)       l te ag x = assign-sim r e l te ag x
  step-sim (Store a e)        l _  ag x = store-sim a e l ag x
  step-sim (Call t c args rs) l cs ag x = call-sim t c args rs l cs ag x
  step-sim (Comment x)        l _  ag xComment   = outB-ok _ xComment ag
  step-sim (Intrinsic x)      l _  ag xIntrinsic = outB-ok _ xIntrinsic ag

  step-cut : ∀ s l {σ τ ev} → CallsOK s → AgreeB (lv s l) σ τ → Cut1 σ s ev → O.Cut1 τ (left s l) ev
  step-cut (Call t c args rs) l {σ} {τ} cs ag (xCallCut et ea k) =
    let sa = sets {t} {c} {args} {rs} {l} ag
        so = reads t c args rs l sa
    in call-cut t c args rs (λ n u → so n (sees cs n u)) (memB ag) et ea (params-same {σ} {τ} t c args so et ea) (cutC cs et so (memB ag) (okB₁ ag) (okB₂ ag) k)
