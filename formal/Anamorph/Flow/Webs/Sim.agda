-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Flow.Webs's renaming refines what a function means,
-- with its calls' results (Flow.Sem): a statement, a block, and the
-- runs of the blocks. The output's state is related to the input's by what
-- is known of each name (WR): the name of the output that holds its value,
-- or its low bits.
module Anamorph.Flow.Webs.Sim where

open import Haskell.Prelude using (Bool; True; False; String; Integer; fst; snd; _&&_; _||_; not; _==_; elem)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (fromMaybe)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _^_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst; subst₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)
open import Anamorph.Flow.Target using (byAddr; lcSigs; LiveCfg)
open import Anamorph.Flow.FixCall using (paramRegsRd)
open import Anamorph.Flow.Sem.Params using (params-same-at)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Laws using (storeAt-same)
open import Anamorph.Flow.Sem.Eval using (>>=-cong; map-cong; module Ops; load-eq)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; eqS; eqS-refl; &&-T; &&-I; T≢F)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Flow.Webs
open import Anamorph.Flow.Webs.Facts

-- ---------------------------------------------------------------------------
-- What a fact says

Holds : String → Fact → St → St → Set
Holds x (Full n)   σ τ = regs τ n ≡ regs σ x
Holds x (Part n w) σ τ = mod2 (bits w) (regs τ n) ≡ mod2 (bits w) (regs σ x)
Holds x Gone       σ τ = ⊤

-- Registers alike at their widths.
AtW : List Reg → St → St → Set
AtW rs σ τ = ∀ r → In r rs → mod2 (bits (regW r)) (regs σ (regName r)) ≡ mod2 (bits (regW r)) (regs τ (regName r))

IsOwn : Conv → Set
IsOwn (Std _) = ⊥
IsOwn (Own _) = ⊤

sel-by : ∀ (z : Bool) {p q p′ q′ : Maybe ℕ} → p ≡ p′ → q ≡ q′ → (if z then p else q) ≡ (if z then p′ else q′)
sel-by True  h _ = h
sel-by False _ h = h

module WebsSim (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (wc : WebCfg) where
  open RegFile RF
  open Run cfg F RF Wd
  open Graph cfg F RF Wd

  -- What a call sees: memory, what else it reads (of the input's target),
  -- and for a helper with its own convention the machine's registers.
  Sees : Expr → Conv → St → St → Set
  Sees t c σ τ = SameMem σ τ × AtW (wcCallRd wc t) σ τ × (IsOwn c → AtW (wcRegs wc) σ τ)

  -- What a call gives from two states it sees alike.
  record WebGives (c : Conv) (σ′ τ′ : St) : Set where
    constructor web-gives
    field
      wg-give : ∀ n → elem n (wcClob wc c) ≡ True → regs σ′ n ≡ regs τ′ n
      wg-mem  : SameMem σ′ τ′
  open WebGives public

  -- The premises: the variables' file, and the world.
  record WebWorld : Set where
    field
      -- a write changes its own name alone
      w-frame : ∀ r v ρ n → (n ≡ regName r → ⊥) → write r v ρ n ≡ ρ n
      w-ok    : ∀ {tv gs avs c σ σ′ e} → done Wd tv gs avs c σ σ′ e → Ok (regs σ) → Ok (regs σ′)
      -- a call changes only what its convention clobbers
      w-keep  : ∀ {tv gs avs c σ σ′ e} → done Wd tv gs avs c σ σ′ e → ∀ n → elem n (wcClob wc c) ≡ False → regs σ′ n ≡ regs σ n
      -- and, done from a state, is done from one that it sees alike, giving
      -- what it clobbers, and memory, alike; and a cut inside it alike
      w-step  : ∀ {t tv gs avs c σ τ σ′ e} → Sees t c σ τ → Ok (regs τ) → done Wd tv gs avs c σ σ′ e
              → Σ St (λ τ′ → done Wd tv gs avs c τ τ′ e × WebGives c σ′ τ′)
      w-cut   : ∀ {t tv gs avs c σ τ e} → Sees t c σ τ → Ok (regs τ) → cut Wd tv gs avs c σ e → cut Wd tv gs avs c τ e
      -- the webs' signatures are the program's
      w-sigs  : wcSigs wc ≡ lcSigs cfg

  record WR (m : Facts) (σ τ : St) : Set where
    field
      r-mem  : SameMem σ τ
      r-ok₁  : Ok (regs σ)
      r-ok₂  : Ok (regs τ)
      r-fact : ∀ x → Holds x (factOf m x) σ τ
  open WR public

  -- -------------------------------------------------------------------------
  -- Reads

  rd-by : ∀ {σ τ} (x : String) (w : W) (f : Fact) → Holds x f σ τ → okFact w f ≡ True
        → mod2 (bits w) (regs σ x) ≡ mod2 (bits w) (regs τ (nameFact x f))
  rd-by x w (Full n)   h ok = cong (mod2 (bits w)) (sym h)
  rd-by {σ} {τ} x w (Part n v) h ok = subst (λ u → mod2 (bits u) (regs σ x) ≡ mod2 (bits u) (regs τ n)) (eqW-sound v w ok) (sym h)
  rd-by x w Gone       h ()

  wid-ren : ∀ (m : Facts) (e : Expr) → widthOf (renE m e) ≡ widthOf e
  wid-ren m (Const w k)   = refl
  wid-ren m (RegE r)      = refl
  wid-ren m (MemE w a)    = refl
  wid-ren m (Bin o a b)   = wid-ren m a
  wid-ren m (Shift o a b) = wid-ren m a
  wid-ren m (Rel o a b)   = refl
  wid-ren m (Logic o a b) = refl
  wid-ren m (Not a)       = refl
  wid-ren m (Un o a)      = wid-ren m a
  wid-ren m (ZExt w a)    = refl
  wid-ren m (SExt w a)    = refl
  wid-ren m (Trunc w a)   = refl
  wid-ren m (Sel c a b)   = wid-ren m a
  wid-ren m (Unk w s)     = refl

  &&-l : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True
  &&-l h = HT.fst (&&-T h)

  &&-r : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
  &&-r h = HT.snd (&&-T h)

  module Ev {m : Facts} {σ τ : St} (R : WR m σ τ) where
    private
      module E₁ = Meaning (mach F σ)
      module E₂ = Meaning (mach F τ)
    open Ops F σ τ

    ld : ∀ w x → E₁.load w x ≡ E₂.load w x
    ld = load-eq F σ τ (r-mem R)

    ev : ∀ e → okE m e ≡ True → E₁.eval e ≡ E₂.eval (renE m e)
    ev (Const w k)   ok = refl
    ev (RegE r)      ok = cong just (rd-by (regName r) (regW r) (factOf m (regName r)) (r-fact R (regName r)) ok)
    ev (MemE w a)    ok =
      trans (cong (map (λ x → mod2 (bits w) (E₁.load (bits w) x))) (ev a ok))
            (map-cong (E₂.eval (renE m a)) (λ x → cong (mod2 (bits w)) (ld (bits w) x)))
    ev (Bin o a b)   ok =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₁.binOp o (bits (widthOf a)) x y) (ev a (&&-l ok)) (ev b (&&-r ok)))
            (>>=-cong (E₂.eval (renE m a)) (λ x → >>=-cong (E₂.eval (renE m b))
              (λ y → trans (binOp-eq o (bits (widthOf a)) x y) (cong (λ u → E₂.binOp o (bits u) x y) (sym (wid-ren m a))))))
    ev (Shift o a c) ok =
      trans (cong₂ (λ p q → p >>= λ x → map (E₁.shOp o (bits (widthOf a)) x) q) (ev a (&&-l ok)) (ev c (&&-r ok)))
            (cong (λ u → E₂.eval (renE m a) >>= λ x → map (E₂.shOp o (bits u) x) (E₂.eval (renE m c))) (sym (wid-ren m a)))
    ev (Rel o a b)   ok =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₁.bool (E₁.relOp o (bits (widthOf a)) x y)) (ev a (&&-l ok)) (ev b (&&-r ok)))
            (>>=-cong (E₂.eval (renE m a)) (λ x → >>=-cong (E₂.eval (renE m b))
              (λ y → trans (cong (map E₂.bool) (relOp-eq o (bits (widthOf a)) x y))
                           (cong (λ u → map E₂.bool (E₂.relOp o (bits u) x y)) (sym (wid-ren m a))))))
    ev (Logic LAnd a b) ok =
      cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then map (λ y → E₁.bool (E₁.nonzero y)) q else just 0) (ev a (&&-l ok)) (ev b (&&-r ok))
    ev (Logic LOr a b) ok =
      cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) q) (ev a (&&-l ok)) (ev b (&&-r ok))
    ev (Not a)       ok = cong (map (λ x → E₁.bool (x ℕ.≡ᵇ 0))) (ev a ok)
    ev (Un o a)      ok =
      trans (cong (λ p → p >>= E₁.unOp o (bits (widthOf a))) (ev a ok))
            (trans (>>=-cong (E₂.eval (renE m a)) (unOp-eq o (bits (widthOf a))))
                   (cong (λ u → E₂.eval (renE m a) >>= E₂.unOp o (bits u)) (sym (wid-ren m a))))
    ev (ZExt w a)    ok = ev a ok
    ev (SExt w a)    ok =
      trans (cong (map (Anamorph.Word.sext (bits (widthOf a)) (bits w))) (ev a ok))
            (cong (λ u → map (Anamorph.Word.sext (bits u) (bits w)) (E₂.eval (renE m a))) (sym (wid-ren m a)))
    ev (Trunc w a)   ok =
      trans (cong (map (Anamorph.Word.trunc (bits (widthOf a)) (bits w))) (ev a ok))
            (cong (λ u → map (Anamorph.Word.trunc (bits u) (bits w)) (E₂.eval (renE m a))) (sym (wid-ren m a)))
    ev (Sel c a b)   ok =
      trans (cong (λ p → p >>= λ v → if E₁.nonzero v then E₁.eval a else E₁.eval b) (ev c (&&-l {okE m c} ok)))
            (>>=-cong (E₂.eval (renE m c)) (λ v → sel-by (E₁.nonzero v) (ev a (&&-l {okE m a} (&&-r {okE m c} ok))) (ev b (&&-r {okE m a} (&&-r {okE m c} ok)))))
    ev (Unk w s)     ok = refl

  -- -------------------------------------------------------------------------
  -- What holds, moved to the next states

  hm-n : ∀ {σ τ σ′ τ′} (k n : String) (f : Fact) → targets n f ≡ False
       → (∀ t → (t == n) ≡ False → regs τ′ t ≡ regs τ t) → regs σ′ k ≡ regs σ k
       → Holds k f σ τ → Holds k f σ′ τ′
  hm-n k n (Full t)   tf eτ eσ h = trans (eτ t tf) (trans h (sym eσ))
  hm-n k n (Part t w) tf eτ eσ h = trans (cong (mod2 (bits w)) (eτ t tf)) (trans h (sym (cong (mod2 (bits w)) eσ)))
  hm-n k n Gone       tf eτ eσ h = tt

  at-part : ∀ (ks : List String) (t : String) (w : W) → anyTargets ks (Part t w) ≡ elem t ks
  at-part []       t w = refl
  at-part (j ∷ ks) t w = cong (λ z → (t == j) || z) (at-part ks t w)

  hm-ks : ∀ {σ τ σ′ τ′} (k : String) (ks : List String) (f : Fact) → anyTargets ks f ≡ False
        → (∀ t → elem t ks ≡ False → regs τ′ t ≡ regs τ t) → regs σ′ k ≡ regs σ k
        → Holds k f σ τ → Holds k f σ′ τ′
  hm-ks k ks (Full t)   af eτ eσ h = trans (eτ t (trans (sym (at-full ks t)) af)) (trans h (sym eσ))
  hm-ks k ks (Part t w) af eτ eσ h =
    trans (cong (mod2 (bits w)) (eτ t (trans (sym (at-part ks t w)) af))) (trans h (sym (cong (mod2 (bits w)) eσ)))
  hm-ks k ks Gone       af eτ eσ h = tt

  -- A register the output has under its own name, at its width.
  same-at : ∀ {σ τ} (x : String) (w : W) (f : Fact) → sameAt x w f ≡ True → Holds x f σ τ
          → mod2 (bits w) (regs σ x) ≡ mod2 (bits w) (regs τ x)
  same-at {σ} {τ} x w (Full n)   s h = cong (mod2 (bits w)) (sym (trans (cong (regs τ) (sym (eqS n x s))) h))
  same-at {σ} {τ} x w (Part n v) s h =
    subst (λ u → mod2 (bits u) (regs σ x) ≡ mod2 (bits u) (regs τ x)) (eqW-sound v w (&&-r {n == x} s))
          (sym (trans (cong (λ z → mod2 (bits v) (regs τ z)) (sym (eqS n x (&&-l {n == x} s)))) h))
  same-at x w Gone () h

  sees-at : ∀ {m σ τ} (rs : List Reg) → WR m σ τ → sees m rs ≡ True → AtW rs σ τ
  sees-at {m} (r ∷ rs) R s .r in-here = same-at (regName r) (regW r) (factOf m (regName r)) (&&-l {sameAt (regName r) (regW r) (factOf m (regName r))} s) (r-fact R (regName r))
  sees-at {m} (r ∷ rs) R s q (in-there i) = sees-at rs R (&&-r {sameAt (regName r) (regW r) (factOf m (regName r))} s) q i

  -- What a statement asks of the input: an assignment typed.
  STyped : Stmt → Set
  STyped (Assign r e)     = e ∶ regW r
  STyped (Store _ _)      = ⊤
  STyped Ret              = ⊤
  STyped (Call _ _ _ _)   = ⊤
  STyped (Goto _)         = ⊤
  STyped (IfGoto _ _)     = ⊤
  STyped (Switch _ _)     = ⊤
  STyped (Intrinsic _)    = ⊤
  STyped (Comment _)      = ⊤
  STyped (Todo _ _)       = ⊤

  AllTyped : List Stmt → Set
  AllTyped ss = ∀ s → In s ss → STyped s

  -- A web's name fits as its register does: the same width.
  WebFits : Set
  WebFits = ∀ a i r → Fits r → Fits (MkReg (wcDef wc a i (regName r)) (regW r))

  module Steps (WW : WebWorld) (WF : WebFits) where
    open WebWorld WW

    ne-name : ∀ (k x : String) → (k == x) ≡ False → k ≡ x → ⊥
    ne-name k x f e = magic (eqS-F k x f e)

    -- A definition of r, held by n.
    asg-k : ∀ {m σ τ} (r : Reg) (n : String) (v : ℕ) → WR m σ τ → v < 2 ^ bits (regW r) → Fits r → Fits (MkReg n (regW r)) → (k : String)
          → AS (regName r) n (regW r) m k
          → Holds k (factOf (assignF (regName r) n (regW r) m) k) (setReg r v σ) (setReg (MkReg n (regW r)) v τ)
    asg-k {m} {σ} {τ} r n v R lt f fn k (inj₁ (e HT., q)) =
      subst (λ f → Holds k f (setReg r v σ) (setReg (MkReg n (regW r)) v τ)) (sym q)
        (trans (write-read (MkReg n (regW r)) v (regs τ) (r-ok₂ R) fn lt)
               (sym (trans (cong (λ z → mod2 (bits (regW r)) (write r v (regs σ) z)) (eqS k (regName r) e))
                           (write-read r v (regs σ) (r-ok₁ R) f lt))))
    asg-k {m} {σ} {τ} r n v R lt f fn k (inj₂ (ne HT., inj₁ g)) =
      subst (λ f → Holds k f (setReg r v σ) (setReg (MkReg n (regW r)) v τ)) (sym g) tt
    asg-k {m} {σ} {τ} r n v R lt f fn k (inj₂ (ne HT., inj₂ (q HT., tf))) =
      subst (λ f → Holds k f (setReg r v σ) (setReg (MkReg n (regW r)) v τ)) (sym q)
        (hm-n k n (factOf m k) tf (λ t tn → w-frame (MkReg n (regW r)) v (regs τ) t (ne-name t n tn))
              (w-frame r v (regs σ) k (ne-name k (regName r) ne)) (r-fact R k))

    asg-rel : ∀ {m σ τ} (r : Reg) (n : String) (v : ℕ) → WR m σ τ → v < 2 ^ bits (regW r) → Fits r → Fits (MkReg n (regW r))
            → WR (assignF (regName r) n (regW r) m) (setReg r v σ) (setReg (MkReg n (regW r)) v τ)
    asg-rel {m} r n v R lt f fn = record
      { r-mem  = r-mem R
      ; r-ok₁  = write-ok r v _ (r-ok₁ R)
      ; r-ok₂  = write-ok (MkReg n (regW r)) v _ (r-ok₂ R)
      ; r-fact = λ k → asg-k r n v R lt f fn k (assign-fact (regName r) n (regW r) m k) }

    -- A copy of a variable to itself.
    self-w : ∀ {σ} (r x : Reg) (v : ℕ) → Ok (regs σ) → Fits r → (regName r == regName x) ≡ True → regW r ≡ regW x
           → v ≡ mod2 (bits (regW x)) (regs σ (regName x))
           → mod2 (bits (regW r)) (write r v (regs σ) (regName r)) ≡ mod2 (bits (regW r)) (regs σ (regName r))
    self-w {σ} r x v ok fit en ew ev =
      trans (write-read r v (regs σ) ok fit (subst (λ u → v < 2 ^ bits u) (sym ew) (subst (λ z → z < 2 ^ bits (regW x)) (sym ev) (mod2-< (bits (regW x)) (regs σ (regName x))))))
            (trans ev (cong₂ (λ u z → mod2 (bits u) (regs σ z)) (sym ew) (sym (eqS (regName r) (regName x) en))))

    down-part : ∀ {σ τ} (r x : Reg) (v : ℕ) (k : String) → (k == regName r) ≡ True → Ok (regs σ) → Fits r → (regName r == regName x) ≡ True
              → v ≡ mod2 (bits (regW x)) (regs σ (regName x)) → eqW (regW r) (regW x) ≡ True → (t : String) (u : W)
              → Holds k (Part t u) σ τ → (c : Bool) → eqW u (regW r) ≡ c → Holds k (HP.if c then Part t (regW r) else Gone) (setReg r v σ) τ
    down-part r x v k ek ok fit en ev eb t u h False _ = tt
    down-part {σ} {τ} r x v k ek ok fit en ev eb t u h True c =
      trans (subst (λ z → mod2 (bits z) (regs τ t) ≡ mod2 (bits z) (regs σ k)) (eqW-sound u (regW r) c) h)
            (sym (subst (λ z → mod2 (bits (regW r)) (write r v (regs σ) z) ≡ mod2 (bits (regW r)) (regs σ z)) (sym (eqS k (regName r) ek))
                        (self-w {σ} r x v ok fit en (eqW-sound (regW r) (regW x) eb) ev)))

    down-k : ∀ {σ τ} (r x : Reg) (v : ℕ) (k : String) → (k == regName r) ≡ True → Ok (regs σ) → Fits r → (regName r == regName x) ≡ True
           → v ≡ mod2 (bits (regW x)) (regs σ (regName x)) → (b : Bool) → eqW (regW r) (regW x) ≡ b → (f : Fact) → Holds k f σ τ
           → Holds k (HP.if b then downW (regW r) f else Gone) (setReg r v σ) τ
    down-k r x v k ek ok fit en ev False eb f h = tt
    down-k {σ} {τ} r x v k ek ok fit en ev True eb (Full t) h =
      trans (cong (mod2 (bits (regW r))) h)
            (sym (subst (λ z → mod2 (bits (regW r)) (write r v (regs σ) z) ≡ mod2 (bits (regW r)) (regs σ z)) (sym (eqS k (regName r) ek))
                        (self-w {σ} r x v ok fit en (eqW-sound (regW r) (regW x) eb) ev)))
    down-k {σ} {τ} r x v k ek ok fit en ev True eb (Part t u) h = down-part r x v k ek ok fit en ev eb t u h (eqW u (regW r)) refl
    down-k r x v k ek ok fit en ev True eb Gone h = tt

    hold-σ : ∀ {σ τ σ′} (k : String) (f : Fact) → regs σ′ k ≡ regs σ k → Holds k f σ τ → Holds k f σ′ τ
    hold-σ k (Full t)   e h = trans h (sym e)
    hold-σ k (Part t w) e h = trans h (sym (cong (mod2 (bits w)) e))
    hold-σ k Gone       e h = tt

    self-k : ∀ {m σ τ} (r x : Reg) (v : ℕ) → WR m σ τ → Fits r → (regName r == regName x) ≡ True
           → v ≡ mod2 (bits (regW x)) (regs σ (regName x)) → (k : String) → (k == regName r) ≡ True ⊎ (k == regName r) ≡ False
           → Holds k (factOf (selfE r (RegE x) m) k) (setReg r v σ) τ
    self-k {m} {σ} {τ} r x v R fit en ev k (inj₁ ek) =
      subst (λ f → Holds k f (setReg r v σ) τ)
            (sym (fo-eq k (regName r) (HP.if eqW (regW r) (regW x) then downW (regW r) (factOf m (regName r)) else Gone) m ek))
            (subst (λ z → Holds k (HP.if eqW (regW r) (regW x) then downW (regW r) (factOf m z) else Gone) (setReg r v σ) τ)
                   (eqS k (regName r) ek)
                   (down-k r x v k ek (r-ok₁ R) fit en ev (eqW (regW r) (regW x)) refl (factOf m k) (r-fact R k)))
    self-k {m} {σ} {τ} r x v R fit en ev k (inj₂ nk) =
      subst (λ f → Holds k f (setReg r v σ) τ)
            (sym (fo-other k (regName r) (HP.if eqW (regW r) (regW x) then downW (regW r) (factOf m (regName r)) else Gone) m nk))
            (hold-σ k (factOf m k) (w-frame r v (regs σ) k (ne-name k (regName r) nk)) (r-fact R k))

    self-rel : ∀ {m σ τ} (r x : Reg) (v : ℕ) → WR m σ τ → Fits r → (regName r == regName x) ≡ True
             → v ≡ mod2 (bits (regW x)) (regs σ (regName x)) → WR (selfE r (RegE x) m) (setReg r v σ) τ
    self-rel r x v R fit en ev = record
      { r-mem  = r-mem R
      ; r-ok₁  = write-ok r v _ (r-ok₁ R)
      ; r-ok₂  = r-ok₂ R
      ; r-fact = λ k → self-k r x v R fit en ev k (bool (k == regName r)) }

    hold-st : ∀ {σ τ} (k : String) (f : Fact) (b₁ b₂ : ℕ → ℤ) → Holds k f σ τ → Holds k f (st (regs σ) b₁) (st (regs τ) b₂)
    hold-st k (Full t)   b₁ b₂ h = h
    hold-st k (Part t w) b₁ b₂ h = h
    hold-st k Gone       b₁ b₂ h = tt

    -- A store, at the same address, of the same value.
    st-rel : ∀ {m σ τ} → WR m σ τ → ∀ (w₁ w₂ : ℕ) x v → w₁ ≡ w₂
           → WR m (st (regs σ) (storeAt cp w₁ x v (bytes σ))) (st (regs τ) (storeAt cp w₂ x v (bytes τ)))
    st-rel {m} {σ} {τ} R w₁ .w₁ x v refl = record
      { r-mem  = λ b → storeAt-same cp (bytes σ) (bytes τ) (r-mem R) w₁ x v b
      ; r-ok₁  = r-ok₁ R
      ; r-ok₂  = r-ok₂ R
      ; r-fact = λ k → hold-st {σ} {τ} k (factOf m k) (storeAt cp w₁ x v (bytes σ)) (storeAt cp w₁ x v (bytes τ)) (r-fact R k) }

    -- A call: what it changes is what it gave.
    clob-k : ∀ {m σ τ σc τc c tv gs avs e e′} → WR m σ τ → done Wd tv gs avs c σ σc e → done Wd tv gs avs c τ τc e′
           → WebGives c σc τc → (k : String) → CF (wcClob wc c) m k
           → Holds k (factOf (clobFacts (wcClob wc c) m) k) σc τc
    clob-k {m} {σc = σc} {τc} R d₁ d₂ G k (inj₁ (i HT., q)) =
      subst (λ f → Holds k f σc τc) (sym q) (sym (wg-give G k i))
    clob-k {m} {σc = σc} {τc} R d₁ d₂ G k (inj₂ (i HT., inj₁ g)) =
      subst (λ f → Holds k f σc τc) (sym g) tt
    clob-k {m} {σc = σc} {τc} {c} R d₁ d₂ G k (inj₂ (i HT., inj₂ (q HT., af))) =
      subst (λ f → Holds k f σc τc) (sym q)
            (hm-ks k (wcClob wc c) (factOf m k) af (λ u e → w-keep d₂ u e) (w-keep d₁ k i) (r-fact R k))

    clob-rel : ∀ {m σ τ σc τc c tv gs avs e e′} → WR m σ τ → done Wd tv gs avs c σ σc e → done Wd tv gs avs c τ τc e′
             → WebGives c σc τc → WR (clobFacts (wcClob wc c) m) σc τc
    clob-rel {m} {c = c} R d₁ d₂ G = record
      { r-mem  = wg-mem G
      ; r-ok₁  = w-ok d₁ (r-ok₁ R)
      ; r-ok₂  = w-ok d₂ (r-ok₂ R)
      ; r-fact = λ k → clob-k R d₁ d₂ G k (clob-fact (wcClob wc c) m k) }

    -- The results, each read from what the callee left.
    ResEq : St → St → List Res → Set
    ResEq σc τc rs = ∀ r → In r rs → mod2 (bits (regW (resReg r))) (regs σc (regName (resReg r))) ≡ mod2 (bits (regW (resReg r))) (regs τc (regName (resReg r)))

    res-eq : ∀ {m σc τc} (rs : List Res) → WR m σc τc → okRes m rs ≡ True → ResEq σc τc rs
    res-eq {m} (r ∷ rs) R ok .r in-here =
      same-at (regName (resReg r)) (regW (resReg r)) (factOf m (regName (resReg r)))
              (&&-l {sameAt (regName (resReg r)) (regW (resReg r)) (factOf m (regName (resReg r)))} ok) (r-fact R (regName (resReg r)))
    res-eq {m} (r ∷ rs) R ok q (in-there i) =
      res-eq rs R (&&-r {sameAt (regName (resReg r)) (regW (resReg r)) (factOf m (regName (resReg r)))} ok) q i

    res-rel : ∀ (a i : Integer) (σc τc : St) (rs : List Res) {m₀ σ₀ τ₀} → WR m₀ σ₀ τ₀ → ResEq σc τc rs
            → (∀ y → In y rs → Fits (resVar y)) → WR (resFacts wc a i rs m₀) (putRes σc rs σ₀) (putRes τc (HP.map (renRes wc a i) rs) τ₀)
    res-rel a i σc τc []       R E F = R
    res-rel a i σc τc (r ∷ rs) {m₀} {σ₀} {τ₀} R E F =
      res-rel a i σc τc rs
        (subst (λ z → WR (assignF (regName (resVar r)) (wcDef wc a i (regName (resVar r))) (regW (resVar r)) m₀)
                         (setReg (resVar r) (resVal σc r) σ₀) (setReg (MkReg (wcDef wc a i (regName (resVar r))) (regW (resVar r))) z τ₀))
               (cong (λ z → mod2 (bits (regW (resVar r))) (+ z)) (E r in-here))
               (asg-rel (resVar r) (wcDef wc a i (regName (resVar r))) (resVal σc r) R (mod2-< (bits (regW (resVar r))) (+ mod2 (bits (regW (resReg r))) (regs σc (regName (resReg r)))))
                        (F r in-here) (WF a i (resVar r) (F r in-here))))
        (λ q iq → E q (in-there iq)) (λ q iq → F q (in-there iq))

    -- -----------------------------------------------------------------------
    -- A statement

    just-inj′ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    just-inj′ refl = refl

    args-ev : ∀ {m σ τ} → WR m σ τ → (args : List Arg) → okArgs m args ≡ True
            → evalAll σ (HP.map argVal args) ≡ evalAll τ (HP.map argVal (HP.map (renArg m) args))
    args-ev R []       ok = refl
    args-ev {m} R (x ∷ xs) ok =
      cong₂ (λ p q → p >>= λ v → q >>= λ vs → just (v ∷ vs))
            (Ev.ev R (argVal x) (&&-l {okE m (argVal x)} ok)) (args-ev R xs (&&-r {okE m (argVal x)} ok))

    sees-l : ∀ m (xs ys : List Reg) → sees m (xs HP.++ ys) ≡ True → sees m xs ≡ True
    sees-l m []       ys h = refl
    sees-l m (r ∷ rs) ys h = &&-I (&&-l {sameAt (regName r) (regW r) (factOf m (regName r))} h) (sees-l m rs ys (&&-r {sameAt (regName r) (regW r) (factOf m (regName r))} h))

    sees-r : ∀ m (xs ys : List Reg) → sees m (xs HP.++ ys) ≡ True → sees m ys ≡ True
    sees-r m []       ys h = h
    sees-r m (r ∷ rs) ys h = sees-r m rs ys (&&-r {sameAt (regName r) (regW r) (factOf m (regName r))} h)

    -- What the call reads: its convention's, and the parameters its
    -- annotation does not give.
    call-reads : ∀ m t args c → callSees wc m t args c ≡ True → sees m (wcCallRd wc t HP.++ paramRegsRd (wcSigs wc) t args) ≡ True
    call-reads m t args (Std ks) s = s
    call-reads m t args (Own ks) s = &&-l {sees m (wcCallRd wc t HP.++ paramRegsRd (wcSigs wc) t args)} s

    sees-call : ∀ {m σ τ} (t : Expr) args (c : Conv) → WR m σ τ → callSees wc m t args c ≡ True → Sees t c σ τ
    sees-call {m} t args (Std ks) R s = r-mem R , sees-at (wcCallRd wc t) R (sees-l m (wcCallRd wc t) _ s) , λ ()
    sees-call {m} t args (Own ks) R s =
      r-mem R , sees-at (wcCallRd wc t) R (sees-l m (wcCallRd wc t) _ (call-reads m t args (Own ks) s)) ,
      λ _ → sees-at (wcRegs wc) R (&&-r {sees m (wcCallRd wc t HP.++ paramRegsRd (wcSigs wc) t args)} s)

    -- What the call gives its callee, alike.
    call-vals : ∀ {m σ τ tv avs} t args c → WR m σ τ → callSees wc m t args c ≡ True → evalS σ t ≡ just tv
              → evalAll σ (HP.map argVal args) ≡ just avs → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
    call-vals {m} {σ} {τ} {tv} {avs} t args c R s ht ha =
      params-same-at cfg t args tv avs (regs σ) (regs τ)
        (λ p i → sees-at (paramRegsRd (wcSigs wc) t args) R (sees-r m (wcCallRd wc t) _ (call-reads m t args c s)) p
                         (subst (λ sg → In p (paramRegsRd sg t args)) (sym w-sigs) i))
        (tgt-of ht) (evalAll-len (HP.map argVal args) ha)

    asg-self : ∀ {m σ τ v} (r : Reg) (e : Expr) → WR m σ τ → isSelfE r e ≡ True → evalS σ e ≡ just v → Fits r
             → Σ St (λ τ′ → Exec τ [] τ′ [] × WR (selfE r e m) (setReg r v σ) τ′)
    asg-self r (RegE x)      R en h fit = _ , xNil , self-rel r x _ R fit en (sym (just-inj′ h))
    asg-self r (Const _ _)   R () h
    asg-self r (MemE _ _)    R () h
    asg-self r (Bin _ _ _)   R () h
    asg-self r (Shift _ _ _) R () h
    asg-self r (Rel _ _ _)   R () h
    asg-self r (Logic _ _ _) R () h
    asg-self r (Not _)       R () h
    asg-self r (Un _ _)      R () h
    asg-self r (ZExt _ _)    R () h
    asg-self r (SExt _ _)    R () h
    asg-self r (Trunc _ _)   R () h
    asg-self r (Sel _ _ _)   R () h
    asg-self r (Unk _ _)     R () h

    asg-by : ∀ {m σ τ v} (ba i : Integer) (r : Reg) (e : Expr) → WR m σ τ → (isSelfE r e || okE m e) ≡ True → e ∶ regW r
           → evalS σ e ≡ just v → Fits r → (b : Bool) → isSelfE r e ≡ b
           → Σ St (λ τ′ → Exec τ (HP.if b then [] else (Assign (MkReg (wcDef wc ba i (regName r)) (regW r)) (renE m e) ∷ [])) τ′ []
                         × WR (HP.if b then selfE r e m else assignF (regName r) (wcDef wc ba i (regName r)) (regW r) m) (setReg r v σ) τ′)
    asg-by ba i r e R ok te h fit True  sb = asg-self r e R sb h fit
    asg-by {m} {σ} {τ} {v} ba i r e R ok te h fit False sb =
      _ , xCons (xAssign (trans (sym (Ev.ev R e (subst (λ z → (z || okE m e) ≡ True) sb ok))) h) (WF ba i r fit)) xNil ,
      asg-rel r (wcDef wc ba i (regName r)) v R (range (mach F σ) te h) fit (WF ba i r fit)

    regs-ren : ∀ (m : Facts) (xs : List Arg) → HP.map argReg (HP.map (renArg m) xs) ≡ HP.map argReg xs
    regs-ren m []       = refl
    regs-ren m (x ∷ xs) = cong (argReg x ∷_) (regs-ren m xs)

    ren-fits : ∀ (ba i : Integer) rs → (∀ y → In y rs → Fits (resVar y)) → ∀ y → In y (HP.map (renRes wc ba i) rs) → Fits (resVar y)
    ren-fits ba i (r ∷ rs) F y in-here      = WF ba i (resVar r) (F r in-here)
    ren-fits ba i (r ∷ rs) F y (in-there j) = ren-fits ba i rs (λ q iq → F q (in-there iq)) y j

    call-sim : ∀ (ba i : Integer) {m σ τ σc ev tv avs} → WR m σ τ → ∀ t c args rs → okE m t ≡ True → okArgs m args ≡ True
             → okRes (clobFacts (wcClob wc c) m) rs ≡ True → evalS σ t ≡ just tv → evalAll σ (HP.map argVal args) ≡ just avs
             → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c σ σc ev → (∀ y → In y rs → Fits (resVar y))
             → callGv cfg (regs σ) tv args avs ≡ callGv cfg (regs τ) tv args avs
             → Σ St (λ τc → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ) tv args avs) c τ τc ev × WebGives c σc τc)
             → Σ St (λ τ′ → Exec τ (Call (renE m t) c (HP.map (renArg m) args) (HP.map (renRes wc ba i) rs) ∷ []) τ′ ev
                            × WR (resFacts wc ba i rs (clobFacts (wcClob wc c) m)) (afterCall rs σc) τ′)
    call-sim ba i {m} {σ} {τ} {σc} {ev} {tv} {avs} R t c args rs okt oka okr ht ha d F ve (τc , d₂ , G) =
      afterCall (HP.map (renRes wc ba i) rs) τc ,
      subst (Exec τ _ _) (++-identityʳ ev)
        (xCons (xCall (trans (sym (Ev.ev R t okt)) ht) (trans (sym (args-ev R args oka)) ha)
                      (subst₂ (λ gs vs → done Wd tv gs vs c τ τc ev)
                              (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (regs-ren m args)))
                              (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs τ) z avs) (regs-ren m args)))
                              (subst (λ vs → done Wd tv (callGs cfg tv args avs) vs c τ τc ev) ve d₂)) (ren-fits ba i rs F)) xNil) ,
      res-rel ba i σc τc rs (clob-rel R d d₂ G) (res-eq rs (clob-rel R d d₂ G) okr) F

    stmt-sim : ∀ (ba i : Integer) {m σ τ s σ′ ev} → WR m σ τ → okS wc m s ≡ True → STyped s → Exec1 σ s σ′ ev
             → Σ St (λ τ′ → Exec τ (renS wc ba i m s) τ′ ev × WR (factsS wc ba i m s) σ′ τ′)
    stmt-sim ba i R ok te (xAssign {r = r} {e} h fit) = asg-by ba i r e R ok te h fit (isSelfE r e) refl
    stmt-sim ba i {m} R ok _ (xStore {a = x} {e} {xv} {vv} ha he) =
      _ , xCons (xStore (trans (sym (Ev.ev R x (&&-l {okE m x} ok))) ha) (trans (sym (Ev.ev R e (&&-r {okE m x} ok))) he)) xNil ,
      st-rel R (bits (widthOf e)) (bits (widthOf (renE m e))) xv vv (cong bits (sym (wid-ren m e)))
    stmt-sim ba i {m} {σ} {τ} R ok _ (xCall {t = t} {c} {args} {rs} {tv} {avs} ht ha d F) =
      call-sim ba i R t c args rs (&&-l {okE m t} ok)
        (&&-l {okArgs m args} (&&-r {okE m t} ok))
        (&&-r {callSees wc m t args c} (&&-r {okArgs m args} (&&-r {okE m t} ok)))
        ht ha d F (call-vals t args c R (&&-l {callSees wc m t args c} (&&-r {okArgs m args} (&&-r {okE m t} ok))) ht ha)
        (w-step (sees-call t args c R (&&-l {callSees wc m t args c} (&&-r {okArgs m args} (&&-r {okE m t} ok)))) (r-ok₂ R) d)
    stmt-sim ba i R ok _ xComment   = _ , xCons xComment xNil , R
    stmt-sim ba i R ok _ xIntrinsic = _ , xCons xIntrinsic xNil , R

    -- -----------------------------------------------------------------------
    -- A block's statements

    exec-++ : ∀ {τ τ₁ τ₂ xs ys e₁ e₂} → Exec τ xs τ₁ e₁ → Exec τ₁ ys τ₂ e₂ → Exec τ (xs HP.++ ys) τ₂ (e₁ ++ˡ e₂)
    exec-++ xNil y = y
    exec-++ {e₂ = e₂} (xCons {e = e} {e′ = e′} x xs) y = subst (Exec _ _ _) (sym (++-assoc e e′ e₂)) (xCons x (exec-++ xs y))

    walk-fin : ∀ {τ τ₁ xs ys e₁ e₂} {P : St → Set} → Exec τ xs τ₁ e₁ → Σ St (λ τ₂ → Exec τ₁ ys τ₂ e₂ × P τ₂)
             → Σ St (λ τ₂ → Exec τ (xs HP.++ ys) τ₂ (e₁ ++ˡ e₂) × P τ₂)
    walk-fin x (τ₂ , y , p) = τ₂ , exec-++ x y , p

    mutual
      walk-sim : ∀ (ba : Integer) (ss : List Stmt) (i : Integer) {m σ τ σ′ ev} → WR m σ τ → walkOk wc ba i m ss ≡ True → AllTyped ss
               → Exec σ ss σ′ ev → Σ St (λ τ′ → Exec τ (walkR wc ba i m ss) τ′ ev × WR (walkF wc ba i m ss) σ′ τ′)
      walk-sim ba []       i R ok ty xNil = _ , xNil , R
      walk-sim ba (s ∷ ss) i {m} R ok ty (xCons x xs) =
        walk-two ba s ss i R ok ty (stmt-sim ba i R (&&-l {okS wc m s} ok) (ty s in-here) x) xs

      walk-two : ∀ (ba : Integer) (s : Stmt) (ss : List Stmt) (i : Integer) {m σ τ σ₁ σ′ e e′} → WR m σ τ
               → walkOk wc ba i m (s ∷ ss) ≡ True → AllTyped (s ∷ ss)
               → Σ St (λ τ₁ → Exec τ (renS wc ba i m s) τ₁ e × WR (factsS wc ba i m s) σ₁ τ₁)
               → Exec σ₁ ss σ′ e′
               → Σ St (λ τ′ → Exec τ (walkR wc ba i m (s ∷ ss)) τ′ (e ++ˡ e′) × WR (walkF wc ba i m (s ∷ ss)) σ′ τ′)
      walk-two ba s ss i {m} R ok ty (τ₁ , x₁ , R₁) xs =
        walk-fin x₁ (walk-sim ba ss (nextI i s) R₁ (&&-r {okS wc m s} ok) (λ q iq → ty q (in-there iq)) xs)

    -- -----------------------------------------------------------------------
    -- Cut inside a call: cut alike

    stmt-cut : ∀ (ba i : Integer) {m σ τ s ev} → WR m σ τ → okS wc m s ≡ True → Run.Cut1 cfg F RF Wd σ s ev → ExecCut τ (renS wc ba i m s) ev
    stmt-cut ba i {m} {σ} {τ} {ev = ev} R ok (xCallCut {t = t} {c} {args} {tv = tv} {avs} ht ha k) =
      cHere (xCallCut (trans (sym (Ev.ev R t (&&-l {okE m t} ok))) ht)
                      (trans (sym (args-ev R args (&&-l {okArgs m args} (&&-r {okE m t} ok)))) ha)
                      (subst₂ (λ gs vs → cut Wd tv gs vs c τ ev)
                              (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (regs-ren m args)))
                              (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs τ) z avs) (regs-ren m args)))
                        (subst (λ vs → cut Wd tv (callGs cfg tv args avs) vs c τ ev)
                               (call-vals t args c R (&&-l {callSees wc m t args c} (&&-r {okArgs m args} (&&-r {okE m t} ok))) ht ha)
                               (w-cut (sees-call t args c R (&&-l {callSees wc m t args c} (&&-r {okArgs m args} (&&-r {okE m t} ok)))) (r-ok₂ R) k))))

    exec-cut-h : ∀ {τ τ₁ xs ys e₁ e₂} → Exec τ xs τ₁ e₁ → ExecCut τ₁ ys e₂ → ExecCut τ (xs HP.++ ys) (e₁ ++ˡ e₂)
    exec-cut-h xNil y = y
    exec-cut-h {e₂ = e₂} (xCons {e = e} {e′ = e′} x xs) y = subst (ExecCut _ _) (sym (++-assoc e e′ e₂)) (cThere x (exec-cut-h xs y))

    cut-h : ∀ {τ xs ys e} → ExecCut τ xs e → ExecCut τ (xs HP.++ ys) e
    cut-h (cHere k)     = cHere k
    cut-h (cThere x xs) = cThere x (cut-h xs)

    mutual
      walk-cut : ∀ (ba : Integer) (ss : List Stmt) (i : Integer) {m σ τ ev} → WR m σ τ → walkOk wc ba i m ss ≡ True → AllTyped ss
               → ExecCut σ ss ev → ExecCut τ (walkR wc ba i m ss) ev
      walk-cut ba []       i R ok ty ()
      walk-cut ba (s ∷ ss) i {m} R ok ty (cHere k) = cut-h (stmt-cut ba i R (&&-l {okS wc m s} ok) k)
      walk-cut ba (s ∷ ss) i {m} R ok ty (cThere x xs) =
        walk-cut2 ba s ss i R ok ty (stmt-sim ba i R (&&-l {okS wc m s} ok) (ty s in-here) x) xs

      walk-cut2 : ∀ (ba : Integer) (s : Stmt) (ss : List Stmt) (i : Integer) {m σ τ σ₁ e e′} → WR m σ τ
                → walkOk wc ba i m (s ∷ ss) ≡ True → AllTyped (s ∷ ss)
                → Σ St (λ τ₁ → Exec τ (renS wc ba i m s) τ₁ e × WR (factsS wc ba i m s) σ₁ τ₁)
                → ExecCut σ₁ ss e′ → ExecCut τ (walkR wc ba i m (s ∷ ss)) (e ++ˡ e′)
      walk-cut2 ba s ss i {m} R ok ty (τ₁ , x₁ , R₁) xs =
        exec-cut-h x₁ (walk-cut ba ss (nextI i s) R₁ (&&-r {okS wc m s} ok) (λ q iq → ty q (in-there iq)) xs)
