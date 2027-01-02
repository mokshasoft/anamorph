-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A program of ARM's functions runs as the IR's program of their blocks
-- (Anamorph.Flow.Sem.Prog, what the passes' theorem is about): in the world
-- its own calls make, nested however deep (`agreed`), so a function that
-- returns returns there too, in the same state (`prog-returns`).
--
-- The program is the one the lifter gives, before any pass: a function
-- returns no registers and has no signature yet, and a call gives none and
-- takes none. The link register is a register like the others (`protoA`
-- has no pLink): what a `bl` puts there is what the callee finds.
--
-- Assumed: that each function has its own entry (`found`), and of the
-- configuration what `Plain` has. Of the machine: a call is one whose
-- callee keeps what the convention says (Anamorph.Isa.Arm.Machine's
-- `Nested`), and no call leaves the program.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcClobbers; lcRegAt; lcSigs)
open import Anamorph.Flow.Sem hiding (cut)
open import Anamorph.Flow.Sem.Prog using (Env)
open import Anamorph.Isa.Part using (PartWrite)
open import Anamorph.Isa.Writes.Sound using (Temps)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Conv)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_)
open import Haskell.Prelude using (Bool; True; False; String)

module Anamorph.Isa.Arm.Prog (cfg : LiveCfg) (F : Floats 7) (RF : RegFile cfg) (PW : PartWrite cfg RF)
  (tmp : ℕ → W → Reg) (T : ∀ Wd → Temps cfg F RF Wd tmp) (cv : ℤ → Conv) (Stack : ℕ → Bool) (virt : String → Bool) (E : Env 7) where

open import Data.Empty using (⊥; ⊥-elim)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prelude using (_==_; _||_; elem)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.Sem.Graph
import Anamorph.Flow.Sem.Prog as SP′
open import Anamorph.Isa.Arm.Insn using (Rn; SP; LR)
open import Anamorph.Isa.Arm.Lift using (core)
open import Anamorph.Isa.Arm.Machine
import Anamorph.Isa.Block as B
open import Anamorph.Isa.Arm.Blocks (lcOverlaps cfg) tmp cv
import Anamorph.Isa.Arm.Run as R
import Anamorph.Isa.Arm.Sound as S
open import Anamorph.Isa.Arm.Spec using (State; reg; fl; mem)
open import Anamorph.Isa.Arm.Table
open import Anamorph.Isa.Cut using (cut)
import Anamorph.Isa.Flat as Fl
open import Anamorph.Isa.Place
import Anamorph.Isa.State as IS
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∉N_; eqS; eqS-refl)
import Anamorph.Prim.Names.Maps as Ix
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)

open RegFile RF

-- ---------------------------------------------------------------------------
-- How ARM's functions call, before the passes know of them

protoA : SP′.Proto
protoA = record
  { pSp = core SP ; pPush = λ _ → 0 ; pLink = HM.Nothing ; pDown = True ; pModes = [] ; pVirtual = virt ; pStack = Stack }

sp0R : Reg
sp0R = MkReg SP′.sp0Name W32

-- | What a call may change, by the convention of its target.
clobs : ℕ → List Name
clobs t = lcClobbers cfg (cv (+ t))

module Program (fs : List Fn) (hole : ℤ → List Stmt) where

  -- | What the callee at t leaves: what its convention does not clobber.
  Keeps : ℕ → State → State → Set
  Keeps t s s′ = ∀ p → In p rows → elem (regName (place p)) (clobs t) ≡ False → gets p s ≡ gets p s′

  module At (Wd : World) where
    module RW = R cfg F RF Wd PW tmp (T Wd)
    module SW = S cfg F RF Wd PW tmp (T Wd)
    module FW = Fl cfg F RF Wd PW tmp (T Wd) rows mem
    module IW = IS cfg F RF Wd PW

  Hd : Fn → ℤ → Set
  Hd f = Heads (words f) (+ entry f)

  open Nested fs Hd Stack Keeps public

  -- | The function's blocks.
  func : Fn → SP′.Func
  func f = SP′.MkFunc (+ entry f) (cut hole (+ entry f) (piecesAll (words f))) []

  prog : List SP′.Func
  prog = map func fs

  open SP′.Prog cfg F (λ _ → RF) protoA E prog public using (byEntry; callsAt; Enter; Leave; callerBase; module Body; RunsAt; clobReg; writesBy; clobWrites)
  open SP′.ProgWrites cfg F (λ _ → RF) protoA E prog using (wb-ok)

  -- | What is asked of the configuration: no signatures; `sp0` a register
  -- of its own; what a call clobbers each its own; the table's rows the
  -- model's registers.
  record Plain : Set₁ where
    field
      flat     : ∀ Wd → At.FW.Flat Wd
      no-sigs  : ∀ t → sigAt (lcSigs cfg) t ≡ HM.Nothing
      sp0-fits : Fits sp0R
      sp0-own  : ∀ p → In p rows → regName (place p) ∉N lcOverlaps cfg SP′.sp0Name
      clob-own : ∀ t p → In p rows → ∀ m → Ix.In m (clobs t) → (regName (place p) == m) ≡ False → regName (place p) ∉N lcOverlaps cfg m
      row-reg  : ∀ p → In p rows → lcRegAt cfg (regName (place p)) ≡ HM.Just (place p)
  open Plain

  module _ (Pl : Plain) (listed : ∀ f → Ix.In f fs → Listed (words f))
    (found : ∀ f → Ix.In f fs → lookupM (+ entry f) byEntry ≡ HM.Just (func f)) where

    private
      view : (Name → ℤ) → Reg → ℕ
      view ρ r = mod2 (bits (regW r)) (ρ (regName r))

      -- the two states agree in one world as in another
      shift : ∀ W₁ W₂ {σ s} → At.SW._≈_ W₁ σ s → At.SW._≈_ W₂ σ s
      shift W₁ W₂ a = record { okay = IS.okay a ; reads = IS.reads a ; holds = IS.holds a ; full = IS.full a }

      eta : ∀ r → MkReg (regName r) (regW r) ≡ r
      eta (MkReg n w) = refl

      fit-row : ∀ p → In p rows → Fits (place p)
      fit-row = At.FW.Flat.fit (flat Pl (callsAt 0 0))

      -- a clobbered row's register is the row's
      clob-reg : ∀ p → In p rows → clobReg (regName (place p)) ≡ place p
      clob-reg p i = trans (cong (λ m → MkReg (regName (place p)) (HM.maybe W64 regW m)) (row-reg Pl p i)) (eta (place p))

      -- the clobbered registers written, with what the callee left in them:
      -- a row among them reads that, and another what it did
      module Written (k : ℕ) (ρ ρₑ : Name → ℤ) (ok : Ok ρ) where
        given : Name → ℕ
        given m = view ρₑ (clobReg m)

        reads-after : ∀ p → In p rows → ∀ ms → (∀ m → Ix.In m ms → (regName (place p) == m) ≡ False → regName (place p) ∉N lcOverlaps cfg m)
                    → (elem (regName (place p)) ms ≡ True × view (writesBy k given ms ρ) (place p) ≡ view ρₑ (place p))
                    ⊎ (elem (regName (place p)) ms ≡ False × view (writesBy k given ms ρ) (place p) ≡ view ρ (place p))
        reads-after p i []       ap = inj₂ (refl , refl)
        reads-after p i (m ∷ ms) ap = by (regName (place p) == m) refl (reads-after p i ms (λ x j → ap x (Ix.in-there j)))
          where
          q = place p
          before = writesBy k given ms ρ
          Goal : Bool → Set
          Goal b = ((b || elem (regName q) ms) ≡ True × view (write (clobReg m) (given m) before) q ≡ view ρₑ q)
                 ⊎ ((b || elem (regName q) ms) ≡ False × view (write (clobReg m) (given m) before) q ≡ view ρ q)
          by : ∀ b → (regName q == m) ≡ b
             → (elem (regName q) ms ≡ True × view before q ≡ view ρₑ q) ⊎ (elem (regName q) ms ≡ False × view before q ≡ view ρ q) → Goal b
          by True e _ = inj₁ (refl , subst (λ x → view (write (clobReg x) (given x) before) q ≡ view ρₑ q) (eqS _ _ e)
            (subst (λ r → view (write r (view ρₑ r) before) q ≡ view ρₑ q) (sym (clob-reg p i))
              (write-read q (view ρₑ q) before (wb-ok k given ms ρ ok) (fit-row p i) (mod2-< (bits (regW q)) (ρₑ (regName q))))))
          by False e h = on h
            where
            same : view (write (clobReg m) (given m) before) q ≡ view before q
            same = cong (mod2 (bits (regW q))) (frame (clobReg m) (given m) before (regName q) (ap m Ix.in-here e))
            on : _ → Goal False
            on (inj₁ (a , b)) = inj₁ (a , trans same b)
            on (inj₂ (a , b)) = inj₂ (a , trans same b)

      -- the stack pointer's row
      sp-in : In (rowR SP) rows
      sp-in = there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))

    private
      -- a call of the program's, from its parts
      done-of : ∀ n k f {t c σ σi τ σ′ e} → lookupM (+ t) byEntry ≡ HM.Just f → Enter t σ [] [] c σi
              → Body.Body (callsAt n) t σi e (HM.Just τ) → Leave k c (SP′.fRets f) (callerBase σ [] []) σ τ σ′
              → done (callsAt (suc n) k) t [] [] c σ σ′ e
      done-of n k f {σi = σi} {τ} l en b lv = inj₂ (f , l , σi , en , τ , b , lv)

      leave-of : ∀ k c {σ τ σ′} (f : Name → ℕ) → (∀ a → bytes σ′ a ≡ bytes τ a) → Ok (regs σ′) → (∀ n → regs σ′ n ≡ clobWrites k c f (regs σ) n)
               → (∀ a → bytes σ′ a ≡ + mod2 8 (bytes σ′ a)) → Leave k c [] (callerBase σ [] []) σ τ σ′
      leave-of k c f b o rs h = (λ a _ → b a) , o , ((f , rs) , (λ _ ())) , (λ _ _ ()) , h

    private
     AgreedAt : ℕ → ℕ → Set
     AgreedAt n k = R.Agreed cfg F RF (callsAt n k) PW tmp (T (callsAt n k)) cv (callees n)

     -- one deeper
     deeper : ∀ n → (∀ k → AgreedAt n k) → ∀ k → AgreedAt (suc n) k
     deeper n shallow k = record { done-ok = done-ok′ ; cut-in = cut-in′ }
      where
      W₁ = callsAt (suc n) k

      -- the callee's start
      module Start {σ s} (ag : At.SW._≈_ W₁ σ s) (t : ℕ) where
        sp : ℕ
        sp = mod2 32 (regs σ (regName (core SP)) ℤ.- + 0)
        sp-is : sp ≡ reg s SP
        sp-is = trans (cong (mod2 32) (ℤP.+-identityʳ (regs σ (regName (core SP))))) (IS.reads ag _ sp-in)
        σi : St
        σi = st (write sp0R sp (regs σ)) (bytes σ)
        keeps-row : ∀ p → In p rows → regs σi (regName (place p)) ≡ regs σ (regName (place p))
        keeps-row p i = frame sp0R sp (regs σ) (regName (place p)) (sp0-own Pl p i)
        agi : ∀ W → At.SW._≈_ W σi s
        agi W = record
          { okay  = write-ok sp0R sp (regs σ) (IS.okay ag)
          ; reads = λ p i → trans (cong (mod2 (bits (regW (place p)))) (keeps-row p i)) (IS.reads ag p i)
          ; holds = IS.holds ag
          ; full  = IS.full ag }
        enter : Stack (reg s SP) ≡ True → Enter t σ [] [] (cv (+ t)) σi
        enter k = (λ a → refl) , write-ok sp0R sp (regs σ) (IS.okay ag) , tt
          , trans (cong (mod2 32) (keeps-row _ sp-in)) (sym (cong (mod2 32) (ℤP.+-identityʳ (regs σ (regName (core SP))))))
          , write-read sp0R sp (regs σ) (IS.okay ag) (sp0-fits Pl) (mod2-< 32 (regs σ (regName (core SP)) ℤ.- + 0))
          , tt , (λ _ _ ()) , trans (cong Stack sp-is) k

      -- with no signature a call gives nothing
      none : ∀ t (ρ : Name → ℤ) (X : List Reg → List ℕ → Set) → X [] [] → X (callGs cfg t [] []) (callGv cfg ρ t [] [])
      none t ρ X x = subst (λ m → X (callRegs m [] []) (callVals m ρ [] [])) (sym (no-sigs Pl t)) x

      done-ok′ : ∀ {σ s t e s′} → At.SW._≈_ W₁ σ s → Done (callees (suc n)) t s e s′
               → ∃ λ σ′ → done W₁ t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ σ′ e × At.SW._≈_ W₁ σ′ s′
      done-ok′ {σ} {s} {_} {e} {s′} ag (f , i , refl , k′ , w , kp) =
        by (R.arm-returns cfg F RF W₂ PW tmp (T W₂) cv (callees n) (words f) (shallow t) (listed f i) (flat Pl W₂) hole (+ t) (Sa.agi W₂) w)
        where
        t = entry f
        W₂ = callsAt n t
        module Sa = Start ag t
        Goal : Set
        Goal = ∃ λ σ′ → done W₁ t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ σ′ e × At.SW._≈_ W₁ σ′ s′
        by : (∃ λ τ → Graph.Runs cfg F RF W₂ (cut hole (+ entry f) (piecesAll (words f))) (+ t) Sa.σi e (fRet [] τ) × At.SW._≈_ W₂ τ s′) → Goal
        by (τ , r , agτ) = σ′ , none t (regs σ) (λ gs vs → done W₁ t gs vs (cv (+ t)) σ σ′ e)
            (done-of n k (func f) (found f i) (Sa.enter k′) (Body.bRet (found f i) r refl) leave) , after
          where
          module Wr = Written k (regs σ) (regs τ) (IS.okay ag)
          σ′ : St
          σ′ = st (clobWrites k (cv (+ t)) Wr.given (regs σ)) (bytes τ)
          ok′ = wb-ok k Wr.given (clobs t) (regs σ) (IS.okay ag)
          full′ : ∀ a → bytes τ a ≡ + mod2 8 (bytes τ a)
          full′ a = trans (IS.holds agτ a) (cong +_ (sym (trans (cong (mod2 8) (IS.holds agτ a)) (mod2-id 8 (IS.full agτ a)))))
          leave : Leave k (cv (+ t)) (SP′.fRets (func f)) (callerBase σ [] []) σ τ σ′
          leave = leave-of k (cv (+ t)) {σ} {τ} {σ′} Wr.given (λ _ → refl) ok′ (λ _ → refl) full′
          after : At.SW._≈_ W₁ σ′ s′
          after = record
            { okay  = ok′
            ; reads = λ p j → row p j (Wr.reads-after p j (clobs t) (clob-own Pl t p j))
            ; holds = IS.holds agτ
            ; full  = IS.full agτ }
            where
            row : ∀ p → In p rows
                → (elem (regName (place p)) (clobs t) ≡ True × view (regs σ′) (place p) ≡ view (regs τ) (place p))
                ⊎ (elem (regName (place p)) (clobs t) ≡ False × view (regs σ′) (place p) ≡ view (regs σ) (place p)) → view (regs σ′) (place p) ≡ gets p s′
            row p j (inj₁ (_ , q)) = trans q (IS.reads agτ p j)
            row p j (inj₂ (c , q)) = trans q (trans (IS.reads ag p j) (kp p j c))

      cut-in′ : ∀ {σ s t e} → At.SW._≈_ W₁ σ s → Cut (callees (suc n)) t s e
              → World.cut W₁ t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ e
      cut-in′ {σ} {s} {_} {e} ag (f , i , refl , k′ , w) =
        by (R.arm-run cfg F RF W₂ PW tmp (T W₂) cv (callees n) (words f) (shallow t) (listed f i) (flat Pl W₂) hole (+ t) (Sa.agi W₂) w)
        where
        t = entry f
        W₂ = callsAt n t
        module Sa = Start ag t
        by : _ → _
        by (_ , r , B.sCut) = none t (regs σ) (λ gs vs → World.cut W₁ t gs vs (cv (+ t)) σ e) (Sa.σi , Sa.enter k′ , Body.bCut (found f i) r)

    -- | In the world the program's own calls make, nested so deep, a call
    -- does what the callee does.
    agreed : ∀ n k → R.Agreed cfg F RF (callsAt n k) PW tmp (T (callsAt n k)) cv (callees n)
    agreed zero    k = record { done-ok = λ _ () ; cut-in = λ _ () }
    agreed (suc n) k = deeper n (agreed n) k

    -- | A function of the program, run until it returns, its calls nested
    -- at most so deep: the IR's program runs from it with the same events
    -- and returns, in the same state.
    prog-returns : ∀ n f → Ix.In f fs → ∀ {σ s e s′} → At.SW._≈_ (callsAt n (entry f)) σ s
                 → Walk (callees n) (words f) (reg s LR) (Hd f) (+ entry f) s e (home s′)
                 → ∃ λ τ → RunsAt n (entry f) σ e (HM.Just τ) × At.SW._≈_ (callsAt n (entry f)) τ s′
    prog-returns n f i ag w = by (R.arm-returns cfg F RF Wn PW tmp (T Wn) cv (callees n) (words f) (agreed n (entry f)) (listed f i) (flat Pl Wn) hole (+ entry f) ag w)
      where
      Wn = callsAt n (entry f)
      by : _ → _
      by (τ , r , agτ) = τ , Body.bRet (found f i) r refl , agτ
