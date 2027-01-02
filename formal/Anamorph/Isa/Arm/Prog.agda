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
-- The program is the one the lifter gives, before any pass, as the passes'
-- theorem takes it: each function with its own register file (`RFof`) and
-- the registers it is said to return (`rets`), the targets with the
-- configuration's signatures. So what the passes make of it does what the
-- machine does (`Through`). The link register is a register like the others
-- (`protoA` has no pLink): what a `bl` puts there is what the callee finds.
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

module Anamorph.Isa.Arm.Prog (cfg : LiveCfg) (F : Floats 7) (RFof : ℕ → RegFile cfg) (PWof : ∀ k → PartWrite cfg (RFof k))
  (tmp : ℕ → W → Reg) (T : ∀ Wd k → Temps cfg F (RFof k) Wd tmp) (cv : ℤ → Conv) (Stack : ℕ → Bool) (virt : String → Bool) (E : Env 7) where

open import Data.Empty using (⊥; ⊥-elim)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; map; _++_)
import Data.Bool.Base as DB
open import Data.Maybe.Base using (just; nothing) renaming (maybe′ to maybeD)
open import Data.Product.Base using (∃; Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prelude using (_==_; _||_; elem; if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.FixCall using (isSlot; params)
open import Anamorph.Flow.Sem.Compose using (Good; Dones; Cuts)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.Eval using (SameMem)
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
open import Anamorph.Isa.Slots using (not-depth; no-slot)
import Anamorph.Isa.State as IS
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∉N_; eqS; eqS-refl; if-F)
import Anamorph.Prim.Names.Maps as Ix
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<; mod2-id)

module File (k : ℕ) = RegFile (RFof k)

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

module Program (fs : List Fn) (hole : ℤ → List Stmt) (rets : Fn → List Name) where

  -- | What the callee at t leaves: what its convention does not clobber.
  Keeps : ℕ → State → State → Set
  Keeps t s s′ = ∀ p → In p rows → elem (regName (place p)) (clobs t) ≡ False → gets p s ≡ gets p s′

  -- in the file of the function at k
  module At (Wd : World) (k : ℕ) where
    module RW = R cfg F (RFof k) Wd (PWof k) tmp (T Wd k)
    module SW = S cfg F (RFof k) Wd (PWof k) tmp (T Wd k)
    module FW = Fl cfg F (RFof k) Wd (PWof k) tmp (T Wd k) rows mem

  Hd : Fn → ℤ → Set
  Hd f = Heads (words f) (+ entry f)

  open Nested fs Hd Stack Keeps public

  -- | The function's blocks.
  func : Fn → SP′.Func
  func f = SP′.MkFunc (+ entry f) (cut hole (+ entry f) (piecesAll (words f))) (rets f)

  prog : List SP′.Func
  prog = map func fs

  open SP′.Prog cfg F RFof protoA E prog public using (byEntry; callsAt; Enter; Leave; callerBase; entrySp; ArgsIn; enterMem; putSlots; module Body; RunsAt; clobB; clobReg; writesBy; clobWrites)
  open SP′.ProgWrites cfg F RFof protoA E prog using (wb-ok)

  -- | What is asked of the configuration: a signature's registers, and a
  -- function's results, are the table's; `sp0` is a register of its own;
  -- what a call clobbers, each its own; the table's rows are the model's
  -- registers, held within their widths; and a state of one function's
  -- file has one of another's with the same registers (the names of a
  -- function are its own).
  record Plain : Set₁ where
    field
      flat     : ∀ Wd k → At.FW.Flat Wd k
      sig-rows : ∀ t ps → sigAt (lcSigs cfg) t ≡ HM.Just ps → ∀ r → Ix.In r ps → isSlot (regName r) ≡ False → ∃ λ q → In q rows × place q ≡ r
      ret-rows : ∀ f → Ix.In f fs → ∀ n → elem n (rets f) ≡ True → ∃ λ q → In q rows × regName (place q) ≡ n
      sp0-fits : ∀ k → File.Fits k sp0R
      sp0-own  : ∀ p → In p rows → regName (place p) ∉N lcOverlaps cfg SP′.sp0Name
      clob-own : ∀ t p → In p rows → ∀ m → Ix.In m (clobs t) → (regName (place p) == m) ≡ False → regName (place p) ∉N lcOverlaps cfg m
      clob-all : ∀ t p → In p rows → clobB (cv (+ t)) (regName (place p)) ≡ True → elem (regName (place p)) (clobs t) ≡ True
      row-reg  : ∀ p → In p rows → lcRegAt cfg (regName (place p)) ≡ HM.Just (place p)
      canon    : ∀ k ρ → File.Ok k ρ → ∀ p → In p rows → ρ (regName (place p)) ≡ + mod2 (bits (regW (place p))) (ρ (regName (place p)))
      start    : ∀ j k ρ → File.Ok j ρ → ∃ λ ρ′ → File.Ok k ρ′ × (∀ p → In p rows → ρ′ (regName (place p)) ≡ ρ (regName (place p)))
  open Plain

  module _ (Pl : Plain) (listed : ∀ f → Ix.In f fs → Listed (words f))
    (found : ∀ f → Ix.In f fs → lookupM (+ entry f) byEntry ≡ HM.Just (func f)) where

    private
      view : (Name → ℤ) → Reg → ℕ
      view ρ r = mod2 (bits (regW r)) (ρ (regName r))

      -- the two states agree in one world as in another
      shift : ∀ W₁ W₂ k {σ s} → At.SW._≈_ W₁ k σ s → At.SW._≈_ W₂ k σ s
      shift W₁ W₂ k a = record { okay = IS.okay a ; reads = IS.reads a ; holds = IS.holds a ; full = IS.full a }

      eta : ∀ r → MkReg (regName r) (regW r) ≡ r
      eta (MkReg n w) = refl

      fit-row : ∀ k p → In p rows → File.Fits k (place p)
      fit-row k = At.FW.Flat.fit (flat Pl (callsAt 0 0) k)

      -- a clobbered row's register is the row's
      clob-reg : ∀ p → In p rows → clobReg (regName (place p)) ≡ place p
      clob-reg p i = trans (cong (λ m → MkReg (regName (place p)) (HM.maybe W64 regW m)) (row-reg Pl p i)) (eta (place p))

      -- the clobbered registers written, with what the callee left in them:
      -- a row among them reads that, and another what it did
      module Written (k : ℕ) (ρ ρₑ : Name → ℤ) (ok : File.Ok k ρ) where
        open File k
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
              (write-read q (view ρₑ q) before (wb-ok k given ms ρ ok) (fit-row k p i) (mod2-< (bits (regW q)) (ρₑ (regName q))))))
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
      -- what a call gives: each parameter of the target's signature, a
      -- register of the table, its value at the call
      data Gives (ρ : Name → ℤ) : List Reg → List ℕ → Set where
        gNil  : Gives ρ [] []
        gCons : ∀ {r gs vs} → isSlot (regName r) ≡ False → (∃ λ q → In q rows × place q ≡ r) → Gives ρ gs vs → Gives ρ (r ∷ gs) (view ρ r ∷ vs)

      gives-in : ∀ ρ ps → (∀ r → Ix.In r ps → isSlot (regName r) ≡ False → ∃ λ q → In q rows × place q ≡ r)
               → Gives ρ (callRegs (HM.Just ps) [] []) (callVals (HM.Just ps) ρ [] [])
      gives-in ρ []       h = gNil
      gives-in ρ (r ∷ ps) h = by (isSlot (regName r)) refl (gives-in ρ ps (λ q i → h q (Ix.in-there i)))
        where
        keep : Bool → List Reg
        keep b = if HP.not b then r ∷ params ps else params ps
        by : ∀ b → isSlot (regName r) ≡ b → Gives ρ (callRegs (HM.Just ps) [] []) (callVals (HM.Just ps) ρ [] [])
           → Gives ρ (keep b ++ []) (HP.map (paramVal ρ [] []) (keep b) ++ [])
        by True  e g = g
        by False e g = gCons e (h r Ix.in-here e) g

      gives-sig : ∀ ρ m → (∀ ps → m ≡ HM.Just ps → ∀ r → Ix.In r ps → isSlot (regName r) ≡ False → ∃ λ q → In q rows × place q ≡ r)
                → Gives ρ (callRegs m [] []) (callVals m ρ [] [])
      gives-sig ρ HM.Nothing   h = gNil
      gives-sig ρ (HM.Just ps) h = gives-in ρ ps (h ps refl)

      gives : ∀ t ρ → Gives ρ (callGs cfg t [] []) (callGv cfg ρ t [] [])
      gives t ρ = gives-sig ρ (sigAt (lcSigs cfg) t) (sig-rows Pl t)

      -- none of them a slot of the stack, nor the depth
      atSp : Name
      atSp = '@' ∷ 's' ∷ 'p' ∷ []

      no-depth : ∀ {ρ gs vs} → Gives ρ gs vs → SP′.depthOf gs vs ≡ HM.Nothing
      no-depth gNil = refl
      no-depth (gCons {r} s _ g) = trans (if-F (not-depth (regName r) s)) (no-depth g)

      no-slots : ∀ {ρ gs vs} sp (μ : ℕ → ℤ) → Gives ρ gs vs → putSlots sp gs vs μ ≡ μ
      no-slots sp μ gNil = refl
      no-slots {gs = r ∷ gs} {v ∷ vs} sp μ (gCons s _ g) =
        trans (cong (λ o → maybeD (λ o → storeAt 7 (bits (regW r)) (mod2 32 (+ sp ℤ.+ o)) v (putSlots sp gs vs μ)) (putSlots sp gs vs μ) o)
                 (no-slot (regName r) s))
              (no-slots sp μ g)

      args-in : ∀ {ρ gs vs} σ′ → (∀ p → In p rows → regs σ′ (regName (place p)) ≡ ρ (regName (place p))) → Gives ρ gs vs → ArgsIn gs vs σ′
      args-in σ′ h gNil = tt
      args-in {ρ} σ′ h (gCons {r} s (q , i , e) g) = one (regName r == atSp) , args-in σ′ h g
        where
        one : ∀ b → DB.if b then ⊤ else (view (regs σ′) r ≡ view ρ r)
        one True  = tt
        one False = subst (λ x → view (regs σ′) x ≡ view ρ x) e (cong (mod2 (bits (regW (place q)))) (h q i))

      -- so the callee starts as with none
      enter-with : ∀ {t σ σi gs vs c} → Gives (regs σ) gs vs → (∀ p → In p rows → regs σi (regName (place p)) ≡ regs σ (regName (place p)))
                 → Enter t σ [] [] c σi → Enter t σ gs vs c σi
      enter-with {t} {σ} {σi} {gs} {vs} {c} g h (m , o , _ , a , z , l , d , k) =
        (λ x → trans (m x) (sym (cong (λ f → f x) (no-slots (entrySp σ gs vs c) (bytes σ) g))))
        , o , args-in σi h g , trans a (sym same) , trans z (sym same) , l , d , trans (cong Stack same) k
        where
        same : entrySp σ gs vs c ≡ entrySp σ [] [] c
        same = cong (λ m → mod2 32 (HM.maybe (regs σ (regName (core SP))) (λ d → regs σ SP′.sp0Name ℤ.+ SP′.s64 d) m ℤ.- + 0)) (no-depth g)

      -- a call of the program's, from its parts
      done-of : ∀ n k f {t gs vs c σ σi τ σ′ e} → lookupM (+ t) byEntry ≡ HM.Just f → Enter t σ gs vs c σi
              → Body.Body (callsAt n) t σi e (HM.Just τ) → Leave k c (SP′.fRets f) (callerBase σ gs vs) σ τ σ′
              → done (callsAt (suc n) k) t gs vs c σ σ′ e
      done-of n k f {σi = σi} {τ} l en b lv = inj₂ (f , l , σi , en , τ , b , lv)

      leave-of : ∀ k c rs b {σ τ σ′} (f : Name → ℕ) → (∀ a → bytes σ′ a ≡ bytes τ a) → File.Ok k (regs σ′) → (∀ n → regs σ′ n ≡ clobWrites k c f (regs σ) n)
               → (∀ n → elem n rs ≡ True → clobB c n ≡ True → regs σ′ n ≡ regs τ n)
               → (∀ a → bytes σ′ a ≡ + mod2 8 (bytes σ′ a)) → Leave k c rs b σ τ σ′
      leave-of k c rs b f m o w q h = (λ a _ → m a) , o , ((f , w) , q) , (λ _ _ ()) , h

    private
     AgreedAt : ℕ → ℕ → Set
     AgreedAt n k = R.Agreed cfg F (RFof k) (callsAt n k) (PWof k) tmp (T (callsAt n k) k) cv (callees n)

     -- one deeper
     deeper : ∀ n → (∀ k → AgreedAt n k) → ∀ k → AgreedAt (suc n) k
     deeper n shallow k = record { done-ok = done-ok′ ; cut-in = cut-in′ }
      where
      W₁ = callsAt (suc n) k

      -- the callee's start, in its own file
      module Start {σ s} (ag : At.SW._≈_ W₁ k σ s) (t : ℕ) where
        open File t
        sp : ℕ
        sp = mod2 32 (regs σ (regName (core SP)) ℤ.- + 0)
        sp-is : sp ≡ reg s SP
        sp-is = trans (cong (mod2 32) (ℤP.+-identityʳ (regs σ (regName (core SP))))) (IS.reads ag _ sp-in)
        st₀ : ∃ λ ρ′ → Ok ρ′ × (∀ p → In p rows → ρ′ (regName (place p)) ≡ regs σ (regName (place p)))
        st₀ = start Pl k t (regs σ) (IS.okay ag)
        ρ₀ = proj₁ st₀
        ok₀ = proj₁ (proj₂ st₀)
        σi : St
        σi = st (write sp0R sp ρ₀) (bytes σ)
        keeps-row : ∀ p → In p rows → regs σi (regName (place p)) ≡ regs σ (regName (place p))
        keeps-row p i = trans (frame sp0R sp ρ₀ (regName (place p)) (sp0-own Pl p i)) (proj₂ (proj₂ st₀) p i)
        agi : ∀ W → At.SW._≈_ W t σi s
        agi W = record
          { okay  = write-ok sp0R sp ρ₀ ok₀
          ; reads = λ p i → trans (cong (mod2 (bits (regW (place p)))) (keeps-row p i)) (IS.reads ag p i)
          ; holds = IS.holds ag
          ; full  = IS.full ag }
        enter : Stack (reg s SP) ≡ True → Enter t σ [] [] (cv (+ t)) σi
        enter e = (λ a → refl) , write-ok sp0R sp ρ₀ ok₀ , tt
          , trans (cong (mod2 32) (keeps-row _ sp-in)) (sym (cong (mod2 32) (ℤP.+-identityʳ (regs σ (regName (core SP))))))
          , write-read sp0R sp ρ₀ ok₀ (sp0-fits Pl t) (mod2-< 32 (regs σ (regName (core SP)) ℤ.- + 0))
          , tt , (λ _ _ ()) , trans (cong Stack sp-is) e
        entered : Stack (reg s SP) ≡ True → Enter t σ (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σi
        entered e = enter-with {c = cv (+ t)} (gives t (regs σ)) keeps-row (enter e)

      done-ok′ : ∀ {σ s t e s′} → At.SW._≈_ W₁ k σ s → Done (callees (suc n)) t s e s′
               → ∃ λ σ′ → done W₁ t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ σ′ e × At.SW._≈_ W₁ k σ′ s′
      done-ok′ {σ} {s} {_} {e} {s′} ag (f , i , refl , k′ , w , kp) =
        by (R.arm-returns cfg F (RFof t) W₂ (PWof t) tmp (T W₂ t) cv (callees n) (words f) (shallow t) (listed f i) (flat Pl W₂ t) hole (+ t) (Sa.agi W₂) w)
        where
        t = entry f
        W₂ = callsAt n t
        module Sa = Start ag t
        gs = callGs cfg t [] []
        vs = callGv cfg (regs σ) t [] []
        Goal : Set
        Goal = ∃ λ σ′ → done W₁ t gs vs (cv (+ t)) σ σ′ e × At.SW._≈_ W₁ k σ′ s′
        by : (∃ λ τ → Graph.Runs cfg F (RFof t) W₂ (cut hole (+ entry f) (piecesAll (words f))) (+ t) Sa.σi e (fRet [] τ) × At.SW._≈_ W₂ t τ s′) → Goal
        by (τ , r , agτ) = σ′ , done-of n k (func f) (found f i) (Sa.entered k′) (Body.bRet (found f i) r refl) leave , after
          where
          module Wr = Written k (regs σ) (regs τ) (IS.okay ag)
          σ′ : St
          σ′ = st (clobWrites k (cv (+ t)) Wr.given (regs σ)) (bytes τ)
          ok′ = wb-ok k Wr.given (clobs t) (regs σ) (IS.okay ag)
          full′ : ∀ a → bytes τ a ≡ + mod2 8 (bytes τ a)
          full′ a = trans (IS.holds agτ a) (cong +_ (sym (trans (cong (mod2 8) (IS.holds agτ a)) (mod2-id 8 (IS.full agτ a)))))
          Split : Place State → Set
          Split p = (elem (regName (place p)) (clobs t) ≡ True × view (regs σ′) (place p) ≡ view (regs τ) (place p))
                  ⊎ (elem (regName (place p)) (clobs t) ≡ False × view (regs σ′) (place p) ≡ view (regs σ) (place p))
          split : ∀ p → In p rows → Split p
          split p j = Wr.reads-after p j (clobs t) (clob-own Pl t p j)
          -- a result the convention clobbers is the callee's
          result : ∀ m → elem m (rets f) ≡ True → clobB (cv (+ t)) m ≡ True → regs σ′ m ≡ regs τ m
          result m q c = at (ret-rows Pl f i m q)
            where
            at : (∃ λ p → In p rows × regName (place p) ≡ m) → regs σ′ m ≡ regs τ m
            at (p , j , refl) = on (split p j)
              where
              on : Split p → regs σ′ (regName (place p)) ≡ regs τ (regName (place p))
              on (inj₁ (_ , v)) = trans (canon Pl k (regs σ′) ok′ p j) (trans (cong +_ v) (sym (canon Pl t (regs τ) (IS.okay agτ) p j)))
              on (inj₂ (x , _)) = ⊥-elim (bad (trans (sym (clob-all Pl t p j c)) x))
                where bad : True ≡ False → ⊥
                      bad ()
          leave : Leave k (cv (+ t)) (SP′.fRets (func f)) (callerBase σ gs vs) σ τ σ′
          leave = leave-of k (cv (+ t)) (rets f) (callerBase σ gs vs) {σ} {τ} {σ′} Wr.given (λ _ → refl) ok′ (λ _ → refl) result full′
          after : At.SW._≈_ W₁ k σ′ s′
          after = record
            { okay  = ok′
            ; reads = λ p j → row p j (split p j)
            ; holds = IS.holds agτ
            ; full  = IS.full agτ }
            where
            row : ∀ p → In p rows → Split p → view (regs σ′) (place p) ≡ gets p s′
            row p j (inj₁ (_ , q)) = trans q (IS.reads agτ p j)
            row p j (inj₂ (c , q)) = trans q (trans (IS.reads ag p j) (kp p j c))

      cut-in′ : ∀ {σ s t e} → At.SW._≈_ W₁ k σ s → Cut (callees (suc n)) t s e
              → World.cut W₁ t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ e
      cut-in′ {σ} {s} {_} {e} ag (f , i , refl , k′ , w) =
        by (R.arm-run cfg F (RFof t) W₂ (PWof t) tmp (T W₂ t) cv (callees n) (words f) (shallow t) (listed f i) (flat Pl W₂ t) hole (+ t) (Sa.agi W₂) w)
        where
        t = entry f
        W₂ = callsAt n t
        module Sa = Start ag t
        by : _ → _
        by (_ , r , B.sCut) = Sa.σi , Sa.entered k′ , Body.bCut (found f i) r

    -- | In the world the program's own calls make, nested so deep, a call
    -- does what the callee does.
    agreed : ∀ n k → R.Agreed cfg F (RFof k) (callsAt n k) (PWof k) tmp (T (callsAt n k) k) cv (callees n)
    agreed zero    k = record { done-ok = λ _ () ; cut-in = λ _ () }
    agreed (suc n) k = deeper n (agreed n) k

    -- | A function of the program, run until it returns, its calls nested
    -- at most so deep: the IR's program runs from it with the same events
    -- and returns, in the same state.
    prog-returns : ∀ n f → Ix.In f fs → ∀ {σ s e s′} → At.SW._≈_ (callsAt n (entry f)) (entry f) σ s
                 → Walk (callees n) (words f) (reg s LR) (Hd f) (+ entry f) s e (home s′)
                 → ∃ λ τ → RunsAt n (entry f) σ e (HM.Just τ) × At.SW._≈_ (callsAt n (entry f)) (entry f) τ s′
    prog-returns n f i {σ} {s} {e} {s′} ag w = by (R.arm-returns cfg F (RFof t) Wn (PWof t) tmp (T Wn t) cv (callees n) (words f) (agreed n t) (listed f i) (flat Pl Wn t) hole (+ t) ag w)
      where
      t = entry f
      Wn = callsAt n t
      by : (∃ λ τ → Graph.Runs cfg F (RFof t) Wn (cut hole (+ t) (piecesAll (words f))) (+ t) σ e (fRet [] τ) × At.SW._≈_ Wn t τ s′)
         → ∃ λ τ → RunsAt n t σ e (HM.Just τ) × At.SW._≈_ Wn t τ s′
      by (τ , r , agτ) = τ , Body.bRet (found f i) r refl , agτ

    -- | And through the passes: whatever they make of this program, as their
    -- theorem says it (the two halves of Anamorph.Flow.Pipeline.Frame's Joins:
    -- from callers of G, at calls where Q holds), a call the machine makes and that
    -- returns, the last program makes with the same events, and leaves the
    -- machine's memory; one the machine is stopped in, it is stopped in.
    module Through {G : Good} {Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set} {D : Dones} {K : Cuts}
      (j-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q n k tv args avs c σ → done (callsAt n k) tv args avs c σ σ′ ev
              → Σ St (λ ρ′ → D n k tv args avs c σ ρ′ ev × SameMem σ′ ρ′))
      (j-cut  : ∀ n k {tv args avs c σ ev} → G k σ args avs → Q n k tv args avs c σ → World.cut (callsAt n k) tv args avs c σ ev → K n k tv args avs c σ ev)
      (n k t : ℕ) {σ : St} {s : State} (ag : At.SW._≈_ (callsAt n k) k σ s) where

      -- | What the call gives, by the target's signature.
      gs : List Reg
      gs = callGs cfg t [] []
      vs : List ℕ
      vs = callGv cfg (regs σ) t [] []

      module _ (g : G k σ gs vs) (q : Q n k t gs vs (cv (+ t)) σ) where
        through : ∀ {e s′} → Done (callees n) t s e s′ → ∃ λ ρ → D n k t gs vs (cv (+ t)) σ ρ e × (∀ a → bytes ρ a ≡ + mem s′ a)
        through {e} {s′} d = by (R.Agreed.done-ok (agreed n k) ag d)
          where
          by : (∃ λ σ′ → done (callsAt n k) t gs vs (cv (+ t)) σ σ′ e × At.SW._≈_ (callsAt n k) k σ′ s′)
             → ∃ λ ρ → D n k t gs vs (cv (+ t)) σ ρ e × (∀ a → bytes ρ a ≡ + mem s′ a)
          by (σ′ , r , a) = on (j-done n k {t} {gs} {vs} {cv (+ t)} {σ} {σ′} {e} g q r)
            where
            on : (∃ λ ρ → D n k t gs vs (cv (+ t)) σ ρ e × (∀ x → bytes σ′ x ≡ bytes ρ x)) → ∃ λ ρ → D n k t gs vs (cv (+ t)) σ ρ e × (∀ x → bytes ρ x ≡ + mem s′ x)
            on (ρ , r′ , m) = ρ , r′ , λ x → trans (sym (m x)) (IS.holds a x)

        through-cut : ∀ {e} → Cut (callees n) t s e → K n k t gs vs (cv (+ t)) σ e
        through-cut {e} d = j-cut n k {t} {gs} {vs} {cv (+ t)} {σ} {e} g q (R.Agreed.cut-in (agreed n k) ag d)
