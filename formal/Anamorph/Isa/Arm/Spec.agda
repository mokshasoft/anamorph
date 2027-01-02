-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Isa.Arm.Insn, which agda2hs compiles;
-- formal/check.sh refuses what --safe would.)
--
-- ARM's instructions (ARMv7-A/R Architecture Reference Manual, ARM DDI
-- 0406C), as the manual's pseudocode has them: what both instruction sets,
-- A32 and Thumb-2, do once decoded. Trusted, so written to be read beside
-- the manual: a subtraction is AddWithCarry of the complement (A2.2.1), not
-- what the lifter makes of it.
--
-- So far: data processing (A8.8), on operands the shifter makes (A8.4),
-- multiplies, movt and clz, bit fields and extensions, loads and stores of one register, with their
-- conditions (A8.3). An instruction
-- that writes the pc is a jump, and not among these.
module Anamorph.Isa.Arm.Spec where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_; _∨_)
open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≡ᵇ_; _≤_)
open import Data.Nat.DivMod using (_%_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)

open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Memory using (Mem; readLE; writeLE)
open import Anamorph.Word using (and; or; xor; inv; shl; shr; sar; bit; mod2; signed; clz)
open import Anamorph.Word.Insert using (insert)
open import Anamorph.Word.Slice using (slice)

-- ---------------------------------------------------------------------------
-- The state

-- | The registers r0 to r14, the flags, and memory. (The pc is no register
-- here: an instruction is given its address.)
record State : Set where
  constructor state
  field
    reg   : Rn → ℕ
    fl    : Flags
    mem   : Mem
open State public

-- | A register's number, and whether two are one.
numR : Rn → ℕ
numR R0  = 0
numR R1  = 1
numR R2  = 2
numR R3  = 3
numR R4  = 4
numR R5  = 5
numR R6  = 6
numR R7  = 7
numR R8  = 8
numR R9  = 9
numR R10 = 10
numR R11 = 11
numR R12 = 12
numR SP  = 13
numR LR  = 14
numR PC  = 15

setR : Rn → ℕ → (Rn → ℕ) → Rn → ℕ
setR d v r n = if numR n ≡ᵇ numR d then v else r n

-- | What a register operand reads: the pc is where the instruction is, and 8
-- more (A32) or 4 (Thumb): given here.
rd : ℕ → State → Rn → ℕ
rd pc s PC = pc
rd pc s n  = reg s n

-- ---------------------------------------------------------------------------
-- Conditions (A8.3, table A8-1)

holds : Cond → Flags → Bool
holds CEq f = Z f
holds CNe f = not (Z f)
holds CCs f = C f
holds CCc f = not (C f)
holds CMi f = N f
holds CPl f = not (N f)
holds CVs f = V f
holds CVc f = not (V f)
holds CHi f = C f ∧ not (Z f)
holds CLs f = not (C f ∧ not (Z f))
holds CGe f = not (less f)                     -- less: N is not V
holds CLt f = less f
holds CGt f = not (less f) ∧ not (Z f)
holds CLe f = not (not (less f) ∧ not (Z f))
holds CAl f = true

-- ---------------------------------------------------------------------------
-- The shifter (A8.4.3, Shift_C): a value, and the carry it leaves

shiftC : ShiftK → ℕ → ℕ → Bool → ℕ × Bool
shiftC k   x zero      c = x , c
shiftC Lsl x n@(suc _) c = shl 32 x n , shlOut 32 x n
shiftC Lsr x n@(suc _) c = shr 32 x n , shrOut x n
shiftC Asr x n@(suc _) c = sar 32 x n , sarOut 32 x n
shiftC Ror x n@(suc _) c = r , bitOf r 31
  where r = rotr 32 x (n % 32)

-- | RRX: one to the right, the carry in at the top.
rrxC : ℕ → Bool → ℕ × Bool
rrxC x c = or 32 (shr 32 x 1) (shl 32 (bit c) 31) , bitOf x 0

-- | The second operand.
op2 : ℕ → State → Op2 → ℕ × Bool
op2 pc s (Imm v Nothing)  = mod2 32 v , C (fl s)
op2 pc s (Imm v (Just c)) = mod2 32 v , c
op2 pc s (Plain m)        = rd pc s m , C (fl s)
op2 pc s (ByImm m k n)    = shiftC k (rd pc s m) ∣ n ∣ (C (fl s))
op2 pc s (Rrx m)          = rrxC (rd pc s m) (C (fl s))
op2 pc s (ByReg m k r)    = shiftC k (rd pc s m) (rd pc s r % 256) (C (fl s))

-- ---------------------------------------------------------------------------
-- Data processing

-- | A result, and the carry and overflow if the flags are set.
record Res : Set where
  constructor res
  field
    val : ℕ
    cy  : Bool
    ov  : Bool
open Res public

logic : ℕ → Bool → Flags → Res
logic x c f = res x c (V f)

arith : Sum → Res
arith s = res (value s) (carry s) (over s)

-- | Of the first operand x, the second y with the shifter's carry c, and
-- the flags before.
alu : Dp → ℕ → ℕ → Bool → Flags → Res
alu OAnd x y c f = logic (and 32 x y) c f
alu OEor x y c f = logic (xor 32 x y) c f
alu OOrr x y c f = logic (or 32 x y) c f
alu OBic x y c f = logic (and 32 x (inv 32 y)) c f
alu OMov x y c f = logic y c f
alu OMvn x y c f = logic (inv 32 y) c f
alu OAdd x y c f = arith (addWith 32 x y false)
alu OAdc x y c f = arith (addWith 32 x y (C f))
alu OSub x y c f = arith (addWith 32 x (inv 32 y) true)
alu OSbc x y c f = arith (addWith 32 x (inv 32 y) (C f))
alu ORsb x y c f = arith (addWith 32 (inv 32 x) y true)
alu ORsc x y c f = arith (addWith 32 (inv 32 x) y (C f))

flagsOf : Res → Flags
flagsOf r = flags (isNeg 32 (val r)) (isZero (val r)) (cy r) (ov r)

result : ℕ → State → Dp → Rn → Op2 → Res
result pc s o n b = alu o (rd pc s n) (proj₁ (op2 pc s b)) (proj₂ (op2 pc s b)) (fl s)

-- | A result to rd, its flags kept if S says so.
put : Bool → Rn → Res → State → State
put sf d r s = state (setR d (val r) (reg s)) (if sf then flagsOf r else fl s) (mem s)

-- ---------------------------------------------------------------------------
-- Multiplies, movt and clz (A8.8)

-- | A result whose flags are N and Z alone (ARMv6 on).
kept : ℕ → Flags → Res
kept v f = logic v (C f) f

addend : ℕ → State → Maybe Rn → ℕ
addend pc s Nothing  = 0
addend pc s (Just a) = rd pc s a

-- | n bits of x from bit o, as a number or as a signed one in 32 bits.
field′ : Bool → ℕ → ℕ → ℕ → ℕ
field′ sg o n x = if sg then mod2 32 (signed n (slice o n x)) else slice o n x

-- | The operands' product, as the manual has it: SInt or UInt of each.
product : Bool → ℕ → ℕ → ℤ
product sg x y = if sg then signed 32 x ℤ.* signed 32 y else + x ℤ.* + y

-- | What an accumulating one adds: the pair high:low, signed alike.
accumulated : Bool → Bool → ℕ → ℕ → ℤ
accumulated sg ac lo hi = if ac then (if sg then signed 64 (join 32 hi lo) else + join 32 hi lo) else + 0

-- | 64 bits to two registers.
putPair : Bool → Rn → Rn → ℕ → State → State
putPair sf lo hi v s = state (setR lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s)))
  (if sf then flags (isNeg 64 v) (isZero v) (C (fl s)) (V (fl s)) else fl s) (mem s)

-- ---------------------------------------------------------------------------
-- Loads and stores (A8.8, LDR to STRH), of the bytes from an address up,
-- lowest first (little-endian; an address that is no multiple of the size is
-- allowed, as with SCTLR.A 0). Bytes past the end of the address space are
-- the next ones here; the manual says nothing of them.

-- | The base: of the pc, its word's address (Align(PC, 4)).
base : ℕ → State → Rn → ℕ
base pc s PC = pc ∸ pc % 4
base pc s n  = reg s n

-- | The base with its offset (offset_addr).
moved : ℕ → State → Rn → Bool → Op2 → ℕ
moved pc s n true  b = mod2 32 (+ base pc s n ℤ.+ + proj₁ (op2 pc s b))
moved pc s n false b = mod2 32 (+ base pc s n ℤ.- + proj₁ (op2 pc s b))

address : ℕ → State → Addr → ℕ
address pc s (At n add b Post) = base pc s n
address pc s (At n add b _)    = moved pc s n add b

-- | The registers, the base written back.
back : ℕ → State → Addr → Rn → ℕ
back pc s (At n add b Off) = reg s
back pc s (At n add b _)   = setR n (moved pc s n add b) (reg s)

bytesIn : Size → ℕ
bytesIn SByte = 1
bytesIn SHalf = 2
bytesIn SWord = 4

-- | What a load gives: the number in the bytes, or as signed.
loaded : Size → Bool → Mem → ℕ → ℕ
loaded sz sg m a = if sg then mod2 32 (signed (8 * bytesIn sz) v) else v
  where v = mod2 (8 * bytesIn sz) (+ readLE 8 (bytesIn sz) m a)

-- ---------------------------------------------------------------------------
-- Several registers (A8.8, LDM to STMIB): each word's address is the one
-- before and 4, in 32 bits

plus : ℕ → ℤ → ℕ
plus b o = mod2 32 (+ b ℤ.+ o)

loads : Mem → ℕ → ℤ → List Rn → (Rn → ℕ) → Rn → ℕ
loads m b o []       r = r
loads m b o (t ∷ ts) r = setR t (loaded SWord false m (plus b o)) (loads m b (o ℤ.+ + 4) ts r)

stores : (Rn → ℕ) → ℕ → ℤ → List Rn → Mem → Mem
stores r b o []       m = m
stores r b o (t ∷ ts) m = stores r b (o ℤ.+ + 4) ts (writeLE 8 4 (plus b o) (r t) m)

-- | The base with something added, or as it was.
added : Maybe ℤ → Rn → (Rn → ℕ) → Rn → ℕ
added Nothing  n r = r
added (Just z) n r = setR n (plus (r n) z) r

exec : ℕ → Insn → State → State
exec pc (Jump _) s = s
exec pc Back s     = s
-- (the call's own part: lr at the next instruction; then the callee runs)
exec pc (Link _) s = put false LR (kept (plus pc (ℤ.- + 4)) (fl s)) s
exec pc (Leave n o z ts) s = state (loads (mem s) (reg s n) o ts (added z n (reg s))) (fl s) (mem s)
exec pc (Ldm n o z ts) s = state (loads (mem s) (reg s n) o ts (added z n (reg s))) (fl s) (mem s)
exec pc (Stm n o z ts) s = state (added z n (reg s)) (fl s) (stores (reg s) (reg s n) o ts (mem s))
exec pc (Bits sg o n d a b) s =
  put false d (kept (mod2 32 (+ field′ sg ∣ o ∣ ∣ n ∣ (proj₁ (op2 pc s b)) ℤ.+ + addend pc s a)) (fl s)) s
exec pc (Insert o n d a) s = put false d (kept (insert ∣ o ∣ ∣ n ∣ (addend pc s a) (rd pc s d)) (fl s)) s
exec pc (Ldr sz sg t a) s = state (setR t (loaded sz sg (mem s) (address pc s a)) (back pc s a)) (fl s) (mem s)
exec pc (Str sz t a) s =
  state (back pc s a) (fl s) (writeLE 8 (bytesIn sz) (address pc s a) (mod2 (8 * bytesIn sz) (+ rd pc s t)) (mem s))
exec pc (DataP o sf d n b) s = put sf d (result pc s o n b) s
exec pc (Test o n b)   s = state (reg s) (flagsOf (result pc s o n b)) (mem s)
exec pc (MulA sf d n m a) s = put sf d (kept (mod2 32 (+ rd pc s n ℤ.* + rd pc s m ℤ.+ + addend pc s a)) (fl s)) s
exec pc (MulS d n m a) s = put false d (kept (mod2 32 (+ rd pc s a ℤ.- + rd pc s n ℤ.* + rd pc s m)) (fl s)) s
exec pc (Long sg ac sf lo hi n m) s =
  putPair sf lo hi (mod2 64 (product sg (rd pc s n) (rd pc s m) ℤ.+ accumulated sg ac (rd pc s lo) (rd pc s hi))) s
exec pc (Maal lo hi n m) s = putPair false lo hi (mod2 64 (+ rd pc s n ℤ.* + rd pc s m ℤ.+ + rd pc s lo ℤ.+ + rd pc s hi)) s
exec pc (Top d v) s = put false d (kept (insert 16 16 (mod2 32 v) (rd pc s d)) (fl s)) s
exec pc (Zeros d m) s = put false d (kept (clz 32 (rd pc s m)) (fl s)) s

-- | An instruction with its condition: nothing, where it does not hold.
step : ℕ → Cond → Insn → State → State
step pc c i s = if holds c (fl s) then exec pc i s else s

-- | The address a return goes to: lr, or what it loads, from above the
-- registers of its list.
lands : Insn → State → ℕ
lands (Leave n o _ ts) s = loaded SWord false (mem s) (plus (reg s n) (o ℤ.+ + (4 * length ts)))
lands _                s = reg s LR

-- | Where it goes: the next, at nx, or where a jump says (A8.8, B). (A
-- return, `lands`, is for who runs it: Anamorph.Isa.Arm.Run.)
goes : ℕ → ℕ → Cond → Insn → State → ℕ
goes pc nx c (Jump o) s = if holds c (fl s) then plus pc o else nx
goes pc nx c _        s = nx

-- ---------------------------------------------------------------------------
-- The instructions there are

-- | A shift by a constant is of at most 32.
Good2 : Op2 → Set
Good2 (ByImm _ _ n) = ∣ n ∣ ≤ 32 × n ≡ + ∣ n ∣
Good2 _             = ⊤

-- | Some bits, all of them in the register.
record Inside (o n : ℤ) : Set where
  constructor inside
  field
    {from count} : ℕ
    isFrom  : o ≡ + from
    isCount : n ≡ + suc count
    fits32  : from + suc count ≤ 32

-- | Two registers for one result are not one.
Two : Rn → Rn → Set
Two lo hi = (lo ≡ PC → ⊥) × (hi ≡ PC → ⊥) × (hi ≡ lo → ⊥)

-- | A base written back is not the pc, and not what is loaded.
GoodA : Addr → Set
GoodA (At n _ b Off) = Good2 b
GoodA (At n _ b _)   = (n ≡ PC → ⊥) × Good2 b

Apart : Rn → Addr → Set
Apart t (At n _ _ Off) = ⊤
Apart t (At n _ _ _)   = n ≡ t → ⊥

-- | Registers, none of them the pc, each once.
Out : Rn → List Rn → Set
Out t []       = ⊤
Out t (u ∷ us) = (t ≡ u → ⊥) × Out t us

Once : List Rn → Set
Once []       = ⊤
Once (t ∷ ts) = (t ≡ PC → ⊥) × Out t ts × Once ts

-- | A base changed is not loaded.
Free : Maybe ℤ → Rn → List Rn → Set
Free Nothing  n ts = ⊤
Free (Just _) n ts = Out n ts

-- | And no result goes to the pc: that is a jump.
Good : Insn → Set
Good (DataP _ _ d _ b) = (d ≡ PC → ⊥) × Good2 b
Good (Test _ _ b)      = Good2 b
Good (MulA _ d _ _ _)  = d ≡ PC → ⊥
Good (MulS d _ _ _)    = d ≡ PC → ⊥
Good (Long _ _ _ lo hi _ _) = Two lo hi
Good (Maal lo hi _ _)  = Two lo hi
Good (Top d _)         = d ≡ PC → ⊥
Good (Zeros d _)       = d ≡ PC → ⊥
Good (Bits _ o n d _ b) = (d ≡ PC → ⊥) × Good2 b × Inside o n
Good (Insert o n d _)  = (d ≡ PC → ⊥) × Inside o n
Good (Ldr _ _ t a)     = (t ≡ PC → ⊥) × GoodA a × Apart t a
Good (Str _ _ a)       = GoodA a
Good (Jump _)          = ⊤
Good Back              = ⊤
Good (Link _)          = ⊤
Good (Leave n _ z ts)  = (n ≡ PC → ⊥) × Once ts × Free z n ts
Good (Ldm n _ z ts)    = (n ≡ PC → ⊥) × Once ts × Free z n ts
Good (Stm n _ _ ts)    = (n ≡ PC → ⊥) × Once ts
