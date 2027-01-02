-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | Small whole functions, in Thumb-2 machine code, through the whole
-- decompiler: what the C of each must, or must not, say. For what only
-- shows when the passes work together (the frame, the signatures, the
-- printer); what the C computes is the round trip's job.
module Functions
  ( functionTests
  ) where

import           Data.Either (isLeft)
import           Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Disasm.Core (Image(Image, imgRead, imgSpans), Isa(isaSem), Semantics(semRegs))
import           Disasm.Decompile
  ( Form(AsC)
  , Printed(prInImage, prRefused)
  , analyse
  , decompileFunc
  , decompileInStepsB
  , decompileNoted
  , functionsOf
  , prText
  )
import           Disasm.Decompile.Addressed (addressed)
import           Disasm.Decompile.Bridge (blockU)
import           Disasm.Decompile.CFG (BlockOf(Block), TBlock, TTerm(TTIf, TTRet))
import           Disasm.Decompile.Flow (widthsOneOf)
import           Disasm.Decompile.Frame
  ( Frame(frBlocks, frEscaped, frIncoming, frNote)
  , OnStack(OnStack)
  , framePass
  )
import           Disasm.Decompile.Modules (files)
import qualified Disasm.Decompile.Pointers as Ptr (Place(Field, Var), structName)
import           Disasm.Decompile.Print (Record(Record), recordsIn)
import           Disasm.Decompile.Rename (Refused(refOld))
import           Disasm.Decompile.Todo (Open(opName), Want(Comment, File, Name, Unclear), todo)
import           Disasm.Decompile.Webs (splitPointers)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Sub)
  , Expr(Bin, MemE, RegE, Rel, ZExt)
  , KnownW
  , Reg(Reg, regName)
  , RelOp(Eq)
  , Res(Res)
  , Stmt(Call, Set, Store)
  , SW(SW16, SW8)
  , W(W32, W8)
  , cnst
  , reg
  , std
  )
import           Disasm.ISA.Thumb2 (isa)
import           Disasm.Notes
  ( Field(Field)
  , FuncNote(FuncNote, fnName, fnTypes)
  , GlobalNote(gnComment, gnName, gnType)
  , Item(OfFunc)
  , Notes(nFiles, nFuncs, nGlobals, nStructs)
  , Scalar(I16, I8, U16, U32, U8)
  , Struct(Struct)
  , Type(Array, Scalar, Structs)
  , noFunc
  , noGlobal
  , noNotes
  )
import           Disasm.Notes.Edit (setSkip, setUnclear)
import           Kept (keptSame)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( (.&&.)
  , (===)
  , arbitraryBoundedEnum
  , choose
  , conjoin
  , counterexample
  , elements
  , forAll
  , listOf
  , once
  , property
  , resize
  , testProperty
  )

-- | Flash from 0x08000000: each function's halfwords 0x40 bytes apart, and
-- @bx lr@ everywhere else.
image :: [[Word16]] -> Image
image fs = Image { imgSpans = [(flash, 0x200)], imgRead = byte }
  where
    byte a | a >= flash, a < flash + 0x200 =
               let w = halfword (fromIntegral (a - flash) `div` 2)
               in Just (fromIntegral (if even a then w `mod` 256 else w `div` 256))
           | otherwise = Nothing
    halfword i = case drop (i `mod` 32) (concat (take 1 (drop (i `div` 32) fs))) of { (x : _) -> x; [] -> 0x4770 }

flash :: Word64
flash = 0x08000000

functionTests :: TestTree
functionTests = testGroup "whole functions"
  [ testProperty "a slot read only by the branch that ends a block is read" $ once $
      let fr = framePass regs 8 (const (OnStack [] [])) [] 0
                 [ Block 0 [ Set sp (Bin Sub (RegE sp) (cnst 8)), Store (RegE sp) (RegE (r32 "r1"))
                           , Set (r32 "r0") (ZExt (MemE (Bin Add (RegE sp) (cnst 1)) :: Expr 'W8)) ]
                           (TTIf (Rel Eq (MemE (RegE sp) :: Expr 'W8) (cnst 0)) 16 16)
                 , Block 16 [Set sp (Bin Add (RegE sp) (cnst 8))] (TTRet []) ]
      in counterexample (show (frBlocks fr)) (not ("sp0" `isInfixOf` show (frBlocks fr)))
  , -- A result left on the stack is read at sp0 + its offset: sp0 at the
    -- stack pointer's width, as everywhere else in the function (it was read
    -- at 64 bits on a 32-bit machine, found by the width check)
    testProperty "a result on the stack reads sp0 at the width the function has it" $ once $
      let fr = framePass regs 8 (const (OnStack [] [])) [(0, 32)] 0
                 [ Block 0 [Set (r32 "r0") (RegE sp)] (TTRet []) ]
      in counterexample (show (frBlocks fr)) (widthsOneOf regs [map blockU (frBlocks fr)] [])
  , -- A frame read through a pointer made of the stack
    -- pointer (here [sp & ~15], which may be the caller's stack arguments)
    -- is no read at a known sp0 + c: the function's frame is on the shared
    -- stack (its stack laid out as the machine's), not C variables with no
    -- stack arguments
    testProperty "a frame read through sp & ~15 is on the shared stack" $ once $
      let fr = framePass regs 8 (const (OnStack [] [])) [] 0
                 [ Block 0 [ Set (r32 "r0") (MemE (Bin And (RegE sp) (cnst 0xfffffff0))) ] (TTRet []) ]
      in counterexample (show (frNote fr, frIncoming fr, frBlocks fr)) (frEscaped fr)
  , testProperty "the width check: one width per name over the versions, a machine register's its own" $ once $
      let at :: KnownW w => SW w -> String -> TBlock
          at w n = Block 0 [Set (Reg n w) (cnst 1)] (TTRet [])
          v1 = [blockU (at SW8 "x")]
      in conjoin
           [ counterexample "same width" (widthsOneOf regs [v1, [blockU (at SW8 "x")]] [])
           , counterexample "two widths" (not (widthsOneOf regs [v1, [blockU (at SW16 "x")]] []))
           , counterexample "r0 not at its own" (not (widthsOneOf regs [[blockU (at SW16 "r0")]] []))
           , counterexample "a web's name at its own's" (widthsOneOf regs [v1, [blockU (at SW8 "x_2")]] [("x_2", "x")])
           , counterexample "a web's name not at its own's" (not (widthsOneOf regs [v1, [blockU (at SW16 "x_2")]] [("x_2", "x")])) ]
  , -- push {r7}; sub sp,#12; add r7,sp,#0; str r0,[r7,#4]; ldr r3,[r7,#4];
    -- mov r0,r3; adds r7,#12; mov sp,r7; ldr r7,[sp],#4; bx lr
    check "a frame pointer changed in the epilogue keeps no frame in memory" 0
      [[0xB480, 0xB083, 0xAF00, 0x6078, 0x687B, 0x4618, 0x370C, 0x46BD, 0xF85D, 0x7B04, 0x4770]]
      ["return r0"] ["frame["]
  , -- sub sp,#16; mov r1,sp; str r1,[r0]; ldrh.w r0,[sp,#16]; add sp,#16; bx lr
    -- The frame's address escapes, but only as one of its locals' (sp0 - 16):
    -- under the premise that a pointer stays in its object
    -- it reaches no stack argument, so the program needs no shared stack
    -- (alone, its result unknown, the argument it returns is read by none).
    check "a frame in memory starts with the stack argument in it" 1 stackArg
      ["*r0 = sp0 - 0x10;"] ["stack_sp"]
  , -- The same with --no-object-bounds: no premise, the frame on the shared
    -- stack as the theorem keeps it, and its caller too
    strictly "with no object bounds an escaped frame is on the shared stack" True noNotes stackArg
      ["no object bounds assumed", "stack_sp = sp0 - 0x10", "*r0 = sp0 - 0x10;"] []
  , -- Without the option, a function calling a stack walker named in the
    -- notes is printed so too (here the callee is named backtrace)
    strictly "a stack walker's caller is on the shared stack" False
      (noNotes { nFuncs = M.singleton (flash + 0x40) (noFunc { fnName = Just "backtrace" }) }) stackArg
      ["it calls a stack walker", "no object bounds assumed"] []
  , -- cmp r0,r1; it eq; sxtheq r2,r2; ldrh.w ip,[r3]; add r2,ip; strh r2,[r3]; bx lr
    -- The low 16 bits are the same either way, so the lowered value reads
    -- no r0 and r1, and the typed one does: it is printed all the same.
    check "a value reads what only its typed form does" 0
      [[0x4288, 0xBF08, 0xB212, 0xF8B3, 0xC000, 0x4462, 0x801A, 0x4770]]
      ["r0 == r1", "*r3 = "] ["FW_REFUSED"]
  , -- push {r1,r2,r3}; sub sp,#8; add r3,sp,#8; str r3,[sp,#4]; ldr r0,[r3,#12];
    -- add sp,#8; add sp,#12; bx lr
    -- `va_start` on ARM: the argument registers stored next to sp0 (the
    -- home area) are one object with the stack arguments, and the pointer
    -- made below sp0 reads past it: its callers' slots
    -- are on the shared stack.
    check "a pointer into the argument registers stored at the entry reaches the stack arguments" 0
      [vaStart]
      ["an address of its incoming arguments escapes"] []
  , -- Put back into its image a function has the machine's stack: what
    -- says where its frame is on the program's becomes an array of its own
    -- (here of the caller of the one above), but not where it walks over its
    -- stack arguments, which no C puts beside that array.
    -- Nor its caller, which passes it them in that array.
    testProperty "in its image a function has a frame of its own" $ once $
      case decompileNoted isa (image (stackArg ++ [vaStart])) noNotes [flash, flash + 0x40, flash + 0x80] of
        Right [caller, callee, walker] -> counterexample (concatMap prText [caller, callee, walker] ++ show (map prInImage [caller, callee, walker])) $
          conjoin [ says (prText caller) ["extern uint8_t stack_[];", "extern volatile uint32_t stack_sp;"] []
                  , counterexample "its 16 bytes" (case prInImage caller of { Right (array, sp) -> "uint8_t frame[0x" `isPrefixOf` array && "uint32_t stack_sp = (uint32_t)(uintptr_t)&frame[0x10];" == sp; _ -> False })
                  , counterexample "the walker is refused" (either ("its stack arguments escapes" `isInfixOf`) (const False) (prInImage walker)) ]
        other -> counterexample (either id (concatMap prText) other) (property False)
  , testProperty "nor has a caller of one that walks over its stack arguments" $ once $
      case decompileNoted isa (image (take 1 stackArg ++ [vaStart])) noNotes [flash, flash + 0x40] of
        Right [caller, _] -> counterexample (prText caller ++ show (prInImage caller)) (either ("it calls a function that takes its arguments" `isPrefixOf`) (const False) (prInImage caller))
        other -> counterexample (either id (concatMap prText) other) (property False)
  , testProperty "a record its text names is declared" $ once $
      let r = Record "20000100" 0x20000100 8 [(0, 8), (4, 32)] M.empty
      in conjoin [ counterexample "named" (length (recordsIn regs 8 [r] [] ["x = rec_20000100[*(uint32_t *)(sp0 - 8) & 1].f0;"]) == 1)
                 , counterexample "not named" (null (recordsIn regs 8 [r] [] ["x = rec_20000100_8[0].f0;"])) ]
  , -- push {lr}; sub sp,#12; strh.w r1,[sp]; bl (the function above); add sp,#12; pop {pc}
    -- The callee's frame address escapes only as a local's (a pointer stays
    -- in its object), so its stack argument is a parameter
    -- like any, passed as one, and no frame is on a shared stack.
    together "a parameter only passed on, on the stack" stackArg
      ["sub_8000000(volatile uint32_t *r0, uint32_t r1)", "sub_8000040(r0, (uint16_t)r1)", "uint16_t stk_0)", "return stk_0;"] ["r1 = 0", "stack_sp"]
  , -- push {lr}; sub sp,#12; ldr r2,[sp,#16]; str r2,[sp]; bl (ldr r0,[sp]; bx lr); add sp,#12; pop {pc}
    -- Nothing calls it, so the registers before the stack are parameters too.
    check "a stack argument passed on as a stack argument" 0
      [[0xB500, 0xB083, 0x9A04, 0x9200, 0xF000, 0xF81A, 0xB003, 0xBD00], [0x9800, 0x4770]]
      ["(uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3, uint32_t stk_0)", "sub_8000040(stk_0)"] []
  , -- ldr r0,[pc,#0]; bx lr; .word 0x20000100
    check "a variable only its address is taken of" 0 [[0x4800, 0x4770, 0x0100, 0x2000]]
      ["extern volatile uint8_t g_20000100;", "(uint32_t)&g_20000100"] []
  , -- adds r0,#1; b L; bx lr; L: adds r0,#2; bx lr; and apart, as data,
    -- what reads as bl L
    check "data read as a call into a function is no call" 0 [[0x3001, 0xE000, 0x4770, 0x3002, 0x4770], [0xF7FF, 0xFFE1]]
      ["uint32_t sub_8000000("] ["sub_8000006"]
  , -- push {r4,lr}; lsrs r0,r1; blx r3; pop {r4,pc}
    check "a call through a pointer keeps the code bit" 0 [[0xB510, 0x40C8, 0x4798, 0xBD10]]
      ["(*(uint32_t (*)(uint32_t, uint32_t, uint32_t, uint32_t))r3)("] ["0xfffffffe"]
  , -- push {r4,r5,r6,lr}; lsr.w r1,r5,r4; blx r3; pop {r4,r5,r6,pc}
    check "an argument of a call through a pointer has its register's width" 0
      [[0xB570, 0xFA25, 0xF104, 0x4798, 0xBD70]]
      ["fw_shr(r5, r4 & 0xff, 32)"] []
  , -- push {lr}; sub sp,#12; str r3,[sp]; blx r3; add sp,#12; pop {pc}
    -- A call through a pointer passes the stack arguments some function of
    -- the program takes, the widest at each offset: here none (its only
    -- function takes none), so the store that filled a guessed slot is
    -- gone (the slots written next to the stack pointer were guessed as
    -- its arguments before: in the round trips only pushed registers).
    check "a call through a pointer passes the program's stack arguments" 0
      [[0xB500, 0xB083, 0x9300, 0x4798, 0xB003, 0xBD00]]
      ["))r3)(r0, r1, r2, r3);"] ["sp0"]
  , -- the address of a function: nowhere; in data; made by movw and movt; by
    -- adding pc to a literal, forward and back; in a call only
    testProperty "a function whose address is a value may be called through a pointer" $ once $
      let used i fs = not (S.null (addressed isa (fromMaybe (error "no semantics") (isaSem isa)) (S.fromList [at3 0, at3 1]) (image fs) (S.fromList [at3 i])))
      in [ used 1 [[0x4770], [0x4770]]
         , used 1 [[0x4770], [0x4770], [0x0041, 0x0800]]
         , used 1 [[0xF240, 0x0341, 0xF6C0, 0x0300, 0x4718], [0x4770]]
         , used 1 [[0x4B01, 0x447B, 0x4718, 0xBF00, 0x003B, 0x0000], [0x4770]]
         , used 0 [[0x4770], [0x4B01, 0x447B, 0x4718, 0xBF00, 0xFFBB, 0xFFFF]]
         , used 1 [[0xB508, 0xF000, 0xF81D, 0xBD08], [0x4770]] ]
         === [False, True, True, True, True, False]
  , -- push {r4,lr}; ldr r3,=f1|1; blx r3; pop {r4,pc} | movs r0,#1; bx lr | ldr r0,[sp]; bx lr
    check "a call through a register that holds a function has that one's arguments" 0
      [[0xB510, 0x4B01, 0x4798, 0xBD10, 0x0041, 0x0800], [0x2001, 0x4770], [0x9800, 0x4770]]
      ["sub_8000040()"] ["sub_8000040(*", "stk_"]
  , -- two bytes of a record of two at r0 * 2 + 0x20000101; then ldrb r1,[r2]; strb r1,[r2,#4];
    -- ldrh r1,[r2]; lsrs r0,r1,#8; adds r0,r0,r3; bx lr with r2 = 0x20000200
    check "an address after some records is none of them" 0
      [[0x4A06, 0x0041, 0x1889, 0x780B, 0x7849, 0x185B, 0x4A04, 0x7811, 0x7111, 0x8811, 0x0A08, 0x18C0, 0x4770, 0xBF00, 0x0101, 0x2000, 0x0200, 0x2000]]
      ["#define rec_20000101 ", "].f1"] ["rec_20000101[0x"]
  , -- b T; B: adds r1,#1; T: cmp r1,r0; blt B; mov r0,r1; bx lr
    -- lsls r0,#25; lsrs r0,#24; bx lr  and  lsls r0,#1; lsrs r0,#16; bx lr
    check "two shifts that lose bits are one and a mask" 0 [[0x0640, 0x0E00, 0x4770]] ["(r0 << 1) & 0xff"] [">>"]
  , check "and where the second is the longer" 0 [[0x0040, 0x0C00, 0x4770]] ["(r0 >> 0xf) & 0xffff"] ["<<"]
  , check "a loop entered at its test is a while" 0 [[0xE000, 0x3101, 0x4281, 0xDBFC, 0x4608, 0x4770]]
      ["while ("] ["goto", "for (;;)"]
  , -- cmp r0,#2; bne E; L: cmp r1,#9; bge X; adds r1,#1; b L; E: adds r1,#5; X: mov r0,r1; bx lr
    check "an arm that ends in a loop keeps its else" 0
      [[0x2802, 0xD103, 0x2909, 0xDA02, 0x3101, 0xE7FB, 0x3105, 0x4608, 0x4770]] ["} else {", "while ("] ["goto"]
  , -- cmp r0,#1; beq A; cmp r0,#2; beq B; b C; A, B, C: three stores and bx lr each
    check "tests before all the bodies need no goto" 0
      [[0x2801, 0xD002, 0x2802, 0xD004, 0xE007, 0x6008, 0x6048, 0x6088, 0x4770, 0x6008, 0x6048, 0x6088, 0x4770, 0x6048, 0x6008, 0x6088, 0x4770]]
      ["if ("] ["goto"]
    -- ldr r1,[r0,#4]; ldrh r2,[r0,#8]; adds r0,r1,r2; bx lr
  , check "accesses through a pointer are a struct's fields" 0 [[0x6841, 0x8902, 0x1888, 0x4770]]
      ["struct s_8000000_r0 { uint8_t pad0[4]; uint32_t f4; uint16_t f8; uint8_t pada[2]; };", "volatile struct s_8000000_r0 *r0)", "r0->f4", "r0->f8"] ["(r0 +"]
    -- (what the pointer 8 before it points at, too: hex of a negative number was an error)
  , testProperty "a struct's name is an identifier, and one offset's" $ \(o, o') ->
      let name k = Ptr.structName (Ptr.Field (Ptr.Field (Ptr.Var 0x8000000 "r0") k) 4)
      in counterexample (name o) (all (`elem` '_' : ['0' .. '9'] ++ ['a' .. 'z']) (name o) && (name o == name o') == (o == o'))
    -- ldrb r1,[r0]; ldrh r2,[r0,#0]; adds r0,r1,r2; bx lr
  , check "an access no field has stays a number's" 0 [[0x7801, 0x8802, 0x1888, 0x4770]] ["volatile uint16_t *r0", "*(volatile uint8_t *)((uint32_t)r0)"] []
    -- push {r4,lr}; mov r4,r0; bl 0x40; ldr r0,[r4,#4]; pop {r4,pc}. There: ldrh r0,[r0,#8]; bx lr
  , testProperty "what a function accesses is a field for its callers too" $ once $
      case decompileNoted isa (image [[0xB510, 0x4604, 0xF000, 0xF81C, 0x6860, 0xBD10], [0x8900, 0x4770]]) noNotes [flash, flash + 0x40] of
        Right [p, q] -> says (prText p) ["uint32_t f4; uint16_t f8;", "->f4"] [] .&&. says (prText q) ["uint32_t f4; uint16_t f8;", "r0->f8"] []
        _ -> property False
    -- the same, r0 a struct channel by the notes
  , testProperty "a pointer's struct from the notes" $ once $
      let notes' t = noNotes { nFuncs = M.singleton flash noFunc { fnTypes = M.singleton "r0" t }
                             , nStructs = M.singleton "channel" (Struct 12 [Field 4 U32 "sum", Field 8 I16 "gain"]) }
          run t = decompileNoted isa (image [[0x6841, 0x8902, 0x1888, 0x4770]]) (notes' t) [flash]
      in isLeft (run "other") .&&. case run "channel" of
        Right [p] -> says (prText p) ["volatile struct channel *r0)", "r0->sum", "(uint16_t)r0->gain", "int16_t gain;"] ["s_8000000"]
        _ -> property False
    -- r3 = first(); r3->..; then r3 = the callee's *second* result, a pointer
  , testProperty "a call's result keeps its register when the variable gets a name of its own" $ once $
      let r3 = r32 "r3"
          at k = MemE (Bin Add (RegE r3) (cnst k)) :: Expr 'W32
          b = Block 0 [ Store (cnst ram :: Expr 'W32) (at 4), Call (cnst 0x40 :: Expr 'W32) std [] [Res r3 r3], Store (cnst ram :: Expr 'W32) (at 8) ] (TTRet [])
      in case fst (splitPointers regs 8 (const True) (\_ _ -> False) (const []) 0 True [b]) of
        [Block _ [_, Call _ _ _ [Res m v], Store _ e] _] -> regName m === "r3" .&&. counterexample (show v) (regName v /= "r3") .&&. property (regName v `isInfixOf` show e)
        _ -> property False
    -- r3 = *ram; *ram = r3[1]; f(); *ram = r3[2]: the call sets r3, so the read after it is no longer the variable's
  , testProperty "a register read after a call that sets it is the callee's" $ once $
      let r3 = r32 "r3"
          at k = MemE (Bin Add (RegE r3) (cnst k)) :: Expr 'W32
          b = Block 0 [ Set r3 (MemE (cnst ram :: Expr 'W32)), Store (cnst ram :: Expr 'W32) (at 4)
                      , Set r3 (MemE (cnst (ram + 4) :: Expr 'W32)), Store (cnst ram :: Expr 'W32) (at 8)
                      , Call (cnst 0x40 :: Expr 'W32) std [] [], Store (cnst ram :: Expr 'W32) (at 12) ] (TTRet [])
      in case fst (splitPointers regs 8 (const True) (\_ _ -> False) (const []) 0 True [b]) of
        [Block _ [_, _, Set v _, Store _ e1, Call {}, Store _ e2] _] ->
          counterexample (show (v, e1, e2)) (regName v /= "r3" .&&. property (regName v `isInfixOf` show e1) .&&. property (not ("r3_" `isInfixOf` show e2)) .&&. property ("r3" `isInfixOf` show e2))
        r -> counterexample (show r) (property False)
    -- the same callee, its result unused: the read still needs the address
  , check "the address of a read kept for its effect is a parameter" 0
      [[0xB510, 0x4604, 0xF000, 0xF81C, 0x6860, 0xBD10], [0x8900, 0x4770]] ["sub_8000040((uint32_t)r0)"] ["sub_8000040()"]
    -- ldr r1,[r0,r1,lsl #2]; ldr r2,[r0]; adds r0,r1,r2; bx lr
  -- f: g(p), *p = g(p + 2); g leaves r2 unset if *p is 0
  , testProperty "what an earlier call left in a register is no argument" $ once $
      case decompileNoted isa (image [ [0xB510, 0x4604, 0xF000, 0xF81C, 0x1CA0, 0xF000, 0xF819, 0x6020, 0xBD10]
                                     , [0x7801, 0xB101, 0x460A, 0x1850, 0x1880, 0x4770] ]) noNotes [flash, flash + 0x40] of
        Right [p, q] -> says (prText p) ["sub_8000040("] ["r1", "r2"] .&&. says (prText q) ["(volatile uint32_t *r0)", "r2 = 0"] ["uint64_t"]
        r -> counterexample (either id (concatMap prText) r) (property False)
  , check "a control register is read and set by CMSIS's functions" 0 [[0xF3EF, 0x8210, 0xF380, 0x8810, 0x4610, 0x4770]]
      ["= __get_PRIMASK();", "__set_PRIMASK(r0);"] ["extern"]
  , check "an indexed pointer is an array" 0 [[0xB289, 0xF850, 0x1021, 0x6802, 0x1888, 0x4770]] ["volatile uint32_t *r0", "r0[", "*r0"] ["uint32_t)r0"]
    -- loop: ldr r3,[r0]; ldrh r2,[r0,#4]; adds r0,#8; subs r1,#1; bne loop
  , check "a pointer's step is its struct's size" 0 [[0x6803, 0x8882, 0x3008, 0x3901, 0xD1FA, 0x1898, 0x4770]]
      ["uint32_t f0; uint16_t f4; uint8_t pad6[2]; };", "r0 = r0 + 1;"] []
    -- push {r4,lr}; mov r4,r0; bl 0x40; ldr r1,[r4,#4]; ldrh r0,[r1,#2]; pop {r4,pc}. There: ldr r1,[r0,#4]; ldrh r0,[r1,#8]; bx lr
  , testProperty "a pointer in a struct has one type in every function" $ once $
      case decompileNoted isa (image [ [0xB510, 0x4604, 0xF000, 0xF81C, 0x6861, 0x8848, 0xBD10], [0x6841, 0x8908, 0x4770] ]) noNotes [flash, flash + 0x40] of
        Right [p, q] -> let s = "{ uint8_t pad0[2]; uint16_t f2; uint8_t pad4[4]; uint16_t f8; };" in says (prText p) [s] [] .&&. says (prText q) [s] []
        _ -> property False
    -- ldr r2,[r1,r0,lsl #2]; movs r1,#8; loop: adds r2,r2,r0; subs r1,#1; bne loop; mov r0,r2; bx lr
  , check "a count in a register that held a pointer is no pointer" 0 [[0xF851, 0x2020, 0x2108, 0x1812, 0x3901, 0xD1FC, 0x4610, 0x4770]]
      ["volatile uint32_t *r1", "r1[(int32_t)r0]", "r1_2 = 8;"] ["*)8"]
    -- bx lr | .word 0x08000081 | movs r0,#1; bx lr: the third only reached through the word
  , testProperty "a function only reached through its address in data is one" $ once $
      let fs = functionsOf (analyse isa (image [[0x4770], [0x0081, 0x0800], [0x2001, 0x4770]]) [])
      in counterexample (show fs) (flash + 0x80 `elem` fs)
    -- cmp r3,#1; bhi 0x14; adr r2,table; ldr.w pc,[r2,r3,lsl #2]; nop; table: .word 0x08000019, 0x0800001d;
    -- 0x14: movs r0,#0; bx lr; 0x18: movs r0,#1; bx lr; 0x1c: movs r0,#2; bx lr
    -- movw r0,#0x41; movt r0,#0x800; bx lr | 0x40: movs r0,#1; bx lr: an address of two instructions
  , testProperty "a function only reached through an address the code builds is one" $ once $
      let fs = functionsOf (analyse isa (image [[0xF240, 0x0041, 0xF6C0, 0x0000, 0x4770], [0x2001, 0x4770]]) [flash])
      in counterexample (show fs) (flash + 0x40 `elem` fs)
    -- b.n 0x40 | 0x40: movs r0,#1; bx lr | .word 0x08000041: one function's end is a jump to the other
  , testProperty "a function in a table of addresses that another jumps to is one" $ once $
      let fs = functionsOf (analyse isa (image [[0xE01E], [0x2001, 0x4770], [0x0041, 0x0800]]) [flash])
      in counterexample (show fs) (flash + 0x40 `elem` fs)
  , testProperty "the cases of a switch through a table of addresses are no functions" $ once $
      let fs = functionsOf (analyse isa (image [[0x2B01, 0xD807, 0xA201, 0xF852, 0xF023, 0xBF00, 0x0019, 0x0800, 0x001D, 0x0800
                                                , 0x2000, 0x4770, 0x2001, 0x4770, 0x2002, 0x4770]]) [flash])
      in counterexample (show fs) (flash `elem` fs && (flash + 0x18) `notElem` fs && (flash + 0x1c) `notElem` fs)
    -- push {r4,lr}; sub sp,#4; cmp r0,#0; itt eq; addeq sp,#4; popeq {r4,pc}; movs r0,#1; add sp,#4; pop {r4,pc}
    -- (one return gives back the frame under an IT: the frame is one on each path)
  , check "a return under an IT that gives back the frame" 0 [[0xB510, 0xB081, 0x2800, 0xBF04, 0xB001, 0xBD10, 0x2001, 0xB001, 0xBD10]]
      ["if (", "return"] ["Assembly", "TODO"]
    -- before the function: a halfword that is an IT, if it were code. There: adds r0,#1; bx lr
  , check "data before a function is no IT of its first instruction" 1 [replicate 31 0x4770 ++ [0xBF08], [0x3001, 0x4770]]
      ["r0 = r0 + 1;"] ["if (", "?"]
    -- push {r4,lr}; bl 0x40; adds r0,r2,r3; pop {r4,pc}. There: mov r2,r0; mov r3,r1; bx lr
  , check "a helper's result in r2 and r3, as its caller reads it" 0 [[0xB510, 0xF000, 0xF81D, 0x18D0, 0xBD10], [0x4602, 0x460B, 0x4770]]
      ["r2 = ret_.r[0]; r3 = ret_.r[1];"] []
    -- the same, but the function uses both itself: mov r2,r0; mov r3,r1; adds r0,r2,r3; bx lr
  , check "registers a function worked with are no result" 0 [[0xB510, 0xF000, 0xF81D, 0x18D0, 0xBD10], [0x4602, 0x460B, 0x18D0, 0x4770]]
      [] ["r2 = ret_", "r3 = ret_"]
    -- umull r0,r1,r0,r1; bx lr
  , check "an integer left in two registers is returned whole" 0 [[0xFBA0, 0x0101, 0x4770]]
      ["uint64_t sub_8000000(uint32_t r0, uint32_t r1)"] ["fw_ret"]
    -- push {r4,lr}; blx r3; adds r0,r0,r1; pop {r4,pc}
  , check "both registers read after a call through a pointer are its result" 0 [[0xB510, 0x4798, 0x1840, 0xBD10]]
      ["(*(uint64_t (*)(uint32_t, uint32_t, uint32_t, uint32_t))r3)(", "ret_ >> 32"] ["fw_ret"]
    -- push {r3,lr}; bl f1; bl f2; pop {r3,pc} | movs r1,#5; movs r0,#32; strb r1,[r0]; bx lr |
    -- push {r3,lr}; movs r0,#2; str r0,[sp]; mov r0,sp; bl f3; pop {r3,pc} | ldr r1,[r0]; str r1,[r0,#4]; bx lr
  , check "a push that makes room is no parameter" 2 roomy ["(void)"] ["r3"]
  , check "nor do those before it make results" 0 roomy ["    sub_8000040();", "sub_8000080();"] ["ret_"]
    -- push {r4,lr}; mov r3,r0; mov r0,r1; mov r1,r2; mov r2,r3; bl f1; pop {r4,pc} | str r0,[r2]; bx lr
  , check "a parameter given to one that is not read" 0 [[0xB510, 0x4603, 0x4608, 0x4611, 0x461A, 0xF000, 0xF819, 0xBD10], [0x6010, 0x4770]]
      ["(r0_2, r2, r3);"] ["r2 = 0"]
    -- ldr r3,[pc,#8]; ldr r0,[r3]; ldr r1,[r3]; subs r0,r1,r0; bx lr; .word 0x20000100
  , check "two reads of one location are two statements" 0 [[0x4B02, 0x6818, 0x6819, 0x1A08, 0x4770, 0x0000, 0x0100, 0x2000]]
      ["r0 = g_20000100;", "g_20000100 - r0"] ["g_20000100 - g_20000100"]
    -- ldr r3,[pc,#12]; ldr r0,[r3]; ldr r1,[r3,#4]; adds r0,r1,r0; str r0,[r3,#8]; bx lr; .word 0x20000100
  , check "reads stay in their order" 0 [[0x4B03, 0x6818, 0x6859, 0x1808, 0x6098, 0x4770, 0xBF00, 0xBF00, 0x0100, 0x2000]]
      ["g_20000100 + g_20000104"] ["g_20000104 + g_20000100"]
    -- push {r3,lr}; ldr r0,[pc,#8]; bl f1; pop {r3,pc}; nop; .word 0x40010800 | str r1,[r0,#12]; bx lr
  , together "a pointer only given devices is a pointer to the chip's struct" [[0xB508, 0x4802, 0xF000, 0xF81C, 0xBD08, 0xBF00, 0x0800, 0x4001], [0x60C1, 0x4770]]
      ["volatile struct GPIO_regs *r0", "r0->ODR = r1;", "sub_8000040(GPIOA"] ["HAVE_"]
    -- the same with 0x20000100 | ldrh r1,[r0]; strh r1,[r0,#2]; bx lr
  , together "what a pointer is given has a name" [[0xB508, 0x4802, 0xF000, 0xF81C, 0xBD08, 0xBF00, 0x0100, 0x2000], [0x8801, 0x8041, 0x4770]]
      ["&g_20000100"] ["0x20000100"]
    -- ldrsh r1,[r0,#2]; asrs r1,r1,#1; ldr r0,[r0,#4]; adds r0,r0,r1; bx lr
  , check "a field read with its sign is signed" 0 [[0xF9B0, 0x1002, 0x1049, 0x6840, 0x1840, 0x4770]] ["int16_t f2;", "uint32_t f4;"] ["(int16_t)"]
  , noted "names, comments and a struct's layout from the notes" (Structs "channel" 2) [("r0", "total")]
      [ "/* adds * / up */\n", "uint32_t sum_up(void)", "uint32_t total, r1;", "int16_t gain; ", "pad6[1]; int8_t hi; "
      , "channels[0].sum", "(uint16_t)channels[0].gain", "channels[1].hi = r1;" ]
      ["g_20000100", "sub_", "r0"] []
  , noted "an array of numbers from the notes" (Array U16 8) []
      ["#define channels ((volatile uint16_t *)0x20000100)", "channels[2]"] ["rec_", "arr_"] []
  , noted "a name already used in the function is refused" (Structs "channel" 2) [("r0", "r1")] ["uint32_t r0, r1;"] [] ["r0"]
  , noted "a type narrower than an access does not narrow the variable" (Scalar I16) []
      ["extern volatile int32_t channels; /* both */"] ["int16_t channels"] []
    -- from a file anybody can edit: a size of 0, a gap's name, an unaligned array
  , testProperty "notes C cannot have are refused, never printed" $ once $ conjoin
      [ counterexample (show (at, t, size, fields)) (isLeft (printed at t size fields))
      | (at, t, size, fields) <-
          [ (ram, Structs "channel" 2, 0, [Field 0 U32 "sum"]), (ram, Structs "channel" 2, 0, [])
          , (ram, Structs "channel" 2, 8, [Field 0 U32 "sum", Field 2 U32 "x"]), (ram, Structs "channel" 2, 8, [Field 0 U32 "a-b"])
          , (ram, Structs "channel" 2, 8, [Field 0 U32 "sum", Field 4 I16 "pad6"]), (ram + 2, Structs "channel" 2, 8, [Field 0 U32 "sum"])
          , (ram, Structs "channel" 0, 8, [Field 0 U32 "sum"]), (ram, Structs "other" 2, 8, [Field 0 U32 "sum"]), (ram + 1, Scalar I16, 8, []) ] ]
    -- the first calls the second; both use the array, the second and third the variable
  , testProperty "modules: what others need is in a header, once" $ once $
      case decompileNoted isa modular (moduleNotes [(0, "pid"), (1, "io/adc")]) (map at3 [0, 1, 2]) of
        Left e -> counterexample e False
        Right ps -> let fs = M.fromList (files isa (moduleNotes [(0, "pid"), (1, "io/adc")]) ps); file n = M.findWithDefault "" n fs in conjoin
          [ M.keys fs === ["0x8000080.c", "image.h", "io/adc.c", "io/adc.h", "pid.c", "pid.h"]
          , says (file "pid.c") ["#include \"image.h\"\n#include \"pid.h\"\n#include \"io/adc.h\"\n", "step("] ["#define", "extern"]
          , says (file "io/adc.c") ["#include \"../image.h\"\n#include \"../io/adc.h\"\n"] ["#define", "extern"]
          , says (file "io/adc.h") ["sample(", "extern volatile uint32_t g_20000200;"] ["step"]
          , says (file "image.h") ["#define samples "] ["sample(", "step(", "g_20000200"]
          , says (file "0x8000080.c") ["#include \"io/adc.h\""] [] ]
  , testProperty "what is called and not printed is declared by its name" $ once $
      case decompileNoted isa modular (moduleNotes []) [at3 0] of
        Left e   -> counterexample e False
        Right ps -> says (M.findWithDefault "" "image.h" (M.fromList (files isa (moduleNotes []) ps))) [" sample("] ["sub_8000040"]
  , testProperty "todo: what is said is off the list, and back when taken away" $ once $
      let names n want only = either (const []) (\ps -> map opName (todo n ps want only)) (decompileNoted isa modular n (map at3 [0, 1, 2]))
          n0 = moduleNotes [(0, "pid"), (1, "io/adc")]
          skipped s = either error id (setSkip True s n0)
      in conjoin
        -- (the variables of a function without a name last, and with a skipped one off the list)
        [ names n0 Name Nothing === ["g_20000200", "sample:r0", "sample:r0_2", "step:r0", "step:r0_2", "sub_8000080", "sub_8000080:r0"]
        , names (skipped "sub_8000080") Name Nothing === ["g_20000200", "sample:r0", "sample:r0_2", "step:r0", "step:r0_2"]
        , names n0 File Nothing === ["samples", "sub_8000080"], names n0 File (Just "pid") === []
        , names (moduleNotes []) File Nothing === ["sample", "step", "sub_8000080"]
        , names (skipped "sub_8000080") Comment Nothing === names n0 Comment Nothing `without` "sub_8000080"
        , names (either error id (setSkip False "sub_8000080" (skipped "sub_8000080"))) Comment Nothing === names n0 Comment Nothing
        -- what is marked as not understood is listed as that, whatever else it has or lacks
        , names n0 Unclear Nothing === [], names (marked n0) Unclear Nothing === ["samples", "step"]
        , names (marked n0) Unclear (Just "pid") === ["step"], names (marked n0) Name Nothing === names n0 Name Nothing
        , foldr (\s n -> n >>= setUnclear False s) (Right (marked n0)) ["step", "samples"] === Right n0 ]
  , testProperty "a global inside another one's struct: its name only where it is declared" $ once $
      -- ldr r3,[pc,#4]; ldrb r0,[r3,#4]; bx lr; nop; .word 0x20000100: half of it
      -- ldr r3,[pc,#4]; strh r0,[r3,#4]; bx lr; nop; .word 0x20000100: the field
      let half = image [[0x4B01, 0x7918, 0x4770, 0xBF00, 0x0100, 0x2000], [0x4B01, 0x8098, 0x4770, 0xBF00, 0x0100, 0x2000]]
          n = notesOf ram (Structs "channel" 1) 8 [Field 0 U32 "sum", Field 4 I16 "gain"]
      in case decompileNoted isa half n { nGlobals = M.insert (ram + 4) noGlobal { gnName = Just "level", gnType = Just (Scalar U16) } (nGlobals n) } (map at3 [0, 1]) of
        Right [a, b] -> says (prText a) ["extern volatile uint16_t level;"] [] .&&. says (prText b) [".gain = "] ["level"]
        _            -> property False
  , testProperty "any struct is refused or printed" $ forAll struct $ \(size, fields) ->
      either (\e -> property (not (null e))) (\ps -> property (sum (map (length . prText) ps) > 0)) (printed ram (Structs "channel" 2) size fields) ]
  where
    without xs x = filter (/= x) xs
    marked n = either error id (setUnclear True "step" n >>= setUnclear True "samples")
    at3 i = flash + 0x40 * i
    -- push {r3,lr}; ldr r3,[pc,#8]; ldrb r0,[r3,r0]; bl 1; pop {r3,pc}; .word 0x20000100
    -- ldr r3,[pc,#8]; ldrb r0,[r3,r0]; ldr r3,[pc,#8]; str r0,[r3]; bx lr; nop; .word 0x20000100, 0x20000200
    -- ldr r3,[pc,#4]; ldr r0,[r3]; bx lr; nop; .word 0x20000200
    modular = image [ [0xB508, 0x4B02, 0x5C18, 0xF000, 0xF81B, 0xBD08, 0x0100, 0x2000]
                    , [0x4B02, 0x5C18, 0x4B02, 0x6018, 0x4770, 0xBF00, 0x0100, 0x2000, 0x0200, 0x2000]
                    , [0x4B01, 0x6818, 0x4770, 0xBF00, 0x0200, 0x2000] ]
    moduleNotes fs = noNotes
      { nFuncs = M.fromList [ (at3 0, noFunc { fnName = Just "step" }), (at3 1, noFunc { fnName = Just "sample" }) ]
      , nGlobals = M.singleton ram noGlobal { gnName = Just "samples", gnType = Just (Array U8 16) }
      , nFiles = M.fromList [ (OfFunc (at3 i), f) | (i, f) <- fs ] }
    regs = maybe (error "no semantics") semRegs (isaSem isa)
    r32 :: String -> Reg 'W32
    r32 = reg
    sp = r32 "sp"
    ram = 0x20000100
    struct = (,) <$> choose (0, 16) <*> resize 4 (listOf (Field <$> choose (0, 16) <*> arbitraryBoundedEnum <*> elements ["a", "b", "c", "d", "e", "f"]))
    printed at t size fields = decompileNoted isa theImage (notesOf at t size fields) [flash]
    theImage = image [[0x4B02, 0x6818, 0x8899, 0x1840, 0x73D9, 0x4770, 0x0100, 0x2000]]
    notesOf at t size fields = noNotes { nGlobals = M.singleton at noGlobal { gnType = Just t }, nStructs = M.singleton "channel" (Struct size fields) }
    -- ldr r3,[pc,#8]; ldr r0,[r3]; ldrh r1,[r3,#4]; adds r0,r0,r1; strb r1,[r3,#15]; bx lr; .word 0x20000100
    noted name ty vars wants unwanted refused = testProperty name $ once $
      case decompileNoted isa theImage (notes ty vars) [flash] of
        Right [p] -> says (prText p) wants unwanted .&&. map refOld (prRefused p) === refused
                     .&&. keptSame isa theImage (notes ty vars) [flash]
        _         -> property False
    notes ty vars = noNotes
      { nFuncs = M.singleton flash (FuncNote (Just "sum_up") (Just "adds */ up") (M.fromList vars) M.empty S.empty)
      , nGlobals = M.singleton ram noGlobal { gnName = Just "channels", gnComment = Just "both", gnType = Just ty }
      , nStructs = M.singleton "channel" (Struct 8 [Field 0 U32 "sum", Field 4 I16 "gain", Field 7 I8 "hi"]) }
    roomy = [ [0xB508, 0xF000, 0xF81D, 0xF000, 0xF83B, 0xBD08], [0x2105, 0x2020, 0x7001, 0x4770]
            , [0xB508, 0x2002, 0x9000, 0x4668, 0xF000, 0xF81A, 0xBD08], [0x6801, 0x6041, 0x4770] ]
    vaStart = [0xB40E, 0xB082, 0xAB02, 0x9301, 0x68D8, 0xB002, 0xB003, 0x4770]
    stackArg = [ [0xB500, 0xB083, 0xF8AD, 0x1000, 0xF000, 0xF81A, 0xB003, 0xBD00]
               , [0xB084, 0x4669, 0x6001, 0xF8BD, 0x0010, 0xB004, 0x4770] ]
    -- the C of function i has every text of the first list, none of the second
    check name i fs wants unwanted = testProperty name $ once $
      case decompileFunc isa (image fs) (flash + 0x40 * i) of
        Left err -> counterexample err (property False)
        Right c  -> says c wants unwanted .&&. keptSame isa (image fs) noNotes [flash + 0x40 * i]
    -- the same, of all the functions printed together, with the option
    -- --no-object-bounds or not, and notes
    strictly name strict ns fs wants unwanted = testProperty name $ once $
      case decompileInStepsB strict AsC isa (image fs) ns [ flash + 0x40 * i | i <- [0 .. fromIntegral (length fs) - 1] ] of
        Left err -> counterexample err (property False)
        Right (_, ps) -> says (concatMap prText ps) wants unwanted
    -- the same, of all the functions printed together
    together name fs wants unwanted = testProperty name $ once $
      case decompileNoted isa (image fs) noNotes [ flash + 0x40 * i | i <- [0 .. fromIntegral (length fs) - 1] ] of
        Left err -> counterexample err (property False)
        Right ps -> says (concatMap prText ps) wants unwanted
                    .&&. keptSame isa (image fs) noNotes [ flash + 0x40 * i | i <- [0 .. fromIntegral (length fs) - 1] ]
    says c wants unwanted = counterexample c $ conjoin $
      [ counterexample ("missing: " ++ w) (w `isInfixOf` c) | w <- wants ] ++
      [ counterexample ("unwanted: " ++ w) (not (w `isInfixOf` c)) | w <- unwanted ]
