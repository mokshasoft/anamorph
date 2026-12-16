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
import           Data.List (isInfixOf)
import qualified Data.Map.Strict as M
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( Image(Image, imgBase, imgRead, imgSize)
  , Isa(isaSem)
  , Semantics(semRegs)
  )
import           Disasm.Decompile (Printed(prRefused, prText), decompileFunc, decompileNoted)
import           Disasm.Decompile.CFG (BlockOf(Block), TTerm(TTIf, TTRet))
import           Disasm.Decompile.Frame (Frame(frBlocks), framePass)
import           Disasm.Decompile.Rename (Refused(refOld))
import           Disasm.IR.Typed
  ( BinOp(Add, Sub)
  , Expr(Bin, MemE, RegE, Rel, ZExt)
  , Reg
  , RelOp(Eq)
  , Stmt(Set, Store)
  , W(W32, W8)
  , cnst
  , reg
  )
import           Disasm.ISA.Thumb2 (isa)
import           Disasm.Notes
  ( Field(Field)
  , FuncNote(FuncNote)
  , GlobalNote(gnComment, gnName, gnType)
  , Notes(Notes, nGlobals, nStructs)
  , Scalar(I16, I8, U32)
  , Struct(Struct)
  , Type(Scalar, Structs)
  , noGlobal
  , noNotes
  )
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
image fs = Image { imgBase = flash, imgSize = 0x200, imgRead = byte }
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
      let fr = framePass regs 8 (const []) 0
                 [ Block 0 [ Set sp (Bin Sub (RegE sp) (cnst 8)), Store (RegE sp) (RegE (r32 "r1"))
                           , Set (r32 "r0") (ZExt (MemE (Bin Add (RegE sp) (cnst 1)) :: Expr 'W8)) ]
                           (TTIf (Rel Eq (MemE (RegE sp) :: Expr 'W8) (cnst 0)) 16 16)
                 , Block 16 [Set sp (Bin Add (RegE sp) (cnst 8))] (TTRet []) ]
      in counterexample (show (frBlocks fr)) (not ("sp0" `isInfixOf` show (frBlocks fr)))
  , -- push {r7}; sub sp,#12; add r7,sp,#0; str r0,[r7,#4]; ldr r3,[r7,#4];
    -- mov r0,r3; adds r7,#12; mov sp,r7; ldr r7,[sp],#4; bx lr
    check "a frame pointer changed in the epilogue keeps no frame in memory" 0
      [[0xB480, 0xB083, 0xAF00, 0x6078, 0x687B, 0x4618, 0x370C, 0x46BD, 0xF85D, 0x7B04, 0x4770]]
      ["return r0"] ["frame["]
  , -- sub sp,#16; mov r1,sp; str r1,[r0]; ldrh.w r0,[sp,#16]; add sp,#16; bx lr
    check "a frame in memory starts with the stack argument in it" 1 stackArg
      ["uint16_t stk_0)", "(sp0 + 0x0) = stk_0;"] []
  , -- push {lr}; sub sp,#12; strh.w r1,[sp]; bl (the function above); add sp,#12; pop {pc}
    check "a parameter only passed on, on the stack" 0 stackArg
      ["(uint32_t r0, uint32_t r1)", "(r0, r1 & 0xffff)"] ["r1 = 0"]
  , -- push {lr}; sub sp,#12; ldr r2,[sp,#16]; str r2,[sp]; bl (ldr r0,[sp]; bx lr); add sp,#12; pop {pc}
    check "a stack argument passed on as a stack argument" 0
      [[0xB500, 0xB083, 0x9A04, 0x9200, 0xF000, 0xF81A, 0xB003, 0xBD00], [0x9800, 0x4770]]
      ["(uint32_t stk_0)", "sub_8000040(stk_0)"] []
  , -- ldr r0,[pc,#0]; bx lr; .word 0x20000100
    check "a variable only its address is taken of" 0 [[0x4800, 0x4770, 0x0100, 0x2000]]
      ["extern uint8_t g_20000100;", "(uint32_t)&g_20000100"] []
  , -- push {r4,lr}; lsrs r0,r1; blx r3; pop {r4,pc}
    check "a call through a pointer keeps the code bit" 0 [[0xB510, 0x40C8, 0x4798, 0xBD10]]
      ["(*(uint32_t (*)())r3)("] ["0xfffffffe"]
  , -- push {r4,r5,r6,lr}; lsr.w r1,r5,r4; blx r3; pop {r4,r5,r6,pc}
    check "an argument of a call through a pointer has its register's width" 0
      [[0xB570, 0xFA25, 0xF104, 0x4798, 0xBD70]]
      ["(uint32_t)shr64("] []
  , -- b T; B: adds r1,#1; T: cmp r1,r0; blt B; mov r0,r1; bx lr
    check "a loop entered at its test is a while" 0 [[0xE000, 0x3101, 0x4281, 0xDBFC, 0x4608, 0x4770]]
      ["while ("] ["goto", "for (;;)"]
  , -- cmp r0,#2; bne E; L: cmp r1,#9; bge X; adds r1,#1; b L; E: adds r1,#5; X: mov r0,r1; bx lr
    check "an arm that ends in a loop keeps its else" 0
      [[0x2802, 0xD103, 0x2909, 0xDA02, 0x3101, 0xE7FB, 0x3105, 0x4608, 0x4770]] ["} else {", "while ("] ["goto"]
  , -- cmp r0,#1; beq A; cmp r0,#2; beq B; b C; A, B, C: three stores and bx lr each
    check "tests before all the bodies need no goto" 0
      [[0x2801, 0xD002, 0x2802, 0xD004, 0xE007, 0x6008, 0x6048, 0x6088, 0x4770, 0x6008, 0x6048, 0x6088, 0x4770, 0x6048, 0x6008, 0x6088, 0x4770]]
      ["if ("] ["goto"]
  , noted "names, comments and a struct's layout from the notes" (Structs "channel" 2) [("r0", "total")]
      [ "/* adds * / up */\n", "uint32_t sum_up(void)", "uint32_t total, r1;", "int16_t gain; ", "pad6[1]; int8_t hi; "
      , "channels[0].sum", "(uint16_t)channels[0].gain", "channels[1].hi = r1;" ]
      ["g_20000100", "sub_", "r0"] []
  , noted "a name already used in the function is refused" (Structs "channel" 2) [("r0", "r1")] ["uint32_t r0, r1;"] [] ["r0"]
  , noted "a type narrower than an access does not narrow the variable" (Scalar I16) []
      ["extern int32_t channels; /* both */"] ["int16_t channels"] []
    -- from a file anybody can edit: a size of 0, a gap's name, an unaligned array
  , testProperty "notes C cannot have are refused, never printed" $ once $ conjoin
      [ counterexample (show (at, t, size, fields)) (isLeft (printed at t size fields))
      | (at, t, size, fields) <-
          [ (ram, Structs "channel" 2, 0, [Field 0 U32 "sum"]), (ram, Structs "channel" 2, 0, [])
          , (ram, Structs "channel" 2, 8, [Field 0 U32 "sum", Field 2 U32 "x"]), (ram, Structs "channel" 2, 8, [Field 0 U32 "a-b"])
          , (ram, Structs "channel" 2, 8, [Field 0 U32 "sum", Field 4 I16 "pad6"]), (ram + 2, Structs "channel" 2, 8, [Field 0 U32 "sum"])
          , (ram, Structs "channel" 0, 8, [Field 0 U32 "sum"]), (ram, Structs "other" 2, 8, [Field 0 U32 "sum"]), (ram + 1, Scalar I16, 8, []) ] ]
  , testProperty "any struct is refused or printed" $ forAll struct $ \(size, fields) ->
      either (\e -> property (not (null e))) (\ps -> property (sum (map (length . prText) ps) > 0)) (printed ram (Structs "channel" 2) size fields) ]
  where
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
        _         -> property False
    notes ty vars = Notes
      (M.singleton flash (FuncNote (Just "sum_up") (Just "adds */ up") (M.fromList vars)))
      (M.singleton ram noGlobal { gnName = Just "channels", gnComment = Just "both", gnType = Just ty })
      (M.singleton "channel" (Struct 8 [Field 0 U32 "sum", Field 4 I16 "gain", Field 7 I8 "hi"]))
    stackArg = [ [0xB500, 0xB083, 0xF8AD, 0x1000, 0xF000, 0xF81A, 0xB003, 0xBD00]
               , [0xB084, 0x4669, 0x6001, 0xF8BD, 0x0010, 0xB004, 0x4770] ]
    -- the C of function i has every text of the first list, none of the second
    check name i fs wants unwanted = testProperty name $ once $
      case decompileFunc isa (image fs) (flash + 0x40 * i) of
        Left err -> counterexample err (property False)
        Right c  -> says c wants unwanted
    says c wants unwanted = counterexample c $ conjoin $
      [ counterexample ("missing: " ++ w) (w `isInfixOf` c) | w <- wants ] ++
      [ counterexample ("unwanted: " ++ w) (not (w `isInfixOf` c)) | w <- unwanted ]
