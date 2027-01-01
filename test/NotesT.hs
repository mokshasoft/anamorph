-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The notes of a person about an image: renaming in the printed C
-- ("Disasm.Decompile.Rename"), the file ("Disasm.Notes.File") and the
-- changes to it ("Disasm.Notes.Edit").
module NotesT
  ( notesTests
  ) where

import           Data.Either (isLeft)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Disasm.Checksum (Checksum(Checksum))
import           Disasm.Decompile.Covered (Covered(Covered), covered)
import           Disasm.Decompile.Rename
  ( Refused(refOld)
  , Token(Ident, Other)
  , identifiers
  , rename
  , tokens
  )
import           Disasm.Image (Copy(Copy))
import           Disasm.Notes
  ( Field(Field)
  , FuncNote(FuncNote)
  , GlobalNote(GlobalNote, gnName, gnType)
  , Item(OfFunc, OfGlobal, OfStruct)
  , Notes(Notes, nFiles, nGlobals, nStructs)
  , Scalar(U16, U32, U8)
  , Struct(Struct)
  , Type(Array, Pointer, Scalar, Structs)
  , checkNotes
  , checkStruct
  , noGlobal
  , noNotes
  , readModule
  , readType
  , showType
  , validName
  )
import           Disasm.Notes.Edit (Thing(Func, Global, Var), resolve, setName)
import           Disasm.Notes.File
  ( ImageRef(ImageRef)
  , NotesFile(NotesFile)
  , parseNotes
  , renderNotes
  )
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , (.&&.)
  , (===)
  , arbitrary
  , arbitraryBoundedEnum
  , choose
  , conjoin
  , counterexample
  , elements
  , forAll
  , listOf
  , listOf1
  , once
  , oneof
  , property
  , resize
  , testProperty
  )

notesTests :: TestTree
notesTests = testGroup "notes"
  [ testProperty "the tokens are the text" $ forAll cText $ \s ->
      concat [ case t of { Ident i -> i; Other o -> o } | t <- tokens s ] === s
  , testProperty "renaming is undone by renaming back" propUndo
  , testProperty "renaming leaves comments, strings, members and numbers" $ once $
      fst (rename (M.fromList [("x", "y"), ("f", "g"), ("u", "v")]) "x /* x */ = a.x + p->x + \"x\" + 1u + 0xf; // x\nx")
        === "y /* x */ = a.x + p->x + \"x\" + 1u + 0xf; // x\ny"
  , testProperty "a struct's members are its own names, where it declares them too" $ once $
      rename (M.fromList [("a", "n")]) "struct s { uint16_t n; uint16_t p[2]; union { int a; } a; }; a = x.n;"
        === ("struct s { uint16_t n; uint16_t p[2]; union { int a; } a; }; n = x.n;", [])
  , testProperty "two things never get one name" $ once $
      let (t, refused) = rename (M.fromList [("a", "n"), ("b", "n"), ("c", "d")]) "a b c d"
      in (t, map refOld refused) === ("a b c d", ["a", "b", "c"])
  , testProperty "names the decompiler makes, and C's, are not given" $ once $ conjoin
      [ counterexample n (isLeft (validName n)) | n <- ["", "1a", "a-b", "while", "uint8_t", "sub_12", "g_8050", "local_4", "arr_8000_u8", "L_1"] ]
      .&&. conjoin [ counterexample n (validName n === Right ()) | n <- ["gain", "g_count", "sub_total", "r_3"] ]
  , testProperty "the file says what the notes do" $ forAll (resize 8 notesFile) $ \f ->
      counterexample (renderNotes f) (parseNotes (renderNotes f) === Right f)
  , testProperty "what would be lost on writing is an error on reading" $ once $ conjoin
      [ counterexample t (isLeft (parseNotes (image ++ t)))
      | t <- [ "[function.0x10]\nnmae = \"x\"\n", "[function.main]\nname = \"x\"\n", "[funtion.0x10]\nname = \"x\"\n"
             , "[global.0x10]\nname = \"x\"\n[global.0x0010]\nname = \"y\"\n", "[global.0x10]\ntype = \"u17\"\n" ] ]
      .&&. counterexample "the image alone" (parseNotes image === Right (NotesFile (ImageRef "fw.bin" "C28x" 0 [] []) noNotes))
  , testProperty "a struct has a layout C can have" $ once $ conjoin
      [ counterexample (show fs) (isLeft (checkStruct 8 (Struct 8 (map field fs))) === bad)
      | (fs, bad) <- [ ([(4, "u32"), (0, "u16")], False), ([(2, "u32")], True), ([(0, "u32"), (2, "u16")], True)
                     , ([(8, "u8")], True), ([(0, "u8"), (0, "u8")], True) ] ]
      .&&. conjoin [ counterexample n (isLeft (checkStruct 8 (Struct 8 [Field 0 (scalarOf "u8") n])) === bad)
                   | (n, bad) <- [("gain", False), ("pad", False), ("a-b", True), ("while", True), ("pad6", True)] ]
  , testProperty "a module's file stays where the modules are written" $ once $ conjoin
      [ counterexample m (isLeft (readModule m)) | m <- ["", "..", "../x", "a/../../x", "/etc/x", "a//x", "a/", "-o", "a b", "a.h.c", "image.h", "fwdec", "0x10", "a/0x10"] ]
      .&&. conjoin [ counterexample m (readModule m === Right n) | (m, n) <- [("pid", "pid"), ("pid.c", "pid"), ("motor/pid-fast.h", "motor/pid-fast")] ]
  , testProperty "notes are refused whose C would clash" $ once $ conjoin
      [ counterexample (show n) (isLeft (() <$ checkNotes 8 n))
      | n <- [ placed [(0x10, "Pid"), (0x20, "pid")], placed [(0x10, "a/b"), (0x20, "a_b")], placed [(0x10, "../x")]
             , arrayAnd (Array U8 4) "speed", arrayAnd (Structs "s" 1) "speed", arrayAnd (Scalar U8) "speed_arr" ] ]
      .&&. conjoin [ counterexample (show n) (not (isLeft (() <$ checkNotes 8 n)))
                   | n <- [placed [(0x10, "pid"), (0x20, "pid")], arrayAnd (Scalar U8) "speed", arrayAnd (Array U8 4) "other"] ]
  , testProperty "what a type hides: noted globals, and accesses that are no part of it" $ once $ conjoin
      [ counterexample (show (t, seen)) (covered unit 32 (typed t) (S.fromList seen) === want)
      | (unit, t, seen, want) <-
          -- (the noted one is 8 units on)
          [ (8, Array U8 8, [(0x21, 8)], []), (8, Array U8 9, [(0x21, 8), (0x28, 32)], [Covered 0x20 [0x28] []])
          , (8, Array U8 8, [(0x22, 16), (0x28, 32)], [Covered 0x20 [] [(0x22, 16)]])
          , (8, Array U32 2, [(0x24, 32), (0x25, 8)], []), (8, Array U32 2, [(0x26, 32)], [Covered 0x20 [] [(0x26, 32)]])
          , (16, Array U16 8, [(0x21, 16)], []), (16, Array U16 9, [], [Covered 0x20 [0x28] []])
          , (8, Structs "s" 2, [(0x24, 8)], []), (8, Structs "s" 2, [(0x25, 8)], [Covered 0x20 [] [(0x25, 8)]])
          , (8, Structs "s" 3, [], [Covered 0x20 [0x28] []]), (8, Scalar U32, [(0x22, 16)], []), (8, Pointer "s", [], []) ] ]
  , testProperty "types read back" $ forAll type_ $ \t -> readType (showType t) === Right t
  , testProperty "a name is taken once in a scope" propScope ]
  where
    placed fs = noNotes { nFiles = M.fromList [ (OfFunc a, f) | (a, f) <- fs ] }
    typed t = noNotes { nGlobals = M.fromList [(0x20, noGlobal { gnType = Just t }), (0x28, noGlobal { gnName = Just "next" })]
                      , nStructs = M.singleton "s" (Struct 4 [Field 0 U8 "a"]) }
    arrayAnd t f = noNotes { nGlobals = M.singleton 0x20 noGlobal { gnName = Just "speed", gnType = Just t }, nStructs = M.singleton "s" (Struct 4 [Field 0 U8 f]) }
    image = "[image]\nfile = \"fw.bin\"\nisa = \"C28x\"\nbase = 0\n"
    field (o, t) = Field o (scalarOf t) ("f" ++ show o)
    scalarOf t = case readType t of { Right (Scalar s) -> s; _ -> error t }

-- | C-like text: words, comments, member accesses, strings, loose ends.
cText :: Gen String
cText = concat <$> listOf (oneof
  [ elements ["a", "b1", "_c", "sub_10", "g_20"], elements [" ", "\n", "+", "(", ")", ".", "->", "/", "*", "\"", "'", "\\", "0x1f", "12u"]
  , elements ["/* a */", "// b1\n", "\"a\\\"b\"", "x.a", "x->a", "/*", "a. b"] ])

propUndo :: Property
propUndo = forAll cText $ \s ->
  let there = M.fromList [ (i, "new" ++ show n) | (i, n) <- zip (S.toList (identifiers s)) [0 :: Int ..] ]
      (t, refused) = rename there s
      back = M.fromList [ (n, i) | (i, n) <- M.toList there ]
  in conjoin [ refused === []
             , S.size (identifiers t) === S.size (identifiers s)
             , concat [ case x of { Ident i -> M.findWithDefault i i back; Other o -> o } | x <- tokens t ] === s ]

-- | A global's name is in scope in every function, a variable's only in
-- its own.
propScope :: Property
propScope = once $ case start of
  Left e  -> counterexample e False
  Right n -> conjoin
    [ resolve n "run" === Right (Func 0x10), resolve n "count" === Right (Global 0x20), resolve n "run:speed" === Right (Var 0x10 "r0")
    , resolve n "run:r1" === Right (Var 0x10 "r1"), resolve n "g_30" === Right (Global 0x30), property (isLeft (resolve n "no"))
    , taken n (Global 0x30) "run", taken n (Global 0x30) "speed", taken n (Func 0x40) "count", taken n (Var 0x10 "r1") "speed"
    , taken n (Var 0x50 "r1") "count", taken n (Global 0x30) "AL"
    , free n (Var 0x50 "r1") "speed", free n (Global 0x20) "count", free n (Func 0x10) ""
    , (setName regs (Func 0x10) "" n >>= setName regs (Global 0x20) "" >>= setName regs (Var 0x10 "r0") "") === Right noNotes ]
  where
    regs = S.fromList ["AL"]
    start = setName regs (Func 0x10) "run" noNotes >>= setName regs (Global 0x20) "count" >>= setName regs (Var 0x10 "r0") "speed"
    taken n t new = counterexample (show t ++ " " ++ new) (isLeft (setName regs t new n))
    free n t new = counterexample (show t ++ " " ++ new) (not (isLeft (setName regs t new n)))

notesFile :: Gen NotesFile
notesFile = do
  image <- ImageRef <$> text <*> text <*> (fromInteger <$> number) <*> listOf (Copy <$> word <*> word <*> word)
                    <*> listOf (Checksum <$> elements [minBound .. maxBound] <*> word <*> word <*> word)
  structs <- mapOf name struct
  let item = oneof ([OfFunc <$> word, OfGlobal <$> number] ++ [ elements (map OfStruct (M.keys structs)) | not (M.null structs) ])
  NotesFile image <$> (Notes <$> mapOf (fromInteger <$> number) func <*> mapOf number global <*> pure structs
                             <*> mapOf item text <*> (S.fromList <$> listOf item) <*> (S.fromList <$> listOf item))
  where
    func = FuncNote <$> opt text <*> opt text <*> mapOf text text <*> mapOf text name <*> (S.fromList <$> listOf text)
    name = listOf1 (elements "abc_1")
    global = GlobalNote <$> opt text <*> opt text <*> opt type_
    struct = Struct <$> number <*> listOf (Field <$> number <*> scalar <*> text)
    word = fromInteger <$> number
    number = choose (0, 0xFFFFFFFF)
    opt g = oneof [pure Nothing, Just <$> g]
    mapOf k v = M.fromList <$> listOf ((,) <$> k <*> v)
    -- anything a person can type
    text = listOf (oneof [elements "ab_-.\"\\\n\t#[]= ", arbitrary])

type_ :: Gen Type
type_ = oneof [Scalar <$> scalar, Array <$> scalar <*> choose (1, 99), Pointer <$> listOf1 (elements "abc_1"), Structs <$> listOf1 (elements "abc_1") <*> choose (1, 99)]

scalar :: Gen Scalar
scalar = arbitraryBoundedEnum
