-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What a person knows about an image: names, comments, types, struct
-- layouts. It is kept apart from the decompiler's output, in terms that a
-- better decompiler does not change: a function is its entry address, a
-- global its address, a variable of a function its register or stack slot.
module Disasm.Notes
  ( Notes(..)
  , FuncNote(..)
  , GlobalNote(..)
  , Struct(..)
  , Field(..)
  , Type(..)
  , Scalar(..)
  , noNotes
  , noFunc
  , noGlobal
  , scalarBits
  , scalarSigned
  , showType
  , readType
  , readScalar
  , showScalar
  , checkStruct
  , checkType
  , Valid
  , validNotes
  , checkNotes
  , validName
  , Item(..)
  , readModule
  , guardOf
  , isStart
  , isPart
  ) where

import           Control.Monad (unless)
import           Data.Char (isAlphaNum, isAsciiLower, isAsciiUpper, isDigit, isSpace, toUpper)
import           Data.List (isPrefixOf, isSuffixOf, sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.IR (unitsIn)
import           Numeric (showHex)

data Notes = Notes
  { nFuncs   :: !(M.Map Word64 FuncNote)
  , nGlobals :: !(M.Map Integer GlobalNote)
  , nStructs :: !(M.Map String Struct)
  , nFiles   :: !(M.Map Item FilePath)
    -- ^ the module each belongs to, as a file name without its ending:
    --   functions go to its @.c@, the rest to its @.h@ ('readModule')
  , nSkips   :: !(S.Set Item)
    -- ^ what is to stay as the decompiler has it: not asked for again
  , nUnclear :: !(S.Set Item)
    -- ^ what somebody looked at and did not understand: to come back to
  } deriving (Eq, Show)

-- | What can belong to a module.
data Item = OfFunc !Word64 | OfGlobal !Integer | OfStruct !String
  deriving (Eq, Ord, Show)

data FuncNote = FuncNote
  { fnName    :: !(Maybe String)
  , fnComment :: !(Maybe String)
  , fnVars    :: !(M.Map String String)
    -- ^ names of its parameters and locals, by what holds them: a register
    --   (@XAR4@) or a stack slot (@local_8@, @stk_0@)
  , fnTypes   :: !(M.Map String String)
    -- ^ the structs its pointers point at, by the same
  , fnSkips   :: !(S.Set String)
    -- ^ variables that are to keep the decompiler's names, by the same
  } deriving (Eq, Show)

data GlobalNote = GlobalNote
  { gnName    :: !(Maybe String)
  , gnComment :: !(Maybe String)
  , gnType    :: !(Maybe Type)
  } deriving (Eq, Show)

-- | A layout: the size, and the fields by offset, in address units.
data Struct = Struct { stSize :: !Integer, stFields :: ![Field] }
  deriving (Eq, Show)

data Field = Field { fdOffset :: !Integer, fdType :: !Scalar, fdName :: !String }
  deriving (Eq, Show)

data Scalar = U8 | U16 | U32 | I8 | I16 | I32
  deriving (Eq, Show, Enum, Bounded)

data Type
  = Scalar !Scalar
  | Array !Scalar !Integer        -- ^ of that many
  | Structs !String !Integer      -- ^ an array of that many structs
  | Pointer !String               -- ^ to a struct
  deriving (Eq, Show)

noNotes :: Notes
noNotes = Notes M.empty M.empty M.empty M.empty S.empty S.empty

noFunc :: FuncNote
noFunc = FuncNote Nothing Nothing M.empty M.empty S.empty

noGlobal :: GlobalNote
noGlobal = GlobalNote Nothing Nothing Nothing

scalarBits :: Scalar -> Int
scalarBits s = case s of { U8 -> 8; U16 -> 16; U32 -> 32; I8 -> 8; I16 -> 16; I32 -> 32 }

scalarSigned :: Scalar -> Bool
scalarSigned s = s `elem` [I8, I16, I32]

showScalar :: Scalar -> String
showScalar s = case s of { U8 -> "u8"; U16 -> "u16"; U32 -> "u32"; I8 -> "i8"; I16 -> "i16"; I32 -> "i32" }

readScalar :: String -> Either String Scalar
readScalar t = case [ s | s <- [minBound .. maxBound], t `elem` [showScalar s, cName s] ] of
  (s : _) -> Right s
  []      -> Left ("not a type: " ++ t ++ " (u8, u16, u32, i8, i16 or i32)")
  where cName s = (if s `elem` [U8, U16, U32] then "uint" else "int") ++ show (scalarBits s) ++ "_t"

-- | As the file has it: @u16@, @u8[256]@, @struct channel@, @struct channel[8]@,
-- @struct channel *@.
showType :: Type -> String
showType t = case t of
  Scalar s    -> showScalar s
  Array s k   -> showScalar s ++ "[" ++ show k ++ "]"
  Structs n 1 -> "struct " ++ n
  Structs n k -> "struct " ++ n ++ "[" ++ show k ++ "]"
  Pointer n   -> "struct " ++ n ++ " *"

readType :: String -> Either String Type
readType s = case words s of
  ("struct" : rest) -> case break (`elem` "[*") (filter (not . isSpace) (concat rest)) of
    (n@(_ : _), "") -> Right (Structs n 1)
    (n@(_ : _), "*") -> Right (Pointer n)
    (n@(_ : _), r) | Just k <- count r -> Right (Structs n k)
    _ -> Left ("not a struct type: " ++ s)
  ws@(_ : _) -> case break (== '[') (concat ws) of
    (w, "") | [_] <- ws -> Scalar <$> readScalar w
    (w, r) | Just k <- count r -> (`Array` k) <$> readScalar w
    _ -> Left ("not a type: " ++ s)
  [] -> Left "not a type: nothing"
  where
    count r = case r of
      '[' : r' | (ds@(_ : _), "]") <- span isDigit r', read ds > (0 :: Integer) -> Just (read ds)
      _ -> Nothing

-- | A layout C can have: each field inside the struct, aligned to its
-- size, apart from the others, and the struct's size a multiple of the
-- largest; and each field's name one it can be declared with. The fields
-- come back sorted.
checkStruct :: Int -> Struct -> Either String Struct
checkStruct unitBits (Struct size fs0)
  | size <= 0 = Left "the size must be positive"
  | otherwise = go 0 fs >> Right (Struct size fs)
  where
    fs = sortOn fdOffset fs0
    units = unitsIn unitBits . scalarBits . fdType
    go _ [] = Right ()
    go at (f : more)
      | Left why <- validName (fdName f) = bad f ("has a bad name: " ++ why)
      | padding (fdName f) = bad f "has a name the decompiler gives to gaps"
      | scalarBits (fdType f) < unitBits = bad f "is smaller than an address unit"
      | fdOffset f < at = bad f "overlaps the field before it"
      | fdOffset f `mod` units f /= 0 = bad f "is not aligned to its size"
      | fdOffset f + units f > size = bad f "does not fit in the struct"
      | size `mod` units f /= 0 = bad f "needs a struct size that is a multiple of its own"
      | fdName f `elem` map fdName more = bad f "has another field's name"
      | otherwise = go (fdOffset f + units f) more
    bad f why = Left ("field " ++ fdName f ++ " " ++ why)
    padding n = "pad" `isPrefixOf` n && let r = drop 3 n in not (null r) && all (`elem` "0123456789abcdef") r

-- | A type the global at that address can have: an address unit or more,
-- aligned (also for the fields of a struct), and a struct there is.
checkType :: Int -> M.Map String Struct -> Integer -> Type -> Either String ()
checkType unitBits structs a t = case t of
  Scalar s
    | scalarBits s < unitBits -> Left "smaller than an address unit of this machine"
    | otherwise -> aligned [s]
  Array s count
    | count < 1 -> Left "an array needs an element"
    | otherwise -> checkType unitBits structs a (Scalar s)
  Pointer n -> layout n >> aligned [U32]
  Structs n count -> layout n >>= \s -> case () of
    _ | count < 1 -> Left "an array needs an element"
      | otherwise -> aligned (map fdType (stFields s))
  where layout n = structNamed structs n
        aligned ss = unless (all (\s -> a `mod` unitsIn unitBits (scalarBits s) == 0) ss) $
                       Left "the address is not aligned for that type"

-- | The layout a type in the notes is about.
structNamed :: M.Map String Struct -> String -> Either String Struct
structNamed structs n = maybe (Left ("no struct " ++ n ++ " yet: anamorph struct " ++ n ++ " SIZE OFFSET:TYPE:NAME ...")) Right (M.lookup n structs)

-- | Notes whose layouts and types C can have, on one machine. Only
-- 'checkNotes' makes them, and the printer takes no others: notes come
-- from a file people edit and merge, not only from the commands, and an
-- overlapping field or a size of 0 must not get as far as the C.
newtype Valid = Valid Notes

validNotes :: Valid -> Notes
validNotes (Valid n) = n

-- | For address units of so many bits.
checkNotes :: Int -> Notes -> Either String Valid
checkNotes unitBits notes = do
  structs <- M.traverseWithKey (\n s -> about ("struct " ++ n) (validName n >> checkStruct unitBits s)) (nStructs notes)
  _ <- M.traverseWithKey (\a g -> about ("the global at 0x" ++ showHex a "") (mapM_ (checkType unitBits structs a) (gnType g))) (nGlobals notes)
  _ <- M.traverseWithKey (\a f -> about ("the function at 0x" ++ showHex a "") (mapM_ (structNamed structs) (fnTypes f))) (nFuncs notes)
  _ <- M.traverseWithKey (\i f -> about (itemText i) (readModule f >>= \m -> unless (m == f) (Left ("not a module's name: " ++ f)))) (nFiles notes)
  mapM_ (\i -> case i of { OfStruct n -> about (itemText i) (structNamed structs n); _ -> Right (Struct 1 []) }) (M.keys (nFiles notes) ++ S.toList (nSkips notes) ++ S.toList (nUnclear notes))
  modulesApart (M.elems (nFiles notes))
  macrosApart notes
  pure (Valid notes { nStructs = structs })
  where about what = either (\e -> Left (what ++ ": " ++ e)) Right

itemText :: Item -> String
itemText i = case i of
  OfFunc a   -> "the function at 0x" ++ showHex a ""
  OfGlobal a -> "the global at 0x" ++ showHex a ""
  OfStruct n -> "struct " ++ n

-- | A module's name from a file's, with or without @.c@ or @.h@. It may have
-- folders, but stays below where the modules are written, whoever wrote the
-- notes; and it is none of the files that are there anyway.
readModule :: FilePath -> Either String FilePath
readModule f
  | null m || not (all part parts) = Left ("not a module's name: " ++ f ++ " (letters, digits, _ and -, folders with /)")
  | m `elem` ["image", "fwdec"] || "0x" `isPrefixOf` last parts = Left ("a file with the name " ++ m ++ " is written anyway")
  | otherwise = Right m
  where
    m = if any (`isSuffixOf` f) [".c", ".h"] then take (length f - 2) f else f
    parts = pieces m
    part p = not (null p) && take 1 p /= "-" && all (\c -> isPart c || c == '-') p
    pieces s = case break (== '/') s of { (a, _ : r) -> a : pieces r; (a, []) -> [a] }

-- | Two modules are two files on any file system, with two include guards.
modulesApart :: [FilePath] -> Either String ()
modulesApart fs = case [ (a, b) | (a, bs) <- M.elems alike, b <- S.toList bs, a /= b ] of
  (a, b) : _ -> Left ("the modules " ++ a ++ " and " ++ b ++ " differ too little")
  []         -> Right ()
  where alike = M.fromListWith (\(a, x) (_, y) -> (a, S.union x y)) [ (guardOf f, (f, S.singleton f)) | f <- fs ]

-- | A header's include guard.
guardOf :: FilePath -> String
guardOf f = map (\c -> if isPart c then toUpper c else '_') f ++ "_H"

-- | An array at a fixed address is a macro in the C, and a macro knows no
-- scope: no field can have its name.
macrosApart :: Notes -> Either String ()
macrosApart notes = case [ (f, n) | (n, s) <- M.toList (nStructs notes), f <- map fdName (stFields s), f `S.member` macros ] of
  (f, n) : _ -> Left ("the field " ++ f ++ " of struct " ++ n ++ " has the name of an array")
  []         -> Right ()
  where
    macros = S.fromList [ m | g <- M.elems (nGlobals notes), Just n <- [gnName g], m <- [ n | isArray (gnType g) ] ++ [n ++ "_arr", n ++ "_rec"] ]
    isArray t = case t of { Just (Array _ _) -> True; Just (Structs _ _) -> True; _ -> False }

isStart, isPart :: Char -> Bool
isStart c = isAsciiLower c || isAsciiUpper c || c == '_'
isPart c = isStart c || isDigit c

-- | A name a person may give: a C identifier that is no keyword, no type
-- or helper the printed C uses, and not of the form the printer itself
-- makes (a variable called @g_1234@ would be taken for another one).
validName :: String -> Either String ()
validName n
  | null n || not (isStart (head' n)) || not (all isPart n) = Left "not a C identifier"
  | n `S.member` reserved = Left "a C keyword, or a name the printed C uses"
  | any generated prefixes = Left "a name of the form the decompiler makes"
  | otherwise = Right ()
  where
    head' = foldr const ' '
    prefixes = ["sub_", "g_", "c_", "rom_", "arr_", "rec_", "local_", "stk_", "L_", "cc_", "s_", "HAVE_"]
    generated p = p `isPrefixOf` n && let r = drop (length p) n in not (null r) && all hex (takeWhile (/= '_') r)
    hex c = isAlphaNum c && (isDigit c || c `elem` "abcdef")

reserved :: S.Set String
reserved = S.fromList $ words
  "auto break case char const continue default do double else enum extern float for goto if inline int long \
  \register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while \
  \_Bool _Static_assert asm bool true false NULL main \
  \int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t uintptr_t intptr_t size_t \
  \fw_ret ret_ frame sp0 shl64 shr64 sar64 sext_if"
