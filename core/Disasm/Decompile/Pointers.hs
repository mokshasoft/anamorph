-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What pointers point at.
--
-- Each function says what it sees ('Facts'): this variable is accessed at
-- offset 4 with 16 bits; this one is handed to that function as its XAR4.
-- The facts of all the functions printed together are put into classes of
-- pointers that are the same ('solve'), and the accesses of a class are the
-- fields of one struct.
--
-- A type changes how an access is written, never which access it is: a
-- field is printed only where the layout C gives the struct has it at that
-- offset and width. What does not fit stays an access through a number.
module Disasm.Decompile.Pointers
  ( Kind(..)
  , scalarKind
  , Place(..)
  , Facts(..)
  , Layout(..)
  , Solved
  , solve
  , fromNotes
  , structName
  ) where

import           Data.List (sortOn)
import qualified Data.List as List
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.IR (Device(dvFields, dvSize, dvStruct), unitsIn)
import           Disasm.Notes
  ( Field(fdName, fdOffset, fdType)
  , Scalar
  , Struct(stFields, stSize)
  , scalarBits
  , scalarSigned
  )
import           Numeric (showHex)

-- | How a variable or a field is declared.
data Kind = Unsigned | Signed | Floating
  deriving (Eq, Ord, Show)

scalarKind :: Scalar -> Kind
scalarKind s = if scalarSigned s then Signed else Unsigned

-- | Something that holds a pointer. (The order decides which one names the
-- struct: a global before a variable.)
data Place
  = Global !Integer             -- ^ a variable at a fixed address
  | Var !Word64 !String         -- ^ a function's parameter or variable
  | Result !Word64              -- ^ what a function returns
  | Field !Place !Integer       -- ^ the field at an offset of what that points at
  deriving (Eq, Ord, Show)

data Facts = Facts
  { fAccess :: !(M.Map Place (S.Set (Integer, Int)))  -- ^ offset (address units), bits
  , fFloats :: !(M.Map Place (M.Map (Integer, Int) Int))  -- ^ of these accesses: votes for a float
  , fSigns  :: !(M.Map Place (M.Map (Integer, Int) Int))  -- ^ and for being signed
  , fSame   :: !(S.Set (Place, Place))
  , fMoves  :: !(M.Map Place (S.Set (Maybe Integer)))
    -- ^ the steps it walks by, or Nothing: it is indexed
  , fConsts :: !(M.Map Place (S.Set Integer))  -- ^ addresses it is given
  , fTyped  :: !(S.Set Place)   -- ^ the variables and parameters that can be declared as pointers
  } deriving (Eq, Show)

instance Semigroup Facts where
  Facts a f s b m k x <> Facts c g t d n l y = Facts (M.unionWith S.union a c) (votes f g) (votes s t) (S.union b d) (M.unionWith S.union m n) (M.unionWith S.union k l) (S.union x y)
    where votes = M.unionWith (M.unionWith (+))

instance Monoid Facts where
  mempty = Facts M.empty M.empty M.empty S.empty M.empty M.empty S.empty

-- | The struct a class of pointers points at.
data Layout = Layout
  { loName   :: !String
  , loSize   :: !Integer              -- ^ in address units
  , loFields :: !(M.Map Integer (Int, String, Kind))  -- ^ offset: bits, name, kind
  , loOnly   :: !(Maybe (Int, Kind))  -- ^ the width and kind, if it points at values and not a struct
  , loStep   :: !Bool                 -- ^ is the size known (it walks by it)?
  , loChip   :: !Bool                 -- ^ declared with the chip's devices
  } deriving (Eq, Show)

type Solved = M.Map Place Layout

-- | The layout of every variable and parameter that points at one.
solve :: Int -> (Integer -> Maybe Device) -> M.Map Place Layout -> Facts -> Solved
solve unitBits device noted (Facts acc floating signed same moves consts typed) = M.fromList
  [ (p, M.findWithDefault l p noted)
  | ps <- classes
  , let said = M.elems (M.restrictKeys noted ps)
  , l : _ <- [said ++ devices ps ++ maybe [] pure (layout (S.findMin ps) (votesOf floating ps) (votesOf signed ps) (of_ acc ps) (S.toList (of_ moves ps)))]
  , p <- S.toList ps, p `S.member` typed ]
  where
    -- pointers that are only ever given devices of one kind
    devices ps = case mapM device (S.toList (of_ consts ps)) of
      Just ds@(d : _) | all ((== dvStruct d) . dvStruct) ds ->
        [Layout (dvStruct d) (dvSize d) (M.fromList [ (o, (n, f, Unsigned)) | (o, n, f) <- dvFields d ]) Nothing False True]
      _ -> []
    votesOf votes ps = M.unionsWith (+) [ M.findWithDefault M.empty p votes | p <- S.toList ps ]
    of_ :: Ord a => M.Map Place (S.Set a) -> S.Set Place -> S.Set a
    of_ m ps = S.unions [ M.findWithDefault S.empty p m | p <- S.toList ps ]
    classes = M.elems (byClass parents)
    byClass m = M.fromListWith S.union [ (find m p, S.singleton p) | p <- S.toList places ]
    places = S.unions [M.keysSet acc, typed, M.keysSet noted, S.fromList (concat [ [a, b] | (a, b) <- S.toList same ])]
    parents = fields (List.foldl' join M.empty (S.toList same))
    -- pointers that are the same have the same fields
    fields m | M.null new = m
             | otherwise  = fields (List.foldl' join m (concat [ [ (a, b) | b <- bs ] | a : bs <- M.elems new ]))
      where new = M.filter (\ps -> length (S.toList (S.fromList (map (find m) ps))) > 1)
                    (M.fromListWith (++) [ ((find m p, o), [f]) | f@(Field p o) <- S.toList places ])
    find m p = maybe p (find m) (M.lookup p m)
    join m (a, b) | ra == rb = m
                  | otherwise = M.insert (max ra rb) (min ra rb) m
      where { ra = find m a; rb = find m b }
    layout p floats signs as steps
      | M.null fields = Nothing
      | otherwise = Just (Layout (structName p) size (M.mapWithKey (\o n -> (n, 'f' : showHex o "", kindOf (M.findWithDefault 0 (o, n) floats) (M.findWithDefault 0 (o, n) signs))) fields) only (walked == Just size) False)
      where
        fields = fit unitBits (S.toList as)
        kindOf f s | f > 0 = Floating
                   | s > 0 = Signed
                   | otherwise = Unsigned
        values n = Just (n, kindOf (sum (M.elems floats)) (sum (M.elems signs)))
        -- one value, or an array of them: all of one width, and it is
        -- indexed or walks by less than the fields take
        only = case S.toList (S.map snd as) of
          _ | [(0, n)] <- M.toList fields, null steps -> values n
          [n] | [(0, _)] <- S.toList as, n >= unitBits -> values n
              | n >= unitBits, not (null steps), and [ k `mod` units n == 0 | k <- map fst (S.toList as) ++ [ s | Just s <- steps ] ]
              , maybe True (< end) walked -> values n
          _ -> Nothing
        walked = case S.toList (S.fromList [ abs s | Just s <- steps ]) of { [s] | Nothing `notElem` steps -> Just s; _ -> Nothing }
        align = maximum (1 : map units (M.elems fields))
        end = maximum [ o + units n | (o, n) <- M.toList fields ]
        size = case walked of
          Just s | s >= end, s `mod` align == 0 -> s
          _ -> (end + align - 1) `div` align * align
    units = unitsIn unitBits

-- | The fields a C struct can have of these accesses: aligned, none over
-- another (the wider one stays).
fit :: Int -> [(Integer, Int)] -> M.Map Integer Int
fit unitBits as = List.foldl' add M.empty (sortOn (\(o, n) -> (negate n, o)) as)
  where
    units = unitsIn unitBits
    add m (o, n)
      | o < 0 || n < unitBits || o `mod` units n /= 0 = m
      | or [ o < o' + units n' && o' < o + units n | (o', n') <- M.toList m ] = m
      | otherwise = M.insert o n m

structName :: Place -> String
structName p = "s_" ++ case p of
  Global a -> showHex a ""
  Var f v  -> showHex f ("_" ++ v)
  Result f -> showHex f "_ret"
  -- (before what the pointer points at, too)
  Field q o -> drop 2 (structName q) ++ (if o < 0 then "_m" else "_f") ++ showHex (abs o) ""

-- | What a person says a pointer points at.
fromNotes :: String -> Struct -> Layout
fromNotes n s = Layout n (stSize s)
  (M.fromList [ (fdOffset f, (scalarBits (fdType f), fdName f, scalarKind (fdType f))) | f <- stFields s ]) Nothing True False
