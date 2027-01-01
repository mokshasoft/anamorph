-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Putting another function in the place of one of an image's: how much
-- room there is, and whether C can take its place at all.
module Disasm.Decompile.Place
  ( room
  , Fit(..)
  , replaceable
  , declaredAs
  , defined
  ) where

import           Data.Char (isAlphaNum, isSpace)
import           Data.List (intercalate, isPrefixOf, isSuffixOf, tails)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( Assembler(asPassed)
  , Image
  , Instruction(insnAddr, insnUnits)
  , Isa(isaAsm)
  , Passed(Passed)
  , Semantics(semRegs)
  )
import           Disasm.Decompile.Assembly
  ( Joined(Both, Kept)
  , byLinkCalls
  , conventional
  , instructionsOf
  , joined
  )
import           Disasm.Decompile.Print (ctype)
import           Disasm.Decompile.Program
  ( Program(pFuncs, pKept)
  , Sig(sigHandler, sigStack)
  , callersOf
  , sigOf
  )
import           Disasm.IR (RegModel(rmAddrBits, rmFloatReg, rmPointerArgs, rmRegs, rmStackDown))
import qualified Disasm.IR.Typed as T
import           Numeric (readHex, showHex)

-- | How many units from the entry on are only this function's: its
-- instructions, one after the other, up to the first gap or the first that
-- another function shares. (A gap may be its constants. It may also be a
-- function that nobody found.)
room :: Isa -> Semantics -> Program -> Image -> Word64 -> Word64
room isa sem prog img entry = fromIntegral (length (takeWhile (\a -> a `S.member` own && a `S.notMember` others) [entry ..]))
  where
    units f = S.fromList [ a | i <- fst (instructionsOf isa sem (pFuncs prog) img f), a <- take (max 1 (insnUnits i)) [insnAddr i ..] ]
    own = units entry
    others = S.unions [ units f | f <- S.toList (pFuncs prog), f /= entry ]

-- | What a compiled function needs beside it, to be called as another is.
data Fit = Fit
  { ftLinks :: [(Word64, Int)] -- ^ what it calls by the link register, with the
                               --   units of arguments on the stack ('byLinkCalls')
  , ftKeeps :: [String]        -- ^ the registers C says a call may change that its
                               --   callers know it leaves alone
  } deriving (Eq, Show)

-- | Why a compiled function could not be called as this one is, if so: the
-- arguments are in registers of their own, or the callers know more about it
-- than the calling convention says. Given which parameters of a function are
-- declared pointers, and what the function's calls through pointers pass, and
-- how wide it is. If it can: what it needs beside it.
replaceable :: Isa -> Semantics -> Program -> (Word64 -> String -> Bool) -> [[(String, Int)]] -> Image -> Word64 -> Either String Fit
replaceable isa sem prog isPointer via img entry = case (isaAsm isa, sigOf prog entry) of
  (Nothing, _) -> Left "not for this CPU"
  (_, Nothing) -> Left "no such function"
  -- (nothing calls a handler, but it calls as others do)
  (Just a, Just s) | sigHandler s -> case maybe id (:) (throughPointers a) (meets a entry) of
    []     -> Right (Fit (M.toList links) [])
    w : _  -> Left ("it is called, or calls, in a way C has no words for: " ++ w)
  -- (what it is compiled from has its parameters where C puts them)
  (Just a, Just s) | not (conventional a (semRegs sem) (isPointer entry) s) -> Left "it takes or gives values where C would not put them"
                   | Just why <- throughPointers a -> Left why
  (Just a, Just s) -> case concatMap (meets a) (entry : callersOf prog entry) of
    [] | r : _ <- keeps a, not (null (sigStack s)) -> Left ("it has arguments on the stack, and a caller keeps " ++ r ++ " across the call")
       | otherwise -> Right (Fit (M.toList links) (keeps a))
    fs -> Left ("it is called, or calls, in a way C has no words for: " ++ intercalate "; " (take 3 fs))
  where
    -- what it calls through a pointer gets its arguments by the type the C
    -- gives the pointer: a register for pointers only takes a pointer, and
    -- those on the stack are in the order C counts them in ('laidOut'), but
    -- where the stack grows up, where no such order is known
    throughPointers a = listToMaybe
      [ why | ns <- via
            , Just why <- [ if any (not . placed) ns then Just "it calls through a pointer with arguments on the stack, and it is not known where C puts them"
                            else if asPassed a [ Passed n (if isStack n then w else bits n) (n `elem` rmPointerArgs rm) (rmFloatReg rm n) (stackAt n) | (n, w) <- ns ] then Nothing
                            else Just "it calls through a pointer with arguments where C would not put them" ] ]
    links = M.mapMaybe id (maybe M.empty (\a -> byLinkCalls isa sem a prog isPointer img entry) (isaAsm isa))
    -- (pKept: of a caller in code no known function contains, which is never
    -- printed, and its code stays)
    keeps a = S.toList (S.fromList (M.findWithDefault [] entry (pKept prog)
                                    ++ concat [ rs | f <- callersOf prog entry, f /= entry, Just (Kept rs) <- [M.lookup entry (ownWay a f)] ]))
    isStack n = M.notMember n (rmRegs rm)
    placed (n, w) = not (isStack n) || (rmStackDown rm && w > 0 && isJust (stackAt n))
    stackAt n = case n of { 's' : 't' : 'k' : '_' : at | [(c, "")] <- readHex at -> Just c; _ -> Nothing }
    bits n = maybe 0 T.someBits (M.lookup n (rmRegs rm))
    rm = semRegs sem
    ownWay a f = joined isa sem a prog isPointer img f
    -- (a register that the function itself keeps across a call is no matter:
    -- its new code has it in a variable, and the compiler takes it that a
    -- call changes what the convention lets it change)
    meets a f
      | f == entry = [ "calling sub_" ++ showHex g "" ++ ", " ++ w | (g, Both w) <- M.toList (ownWay a f), g `M.notMember` links ]
      | otherwise  = [ "called by sub_" ++ showHex f "" ++ ", " ++ w | Just (Both w) <- [M.lookup entry (ownWay a f)] ]

-- | Why C would call one of these functions otherwise than the image's is
-- called, if so: the C's declaration of it, in this text, against the
-- image's prototype (as the decompiler prints it). Given the functions, by
-- the name the C uses.
--
-- The C may have been printed with another analysis than the image's now:
-- one that knew a caller more, and so a result register more, declares a
-- function that returns one register as returning an fw_ret, which the
-- compiler returns in memory. Called so, the image's function gets its
-- arguments in the wrong registers. What the analyses may disagree on
-- without changing a call (a parameter that is a pointer, or signed) does
-- not count.
declaredAs :: RegModel -> String -> [(String, String)] -> Either String ()
declaredAs rm text protos = sequence_
  [ Left ("declares " ++ shown n theirs ++ ", and the image's is " ++ shown n mine)
  | (n, proto) <- protos, Just theirs <- [defined n text], Just mine <- [defined n proto]
  , passing rm theirs /= passing rm mine ]
  where shown n (r, as) = r ++ " " ++ n ++ "(" ++ intercalate ", " as ++ ")"

-- | The prototype of the function with that name, as its return type and
-- the types of its parameters, from where a line starts with it:
-- "fw_ret sub_1(uint64_t rdi, struct s *p)" gives ("fw_ret", ["uint64_t",
-- "struct s *"]). Spaces do not count, nor the names of the parameters,
-- nor static or inline.
defined :: String -> String -> Maybe (String, [String])
defined name text = listToMaybe
  [ (unwords (filter (`notElem` ["static", "inline", "extern"]) (words (norm ret))), if map norm args == ["void"] then [] else map (norm . unnamed) args)
  | l <- lines text, not (null l), not (isSpace (head l))
  , (ret, rest) <- [ (take i l, drop (i + length name + 1) l) | (i, t) <- zip [0 ..] (tails l), (name ++ "(") `isPrefixOf` t
                   , i > 0, isSpace (l !! (i - 1)) || l !! (i - 1) == '*' ]
  , all (\c -> isAlphaNum c || c == '_' || c == '*' || isSpace c) ret, words ret `notElem` [["return"], ["else"]]
  , (inside, ')' : _) <- [break (== ')') rest], '(' `notElem` inside
  , let args = if all isSpace inside then [] else splitOn inside ]
  where
    splitOn s = case break (== ',') s of
      (a, _ : more) -> a : splitOn more
      (a, [])       -> [a]
    -- (the parameter's name dropped, a '*' before it kept)
    unnamed a = case reverse (dropWhile isSpace (reverse a)) of
      t | ws@(_ : _ : _) <- words t, let w = last ws, any (\c -> isAlphaNum c || c == '_') w
          -> unwords (init ws) ++ filter (== '*') w
      t -> t
    norm = unwords . words . concatMap (\c -> if c == '*' then " * " else [c])

-- | Of a prototype, what decides how a call is made: a pointer is an
-- address, a signed integer is passed as an unsigned one, and a float as a
-- double.
passing :: RegModel -> (String, [String]) -> (String, [String])
passing rm (r, as) = (kind r, map kind as)
  where
    kind t
      | '*' `elem` t = ctype (rmAddrBits rm)
      | t `elem` ["float", "double"] = "double"
      | otherwise = unwords [ unsigned w | w <- words t, w `notElem` ["volatile", "const"] ]
    unsigned w = case w of
      'i' : 'n' : 't' : more | "_t" `isSuffixOf` more -> "uint" ++ more
      _ -> w

