-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Decompiled functions as files: the modules a person divided them into,
-- and the rest one by one.
--
-- A module is a @.c@ with its functions, in the order of their addresses,
-- and a @.h@ with what others need of it: its structs, its globals and the
-- functions' prototypes. A global or a struct that nobody placed goes where
-- it is used, if that is one module, and else to @image.h@, with everything
-- that belongs to no module.
--
-- Headers may need each other's structs, in a circle. So each has its own
-- structs first, which need no other (their fields are numbers), then the
-- headers it needs, and then what needs structs.
module Disasm.Decompile.Modules
  ( files
  , homes
  , common
  ) where

import           Data.List (isInfixOf, nub, sortOn)
import qualified Data.Map.Strict as M
import           Data.Maybe (catMaybes)
import qualified Data.Set as S
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Isa(isaSem, isaUnit)
  , semRegs
  )
import           Disasm.Decompile
  ( Decl(dcItem, dcName, dcText)
  , Printed(prBody, prCallees, prDecls, prEntry, prName, prNames, prProto)
  , prText
  )
import           Disasm.Decompile.Rename (identifiers)
import           Disasm.IR (RegModel(rmAddrBits, rmDeclares, rmRegs, rmStackDown))
import           Disasm.IR.Typed (someBits)
import           Disasm.Notes (Item(OfFunc, OfStruct), Notes(nFiles), guardOf)
import           Numeric (showHex)

-- | Each file's name and text. Every @.c@ compiles on its own.
files :: Isa -> Notes -> [Printed] -> [(FilePath, String)]
files isa notes ps =
  (common ++ ".h", text common) : concat [ (m ++ ".h", text m) : [ (m ++ ".c", source m) | M.member m functions ] | m <- modules ]
  ++ [ (alone p ++ ".c", concatMap (include (alone p)) (common : needs (alone p) (prText p)) ++ prText p) | p <- unplaced ]
  ++ [ ("stack.c", stackC (semRegs sem)) | any ("stack_sp" `isInfixOf`) texts, Just sem <- [isaSem isa] ]
  where
    -- The program's stack, where a function's frame address escapes:
    -- one C array, laid out as the machine's stack, that
    -- each function's frame is a part of from its entry stack pointer.
    stackC rm = unlines $
      [ "#include <stdint.h>"
      , "/* the program's stack, as the machine's: every frame whose address escapes is in it */"
      , unitT ++ " stack_[0x" ++ showHex stackUnits "" ++ "];"
      , "volatile " ++ addrT ++ " stack_sp = (" ++ addrT ++ ")(uintptr_t)&stack_[" ++ (if rmStackDown rm then "0x" ++ showHex stackUnits "" else "0") ++ "];" ]
      -- (the callee-saved registers of frames printed with no object
      -- bounds: one global each, as the machine's register)
      ++ [ "volatile uint" ++ show (max 8 (someBits sr)) ++ "_t " ++ g ++ ";"
         | (r, sr) <- M.toList (rmRegs rm), let g = "reg_" ++ r, any (g `isInfixOf`) saving ]
      where addrT = "uint" ++ show (head ([ n | n <- [8, 16, 32], rmAddrBits rm <= n ] ++ [64 :: Int])) ++ "_t"
    unitT = case isaUnit isa of { ByteAddressed -> "uint8_t"; WordAddressed n -> "uint" ++ show n ++ "_t" }
    stackUnits = case isaUnit isa of { ByteAddressed -> 0x10000; WordAddressed _ -> 0x800 } :: Integer
    texts = map prText ps
    -- (looked for once in every text, and not for each register)
    saving = filter ("reg_" `isInfixOf`) texts
    unplaced = [ p | p <- ps, moduleOf notes p == Nothing ]
    alone p = "0x" ++ showHex (prEntry p) ""
    functions = M.map (sortOn prEntry) (M.fromListWith (++) [ (m, [p]) | p <- ps, Just m <- [moduleOf notes p] ])
    modules = S.toList (S.union (M.keysSet functions) (S.delete common (M.keysSet placed)))

    placed = M.fromListWith (flip (++)) [ (m, [d]) | (m, d) <- M.elems (homes notes ps) ]
    declsOf m = sortOn dcItem (M.findWithDefault [] m placed)
    structsOf m = [ dcText d | d <- declsOf m, isStruct d ]
    globalsOf m = [ dcText d | d <- declsOf m, not (isStruct d) ]
    isStruct d = case dcItem d of { Just (OfStruct _) -> True; _ -> False }
    protosOf m = nub (concatMap prProto (if m == common then unplaced else M.findWithDefault [] m functions))

    -- the modules whose headers a text needs
    needs m t = [ o | o <- S.toList (S.unions [ M.findWithDefault S.empty i providers | i <- S.toList (identifiers t) ]), o /= m, o /= common ]
    providers = M.fromListWith S.union ([ (n, S.singleton m) | m <- modules, n <- map dcName (declsOf m) ++ map prName (M.findWithDefault [] m functions) ])

    text m = unlines (["#ifndef " ++ guardOf m, "#define " ++ guardOf m, "#include \"fwdec.h\""])
      ++ concat (structsOf m)
      ++ concat [ include m common | m /= common ]
      ++ concatMap (include m) (needs m (concat (globalsOf m ++ protosOf m)))
      ++ unlines (if m == common then devices else [])
      ++ concat (globalsOf m)
      ++ unlines (protosOf m ++ (if m == common then elsewhere else []) ++ ["#endif"])
    source m = concatMap (include m) (common : m : needs m body) ++ concat [ '\n' : prBody p | p <- fs ]
      where fs = M.findWithDefault [] m functions
            body = concatMap prBody fs
    devices = maybe [] (\sem -> rmDeclares (semRegs sem) (`S.member` S.unions (map prNames ps))) (isaSem isa)
    -- called, and not among these
    elsewhere = M.elems (M.withoutKeys (M.unions (map prCallees ps)) (S.fromList [ "sub_" ++ showHex (prEntry p) "" | p <- ps ]))

    include from m = "#include \"" ++ up from ++ m ++ ".h\"\n"
    -- (found from the file that includes it, wherever the compiler runs)
    up m = concat [ "../" | '/' <- m ]

-- | The header of what belongs to no module.
common :: FilePath
common = "image"

moduleOf :: Notes -> Printed -> Maybe FilePath
moduleOf notes p = M.lookup (OfFunc (prEntry p)) (nFiles notes)

-- | What the functions declare, each once (by its text), and the module it
-- is in.
homes :: Notes -> [Printed] -> M.Map String (FilePath, Decl)
homes notes ps = M.mapMaybe home (M.fromListWith (\(d, x) (_, y) -> (d, S.union x y))
                   [ (dcText d, (d, S.singleton (moduleOf notes p))) | p <- ps, d <- prDecls p ])
  where
    home (d, users) = case (dcItem d >>= (`M.lookup` nFiles notes), catMaybes (S.toList users)) of
      (Just m, _)    -> Just (m, d)
      (Nothing, [])  -> Nothing        -- only functions with a file each, which declare it themselves
      (Nothing, [m]) -> Just (m, d)
      _              -> Just (common, d)
