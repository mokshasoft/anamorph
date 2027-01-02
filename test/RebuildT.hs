-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What becomes of an image's units when it is built again: each has one
-- use, only old code is taken away, and an image that is otherwise is found.
module RebuildT (rebuildTests) where

import           Data.Bits (xor)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Disasm.Rebuild
  ( Code
  , Part(Part, ptAt, ptSize, ptUse)
  , Span
  , Use(Jump, Stays, Trap)
  , covers
  , partsOf
  , settled
  , without
  , wrong
  )
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , (.&&.)
  , (===)
  , choose
  , conjoin
  , counterexample
  , forAll
  , listOf
  , once
  , testProperty
  , vectorOf
  )

rebuildTests :: TestTree
rebuildTests = testGroup "an image built again"
  [ testProperty "a function becomes a jump and traps, its neighbours stay" $ once $
      parts 4 S.empty (M.fromList [(0x104, S.fromList [0x104 .. 0x10B])]) [(0x100, 0x10)]
        === [Part 0x100 4 Stays, Part 0x104 4 Jump, Part 0x108 4 Trap, Part 0x10C 4 Stays]
  , testProperty "one without room for the jump stays, and so does one whose room it has" $ once $
      fst (settled 4 S.empty (M.fromList [(0, S.fromList [0, 1]), (8, S.fromList [0, 1, 8, 9, 10, 11]), (4, S.fromList [1, 4, 5, 6, 7])]))
        === M.fromList [(8, S.fromList [0, 1, 8, 9, 10, 11]), (4, S.fromList [1, 4, 5, 6, 7])]
      .&&. fst (settled 4 S.empty (M.fromList [(0, S.fromList [0, 1, 5]), (4, S.fromList [4, 5, 6, 7]), (8, S.fromList [8, 9, 10, 11])]))
        === M.fromList [(8, S.fromList [8, 9, 10, 11])]
  , testProperty "each unit has one use" $ of' $ \size stays code spans ->
      covers spans (parts size stays code spans) === True
  , testProperty "what is no function's code, or stays, is not changed" $ of' $ \size stays code spans -> conjoin
      [ counterexample (show (p, a)) (a `S.member` S.unions (M.elems code) && a `S.notMember` stays)
      | p <- parts size stays code spans, ptUse p /= Stays, a <- take (fromIntegral (ptSize p)) [ptAt p ..] ]
  , testProperty "every function that does not stay has a jump of its own" $ of' $ \size stays code spans ->
      [ (ptAt p, ptSize p) | p <- parts size stays code spans, ptUse p == Jump ] === [ (e, size) | e <- M.keys (fst (settled size stays code)) ]
  , testProperty "a hole is cut out of the spans, and nothing else" $ forAll ((,) <$> choose (0, 40) <*> choose (0, 20)) $ \(at, n) ->
      let inside ss = S.fromList [ a | (s, k) <- ss, a <- take (fromIntegral k) [s ..] ]
          spans = [(5, 10), (20, 15)] :: [Span]
      in inside (without (at, n) spans) === S.difference (inside spans) (inside [(at, n)])
  , testProperty "an image as planned is right, and one changed unit is found" $ of' $ \size stays code spans ->
      let ps = parts size stays code spans
          made a = case [ ptUse p | p <- ps, a >= ptAt p, a - ptAt p < ptSize p ] of
            Stays : _ -> old a
            Trap : _  -> Just trap
            Jump : _  -> Just jump
            []        -> Nothing
          check new = wrong old new (const (Just (replicate (fromIntegral size) jump))) (const trap) ps
      in check made === [] .&&. conjoin [ counterexample (show a) (not (null (check (\b -> if b == a then xor 1 <$> made b else made b)))) | a <- [0 .. end - 1] ]
  ]
  where
    parts size stays code spans = let (big, small) = settled size stays code in partsOf size (S.unions (stays : M.elems small)) big spans
    old a = if a < end then Just (fromIntegral a) else Nothing
    trap = 0xDE :: Word16
    jump = 0xE9 :: Word16

end :: Word64
end = 48

-- | A jump's size, what stays, and functions of a small image, which may
-- share code: each has its entry, a stretch after it and some units anywhere.
of' :: (Word64 -> S.Set Word64 -> Code -> [Span] -> Property) -> Property
of' f = forAll gen $ \(size, stays, code) -> f size stays code [(0, end)]
  where
    gen = do
      size <- choose (1, 5)
      stays <- S.fromList <$> listOfAt
      count <- choose (0, 6)
      functions <- vectorOf count $ do
        e <- choose (0, end - 1)
        n <- choose (1, 12)
        more <- listOfAt
        pure (e, S.fromList (filter (< end) ([e .. e + n - 1] ++ more)))
      pure (size, stays, M.fromList functions)
    listOfAt = (take 4 <$> listOf (choose (0, end - 1))) :: Gen [Word64]
