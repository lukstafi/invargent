module Blind.Bsearch (bsearch) where

import Arr
import Ext (div2)

bsearch :: Ord a => a -> Arr a -> IO (Maybe a)
bsearch key a = go 0 (size a - 1)
  where
    go lo hi
      | hi < lo = pure Nothing
      | otherwise = do
          let mid = div2 (lo + hi)
          x <- get a mid
          case compare key x of
            LT -> go lo (mid-1)
            GT -> go (mid+1) hi
            EQ -> pure (if key == x then Just x else Nothing)
