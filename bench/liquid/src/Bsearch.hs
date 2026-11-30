module Bsearch (Answer (..), bsearch) where

import Arr

data Answer a = NotFound | Found a

look :: Ord a => a -> Arr a -> Int -> Int -> IO (Answer a)
look key vec lo hi
  | lo <= hi = do
      let m = (hi + lo) `div` 2
      x <- get vec m
      case compare key x of
        LT -> look key vec lo (m - 1)
        GT -> look key vec (m + 1) hi
        EQ -> return (if key == x then Found x else NotFound)
  | otherwise = return NotFound

bsearch :: Ord a => a -> Arr a -> IO (Answer a)
bsearch key vec = look key vec 0 (size vec - 1)
