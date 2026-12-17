module Blind.Heapsort (heapsort, printArray) where

import Arr
import Ext (div2)

{-@ heapsort :: a:Arr b -> {m:Int | m <= alen a} -> {n:Int | n <= alen a} -> IO () @-}
heapsort :: Ord b => Arr b -> Int -> Int -> IO ()
heapsort a m n = build (div2 n - 1) >> sortDown (m-1)
  where
    swap i j = do
      x <- get a i
      y <- get a j
      set a i y
      set a j x
    sift limit i = do
      let left = 2*i+1
          right = left+1
      best <- if left >= limit then pure i else do
        x <- get a i
        y <- get a left
        pure (if x < y then left else i)
      next <- if right >= limit then pure best else do
        x <- get a best
        y <- get a right
        pure (if x < y then right else best)
      if i < next then swap i next >> sift limit next else pure ()
    build i
      | i < 0 = pure ()
      | otherwise = sift n i >> build (i-1)
    sortDown i
      | i < 1 = pure ()
      | otherwise = swap i 0 >> sift i 0 >> sortDown (i-1)

{-@ printArray :: a:Arr String -> Nat -> {j:Int | j <= alen a} -> IO () @-}
printArray :: Arr String -> Int -> Int -> IO ()
printArray a i j
  | i >= j = pure ()
  | otherwise = get a i >>= putStr >> printArray a (i+1) j
