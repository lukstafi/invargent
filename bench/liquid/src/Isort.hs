module Isort (insertSort) where

import Arr

{-@ insertSort :: arr:Arr a -> Nat -> {finish:Nat | finish < alen arr} -> IO () @-}
insertSort :: Ord a => Arr a -> Int -> Int -> IO ()
insertSort arr start finish = outer (start + 1)
  where
    swap i j = do
      tmpj <- get arr j
      tmpi <- get arr i
      set arr i tmpj
      set arr j tmpi
    outer i
      | finish + 1 <= i = return ()
      | otherwise = inner i
      where
        inner j
          | j <= start = outer (i + 1)
          | otherwise = do
              a <- get arr j
              b <- get arr (j - 1)
              if a < b
                then swap j (j - 1) >> inner (j - 1)
                else outer (i + 1)
