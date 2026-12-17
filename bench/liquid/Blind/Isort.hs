module Blind.Isort (insertSort) where

import Arr

{-@ insertSort :: a:Arr b -> Nat -> {hi:Int | hi < alen a} -> IO () @-}
insertSort :: Ord b => Arr b -> Int -> Int -> IO ()
insertSort a lo hi = outer (lo+1)
  where
    outer i
      | i > hi = pure ()
      | otherwise = inner i >> outer (i+1)
    inner j
      | j <= lo = pure ()
      | otherwise = do
          x <- get a j
          y <- get a (j-1)
          if x < y then do
            set a j y
            set a (j-1) x
            inner (j-1)
          else pure ()
