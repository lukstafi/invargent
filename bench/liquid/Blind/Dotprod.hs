module Blind.Dotprod (dotprod) where

import Arr

{-@ dotprod :: x:Arr Int -> {y:Arr Int | alen x <= alen y} -> IO Int @-}
dotprod :: Arr Int -> Arr Int -> IO Int
dotprod x y = go 0 0
  where
    go i acc
      | i >= size x = pure acc
      | otherwise = do
          a <- get x i
          b <- get y i
          go (i+1) (a*b + acc)
