module Dotprod where

import Data.Vector (Vector, (!))
import qualified Data.Vector as V

{-@ dotprod :: x:Vector Int -> {y:Vector Int | vlen y = vlen x} -> Int @-}
dotprod :: Vector Int -> Vector Int -> Int
dotprod x y = go 0 0
  where
    go i acc
      | i < V.length x = go (i + 1) (acc + x ! i * y ! i)
      | otherwise = acc
