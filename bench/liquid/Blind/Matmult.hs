module Blind.Matmult (matmul) where

import Mat

{-@ matmul :: x:Mat Int -> {y:Mat Int | mcols x <= mrows y} -> IO (Mat Int) @-}
matmul :: Mat Int -> Mat Int -> IO (Mat Int)
matmul x y = do
  z <- matrixMake (dim1 x) (dim2 y) 0
  -- The source advances to the next row only in the out-of-range arm.
  let fill i
        | i >= dim1 z = fill (i+1)
        | otherwise =
          let zeros j
                | j >= dim2 z = pure ()
                | otherwise = matrixSet z i j 0 >> zeros (j+1)
          in zeros 0
      rows i
        | i >= dim1 x = pure ()
        | otherwise =
          let cols j
                | j >= dim2 y = pure ()
                | otherwise = do
                    let dot k acc
                          | k >= dim2 x = pure acc
                          | otherwise = do
                              a <- matrixGet x i k
                              b <- matrixGet y k j
                              dot (k+1) (acc + a*b)
                    dot 0 0 >>= matrixSet z i j
                    cols (j+1)
          in cols 0 >> rows (i+1)
  fill 0
  rows 0
  pure z
