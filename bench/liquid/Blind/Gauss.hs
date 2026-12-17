module Blind.Gauss (gauss) where

import Arr
import Mat
import Ext (fdiv)

{-@ gauss :: {a:Mat Double | mrows a <= mcols a} -> IO () @-}
gauss :: Mat Double -> IO ()
gauss a = pivot 0
  where
    n = dim1 a
    m = dim2 a
    readRow i = do
      row <- make m 0
      let copy j
            | j >= m = pure row
            | otherwise = do
                matrixGet a i j >>= set row j
                copy (j+1)
      copy 0
    writeRow i row = go 0
      where
        go j
          | j >= size row = pure ()
          | otherwise = do
              get row j >>= matrixSet a i j
              go (j+1)
    pivot i
      | i >= n = pure ()
      | otherwise = do
          let best j high ix
                | j >= n = pure ix
                | otherwise = do
                    y <- abs <$> matrixGet a j i
                    if high < y then best (j+1) y j else best (j+1) high ix
          x <- matrixGet a i i
          ix <- best (i+1) (abs x) i
          -- As in the fixture, normalization and elimination edit copies.
          row <- readRow ix
          scale <- get row i
          set row i 1
          let norm k
                | k >= m = pure ()
                | otherwise = do
                    v <- get row k
                    set row k (fdiv v scale)
                    norm (k+1)
          norm (i+1)
          tmp <- readRow i
          readRow ix >>= writeRow i
          writeRow ix tmp
          let eliminate j
                | j >= n = pure ()
                | otherwise = do
                    r <- readRow i
                    s <- readRow j
                    c <- get s i
                    set s i 0
                    let update k
                          | k >= m = pure ()
                          | otherwise = do
                              y <- get s k
                              z <- get r k
                              set s k (y-c*z)
                              update (k+1)
                    update (i+1)
                    eliminate (j+1)
          eliminate (i+1)
          pivot (i+1)
