module Blind.Simplex (simplex) where

import Mat
import Ext (fdiv, runtimeFailure)

{-@ simplex :: {a:Mat Double | 1 <= mrows a && 2 <= mcols a} -> IO () @-}
simplex :: Mat Double -> IO ()
simplex a = step
  where
    rows = dim1 a
    cols = dim2 a
    negative j
      | j+2 > cols = pure False
      | otherwise = do
          x <- matrixGet a 0 j
          if x < 0 then pure True else negative (j+1)
    unbounded j
      | j+2 > cols = pure False
      | otherwise = do
          let check i
                | i >= rows = pure True
                | otherwise = do
                    x <- matrixGet a i j
                    if x < 0 then check (i+1) else unbounded (j+1)
          check 0
    enter best c j
      | j+2 > cols = pure best
      | otherwise = do
          x <- matrixGet a 0 j
          if x < c then enter j x (j+1) else enter best c (j+1)
    pivot j = do
      let initial i
            | i >= rows = runtimeFailure "init_ratio: no variable found"
            | otherwise = do
                x <- matrixGet a i j
                if not (0 < x) then initial (i+1) else do
                  y <- matrixGet a i (cols-1)
                  depart i (fdiv y x) (i+1)
          depart best ratio i
            | i >= rows = pure best
            | otherwise = do
                x <- matrixGet a i j
                if not (0 < x) then depart best ratio (i+1) else do
                  y <- matrixGet a i (cols-1)
                  let r = fdiv y x
                  if r < ratio then depart i r (i+1) else depart best ratio (i+1)
      i <- initial 1
      scale <- matrixGet a i j
      let norm k
            | k >= cols = pure ()
            | otherwise = do
                x <- matrixGet a i k
                matrixSet a i k (fdiv x scale)
                norm (k+1)
          transform r
            | r >= rows = pure ()
            -- The source applies its row operation on equality.
            | r == i = do
                c <- matrixGet a r j
                let update k
                      | k >= cols = pure ()
                      | otherwise = do
                          x <- matrixGet a r k
                          y <- matrixGet a i k
                          matrixSet a r k (x-y*c)
                          update (k+1)
                update 1
                transform (r+1)
            | otherwise = transform (r+1)
      norm 1
      transform 0
    step = do
      neg <- negative 1
      if not neg then pure () else do
        stop <- unbounded 1
        if stop then pure () else do
          c <- matrixGet a 0 1
          j <- enter 1 c 2
          pivot j
          simplex a
