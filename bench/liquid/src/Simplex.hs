module Simplex (simplex) where

import Ext
import Mat

-- step 1
isNegAux :: Mat Double -> Int -> IO Bool
isNegAux a j
  | j + 2 <= dim2 a = do
      x <- matrixGet a 0 j
      if x < 0 then return True else isNegAux a (j + 1)
  | otherwise = return False

isNeg :: Mat Double -> IO Bool
isNeg a = isNegAux a 1

-- step 2
unb1 :: Mat Double -> Int -> Int -> IO Bool
unb1 a i j
  | j + 2 <= dim2 a = do
      x <- matrixGet a 0 j
      if x < 0 then unb2 a (i + 1) j else unb1 a 0 (j + 1)
  | otherwise = return False
  where
    unb2 a' i' j'
      | i' + 1 <= dim1 a' = do
          y <- matrixGet a' i' j'
          if y < 0 then unb2 a' (i' + 1) j' else unb1 a' 0 (j' + 1)
      | otherwise = return True

-- step 6
normAux :: Mat Double -> Int -> Double -> Int -> IO ()
normAux a i c j
  | j + 1 <= dim2 a = do
      x <- matrixGet a i j
      matrixSet a i j (fdiv x c)
      normAux a i c (j + 1)
  | otherwise = return ()

norm :: Mat Double -> Int -> Int -> IO ()
norm a i j = do
  c <- matrixGet a i j
  normAux a i c 1

rowOpAux1 :: Mat Double -> Int -> Int -> Double -> Int -> IO ()
rowOpAux1 a i i' c j
  | j + 1 <= dim2 a = do
      x <- matrixGet a i' j
      y <- matrixGet a i j
      matrixSet a i' j (x - y * c)
      rowOpAux1 a i i' c (j + 1)
  | otherwise = return ()

rowOpAux2 :: Mat Double -> Int -> Int -> Int -> IO ()
rowOpAux2 a i i' j = do
  c <- matrixGet a i' j
  rowOpAux1 a i i' c 1

rowOpAux3 :: Mat Double -> Int -> Int -> Int -> IO ()
rowOpAux3 a i j i'
  | i' + 1 <= dim1 a =
      if i' <= i && i <= i'
        then rowOpAux2 a i i' j >> rowOpAux3 a i j (i' + 1)
        else rowOpAux3 a i j (i' + 1)
  | otherwise = return ()

rowOp :: Mat Double -> Int -> Int -> IO ()
rowOp a i j = norm a i j >> rowOpAux3 a i j 0

{-@ simplex :: {a:Mat Double | 1 <= mrows a && 2 <= mcols a} -> IO () @-}
simplex :: Mat Double -> IO ()
simplex a = do
  neg <- isNeg a
  if neg
    then do
      unb <- unb1 a 0 1
      if unb
        then return ()
        else do
          c0 <- matrixGet a 0 1
          j <- enterVar 1 c0 2
          (i0, r) <- initRatio j 1
          i <- departVar j i0 r (i0 + 1)
          rowOp a i j
          simplex a
    else return ()
  where
    last = dim2 a - 1
    -- step 3
    enterVar j c j'
      | j' + 2 <= dim2 a = do
          c' <- matrixGet a 0 j'
          if c' < c then enterVar j' c' (j' + 1) else enterVar j c (j' + 1)
      | otherwise = return j
    -- step 4
    departVar j i r i'
      | i' + 1 <= dim1 a = do
          c' <- matrixGet a i' j
          if 0 < c'
            then do
              b <- matrixGet a i' last
              let r' = fdiv b c'
              if r' < r then departVar j i' r' (i' + 1) else departVar j i r (i' + 1)
            else departVar j i r (i' + 1)
      | otherwise = return i
    -- step 5
    initRatio j i
      | i + 1 <= dim1 a = do
          c <- matrixGet a i j
          if 0 < c
            then do
              b <- matrixGet a i last
              return (i, fdiv b c)
            else initRatio j (i + 1)
      | otherwise = runtimeFailure "init_ratio: no variable found"
