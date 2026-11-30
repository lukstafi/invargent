module Gauss (gauss) where

import Arr
import Ext
import Mat

{-@ getRow :: dat:Mat Double -> {i:Nat | i < mrows dat} -> IO ({v:Arr Double | alen v = mcols dat}) @-}
getRow :: Mat Double -> Int -> IO (Arr Double)
getRow dat i = do
  let stride = dim2 dat
  rowData <- make stride 0
  let extract j
        | j + 1 <= stride = matrixGet dat i j >>= set rowData j >> extract (j + 1)
        | otherwise = return ()
  extract 0
  return rowData

putRow :: Mat Double -> Int -> Arr Double -> IO ()
putRow dat i row = put 0
  where
    stride = size row
    put j
      | j + 1 <= stride = get row j >>= matrixSet dat i j >> put (j + 1)
      | otherwise = return ()

rowSwap :: Mat Double -> Int -> Int -> IO ()
rowSwap dat i j = do
  temp <- getRow dat i
  getRow dat j >>= putRow dat i
  putRow dat j temp

norm :: Arr Double -> Int -> Int -> IO ()
norm r n i = do
  x <- get r i
  set r i 1
  let loop k
        | k + 1 <= n = do
            y <- get r k
            set r k (fdiv y x)
            loop (k + 1)
        | otherwise = return ()
  loop (i + 1)

rowElim :: Arr Double -> Arr Double -> Int -> Int -> IO ()
rowElim r s n i = do
  x <- get s i
  set s i 0
  let loop k
        | k + 1 <= n = do
            y <- get s k
            z <- get r k
            set s k (y - x * z)
            loop (k + 1)
        | otherwise = return ()
  loop (i + 1)

{-@ gauss :: {dat:Mat Double | 1 <= mrows dat && mrows dat <= mcols dat} -> IO () @-}
gauss :: Mat Double -> IO ()
gauss dat = loop1 0
  where
    n = dim1 dat
    m = dim2 dat
    rowMax i j x mx
      | j + 1 <= n = do
          y <- abs <$> matrixGet dat j i
          if x < y then rowMax i (j + 1) y j else rowMax i (j + 1) x mx
      | otherwise = return mx
    loop1 i
      | i + 1 <= n = do
          x <- abs <$> matrixGet dat i i
          mx <- rowMax i (i + 1) x i
          getRow dat mx >>= \r -> norm r m i
          rowSwap dat i mx
          let loop2 j
                | j + 1 <= n = do
                    ri <- getRow dat i
                    rj <- getRow dat j
                    rowElim ri rj m i
                    loop2 (j + 1)
                | otherwise = return ()
          loop2 (i + 1)
          loop1 (i + 1)
      | otherwise = return ()
