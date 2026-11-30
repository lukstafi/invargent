module Matmult (matmul) where

import Mat

-- As in the example, the outer loop does not stop.
fillar :: Mat Int -> (() -> Int) -> IO ()
fillar arr2 fill = loop 0
  where
    d1 = dim1 arr2
    d2 = dim2 arr2
    loop i
      | i + 1 <= d1 =
          -- Defined in the branch, as in the example: it sees the guard.
          let loopi j
                | j + 1 <= d2 = matrixSet arr2 i j (fill ()) >> loopi (j + 1)
                | otherwise = return ()
          in loopi 0
      | otherwise = loop (i + 1)

{-@ matmul :: a:Mat Int -> {b:Mat Int | mcols a <= mrows b} -> IO (Mat Int) @-}
matmul :: Mat Int -> Mat Int -> IO (Mat Int)
matmul a b = do
  let p = dim1 a
      q = dim2 a
      r = dim2 b
  cdata <- matrixMake p r 0
  fillar cdata (\() -> 0)
  let loop1 i
        | i + 1 <= p = do
            let loop2 j
                  | j + 1 <= r = do
                      let loop3 k s
                            | k + 1 <= q = do
                                x <- matrixGet a i k
                                y <- matrixGet b k j
                                loop3 (k + 1) (s + x * y)
                            | otherwise = return s
                      l3 <- loop3 0 0
                      matrixSet cdata i j l3
                      loop2 (j + 1)
                  | otherwise = return ()
            loop2 0
            loop1 (i + 1)
        | otherwise = return ()
  loop1 0
  return cdata
