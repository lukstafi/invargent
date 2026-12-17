module Blind.Fft (fft) where

import Arr
import Data.IORef
import Ext (div2, div4, fdiv, ffor, twoPi)

{-@ fft :: x:{v:Arr Double | 2 <= alen v} -> {y:Arr Double | alen x <= alen y} -> IO Int @-}
fft :: Arr Double -> Arr Double -> IO Int
fft x y = do
  stages n (div4 n)
  pairs 1 4
  permute 1 1
  pure n
  where
    n = size x - 1
    combine v i j = do
      u <- get v i
      w <- get v j
      set v i (u+w)
      pure (u-w)
    stages width gap
      | width <= 2 = pure ()
      | otherwise = do
          let e = fdiv twoPi (fromIntegral width)
          angle <- newIORef 0
          triple <- newIORef 0
          ffor 1 gap $ \j -> do
            a <- readIORef angle
            b <- readIORef triple
            writeIORef angle (a+e)
            writeIORef triple (b+3*e)
            let group start stride
                  | start >= n = pure ()
                  | otherwise = do
                      let butterfly i
                            | i+3*gap > n = pure ()
                            | otherwise = do
                                let p = i+gap
                                    q = p+gap
                                    r = q+gap
                                u <- combine x i q
                                v <- combine x p r
                                w <- combine y i q
                                z <- combine y p r
                                set x q ((u+z)*cos a - (v-w)*sin a)
                                set y q ((w-v)*cos a - (u+z)*sin a)
                                set x r ((u-z)*cos b + (v+w)*sin b)
                                set y r ((v+w)*cos b - (u-z)*sin b)
                                butterfly (i+stride)
                      butterfly start
                      group (2*stride+j-width) (4*stride)
            group j (2*width)
          stages (div2 width) (div2 gap)
    pairs start stride
      | start >= n = pure ()
      | otherwise = do
          let pair i
                | i+1 > n = pure ()
                | otherwise = do
                    combine x i (i+1) >>= set x (i+1)
                    combine y i (i+1) >>= set y (i+1)
                    pair (i+stride)
          pair start
          pairs (2*stride-1) (4*stride)
    half = div2 n
    swap v i j = do
      t <- get v j
      get v i >>= set v j
      set v i t
    permute i j
      | i >= n = pure ()
      | otherwise = do
          if i < j then swap x i j >> swap y i j else pure ()
          let advance h k
                | h <= k = permute (i+1) (h+k)
                | otherwise = advance (h-k) (div2 k)
          advance j half
