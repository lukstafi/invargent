-- by: Dave Edelblute, edelblut@cod.nosc.mil, 05 Jan 1993
-- Translated from C to de Caml: Hongwei Xi, 07 Nov 1998
-- Modified: R. Mayer to work with hist benchmark routines.
-- Translated to InvarGenT: Lukasz Stafiniak, 30 Jan 2015
-- Ported from examples/liquid_fft.gadt to LiquidHaskell for #17.
module Fft (fft) where

import Arr
import Data.IORef
import Ext

{-@ fft :: {px:Arr Double | 2 <= alen px} -> {py:Arr Double | alen px <= alen py} -> IO Int @-}
fft :: Arr Double -> Arr Double -> IO Int
fft px py = do
  let n = size px - 1
      loop n2 n4
        | n2 <= 2 = return () -- the case n2 = 2 is treated below
        | otherwise = do
            let e = fdiv twoPi (fromIntegral n2)
                e3 = 3 * e
            a <- newIORef 0
            a3 <- newIORef 0
            let forbod j = do
                  cc1 <- cos <$> readIORef a
                  ss1 <- sin <$> readIORef a
                  cc3 <- cos <$> readIORef a3
                  ss3 <- sin <$> readIORef a3
                  modifyIORef a (+ e)
                  modifyIORef a3 (+ e3)
                  let loop1 i0 i1 i2 i3 d
                        | n + 1 <= i3 = return () -- out of bounds
                        | otherwise = do
                            gpxi0 <- get px i0
                            gpxi2 <- get px i2
                            let r1 = gpxi0 - gpxi2
                            set px i0 (gpxi0 + gpxi2)
                            gpxi1 <- get px i1
                            gpxi3 <- get px i3
                            let r2 = gpxi1 - gpxi3
                            set px i1 (gpxi1 + gpxi3)
                            gpyi0 <- get py i0
                            gpyi2 <- get py i2
                            let s1 = gpyi0 - gpyi2
                            set py i0 (gpyi0 + gpyi2)
                            gpyi1 <- get py i1
                            gpyi3 <- get py i3
                            let s2 = gpyi1 - gpyi3
                            set py i1 (gpyi1 + gpyi3)
                            let s3 = r1 - s2
                                r1' = r1 + s2
                                s2' = r2 - s1
                                r2' = r2 + s1
                            set px i2 (r1' * cc1 - s2' * ss1)
                            set py i2 (negate s2' * cc1 - r1' * ss1)
                            set px i3 (s3 * cc3 + r2' * ss3)
                            set py i3 (r2' * cc3 - s3 * ss3)
                            loop1 (i0 + d) (i1 + d) (i2 + d) (i3 + d) d
                      loop2 is d
                        | n <= is = return ()
                        | otherwise = do
                            let i1 = is + n4
                                i2 = i1 + n4
                                i3 = i2 + n4
                            loop1 is i1 i2 i3 d
                            loop2 (2 * d + j - n2) (4 * d)
                  loop2 j (2 * n2)
            ffor 1 n4 forbod
            loop (div2 n2) (div2 n4)
  loop n (div4 n)
  let loop1 i0 i1 d
        | n + 1 <= i1 = return ()
        | otherwise = do
            r1 <- get px i0
            x1 <- get px i1
            set px i0 (r1 + x1)
            set px i1 (r1 - x1)
            r1' <- get py i0
            y1 <- get py i1
            set py i0 (r1' + y1)
            set py i1 (r1' - y1)
            loop1 (i0 + d) (i1 + d) d
      loop2 is d
        | n <= is = return ()
        | otherwise = loop1 is (is + 1) d >> loop2 (2 * d - 1) (4 * d)
  loop2 1 4
  let loop1' j k
        | j <= k = j + k
        | otherwise = loop1' (j - k) (div2 k)
      loop2' i j
        | n <= i = return ()
        | otherwise = do
            if j <= i
              then return ()
              else do
                xt <- get px j
                get px i >>= set px j
                set px i xt
                yt <- get py j
                get py i >>= set py j
                set py i yt
            loop2' (i + 1) (loop1' j (div2 n))
  loop2' 1 1
  return n
