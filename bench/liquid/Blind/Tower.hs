module Blind.Tower (play) where

import Arr
import Ext (stringMake)

{-@ play :: {v:Int | v > 0} -> IO () @-}
play :: Int -> IO ()
play n = do
  l <- make n (0 :: Int)
  m <- make n 0
  r <- make n 0
  let start i
        | i+1 >= n = pure ()
        | otherwise = set l i (i+1) >> start (i+1)
      piece post i = do
        d <- get post i
        putStr (stringMake (d-2) ' ' ++ stringMake (n-d-1) '#')
      display i
        | i+1 >= n = putStrLn ""
        | otherwise = do
            piece l i
            putChar ' '
            piece m i
            putChar ' '
            piece r i
            putChar '\n'
            display (i+1)
      -- Move k+1 disks. Each cursor points at its block's last disk.
      move :: Int -> Arr Int -> Int -> Arr Int -> Int -> Arr Int -> Int -> IO ()
      move k src s dst d aux a = do
        if k > 0 then move (k-1) src (s-1) aux a dst d else pure ()
        get src s >>= set dst d
        set src s 0
        display 0
        if k > 0 then move (k-1) aux a dst (d-1) src s else pure ()
  start 0
  display 0
  move (n-1) l (n-1) r (n-1) m (n-1)
