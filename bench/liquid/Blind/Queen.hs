module Blind.Queen (queens) where

import Arr
import Ext (stringMake)

{-@ queens :: {v:Int | v > 0} -> IO () @-}
queens :: Int -> IO ()
queens n = do
  board <- make n (0 :: Int)
  let display i
        | i >= n = pure ()
        | otherwise = do
            p <- get board i
            putStr (stringMake (p-1) '.' ++ "Q" ++ stringMake (n-p) '.')
            display (i+1)
      safe row p i
        | i >= row = pure True
        | otherwise = do
            q <- get board i
            if q == p || abs (q-p) == row-i
              then pure False
              else safe row p (i+1)
      place row = do
        old <- get board row
        let p = old+1
        if p > n then do
          set board row 0
          if row == 0 then pure () else place (row-1)
        else do
          set board row p
          ok <- safe row p 0
          if not ok then place row
          else if row+1 < n then place (row+1)
          else display 0 >> place row
  place 0
