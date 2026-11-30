module Queen (queens) where

import Arr
import Ext

{-@ queens :: {size:Int | 1 <= size} -> IO () @-}
queens :: Int -> IO ()
queens size = do
  board <- make size (0 :: Int)
  let printRow pos = do
        putStr (stringMake (pos - 1) '.')
        putStr "Q"
        putStrLn (stringMake (size - pos) '.')
      printQueens = aux 0
        where
          aux row
            | size <= row = return ()
            | otherwise = get board row >>= printRow >> aux (row + 1)
      solved j = do
        q2j <- get board j
        let aux i
              | i + 1 <= j = do
                  q2i <- get board i
                  if q2i == q2j then return False
                  else if abs (q2j - q2i) == j - i then return False
                  else aux (i + 1)
              | otherwise = return True
        aux 0
      loop row = do
        q <- get board row
        let next = q + 1
        if size + 1 <= next
          then do
            set board row 0
            if row <= 0 then return () else loop (row - 1)
          else do
            set board row next
            ok <- solved row
            if ok
              then if size <= row + 1 then printQueens >> loop row else loop (row + 1)
              else loop row
  loop 0
