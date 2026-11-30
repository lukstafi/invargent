module Heapsort (heapsort, printArray) where

import Arr

heapify :: Ord a => Int -> Arr a -> Int -> IO ()
heapify size dat i = do
  let left = 2 * i + 1
      right = 2 * i + 2
  largest1 <-
    if left + 1 <= size
      then do
        x <- get dat i
        y <- get dat left
        return (if x < y then left else i)
      else return i
  largest2 <-
    if right + 1 <= size
      then do
        x <- get dat largest1
        y <- get dat right
        return (if x < y then right else largest1)
      else return largest1
  if i + 1 <= largest2
    then do
      temp <- get dat i
      temp2 <- get dat largest2
      set dat i temp2
      set dat largest2 temp
      heapify size dat largest2
    else return ()

buildheap :: Ord a => Int -> Arr a -> IO ()
buildheap size dat = loop (size `div` 2 - 1)
  where
    loop i
      | 0 <= i = heapify size dat i >> loop (i - 1)
      | otherwise = return ()

{-@ heapsort :: Ord a => maxx:Int -> {size:Int | maxx <= size} -> {dat:Arr a | size <= alen dat} -> IO () @-}
heapsort :: Ord a => Int -> Int -> Arr a -> IO ()
heapsort maxx size dat = do
  buildheap size dat
  let loop i
        | 1 <= i = do
            temp <- get dat i
            get dat 0 >>= set dat i
            set dat 0 temp
            heapify i dat 0
            loop (i - 1)
        | otherwise = return ()
  loop (maxx - 1)

{-@ printArray :: dat:Arr String -> Nat -> {j:Int | j <= alen dat} -> IO () @-}
printArray :: Arr String -> Int -> Int -> IO ()
printArray dat i j = loop i
  where
    loop k
      | k + 1 <= j = get dat k >>= putStr >> loop (k + 1)
      | otherwise = return ()
