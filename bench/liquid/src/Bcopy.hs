module Bcopy (bcopy) where

import Arr

bcopyAux :: Arr a -> Arr a -> Int -> Int -> IO ()
bcopyAux src des i m
  | m <= i = return ()
  | otherwise = do
      n <- get src i
      set des i n
      bcopyAux src des (i + 1) m

{-@ bcopy :: src:Arr a -> {des:Arr a | alen src <= alen des} -> IO () @-}
bcopy :: Arr a -> Arr a -> IO ()
bcopy src des = bcopyAux src des 0 (size src)
