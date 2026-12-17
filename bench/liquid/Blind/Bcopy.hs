module Blind.Bcopy (bcopy) where

import Arr

{-@ bcopy :: x:Arr a -> {y:Arr a | alen x <= alen y} -> IO () @-}
bcopy :: Arr a -> Arr a -> IO ()
bcopy x y = go 0
  where
    go i
      | i >= size x = pure ()
      | otherwise = do
          get x i >>= set y i
          go (i+1)
