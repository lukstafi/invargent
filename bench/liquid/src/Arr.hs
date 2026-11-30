-- | The array primitives of the InvarGenT examples, with the preconditions
-- their `external` declarations give:
--
-- > array_make   : ∀n, a [0≤n]. Num n → a → Array (a, n)
-- > array_get    : ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Num k → a
-- > array_set    : ∀n, k, a [0≤k ∧ k+1≤n]. Array (a, n) → Num k → a → ()
-- > array_length : ∀n, a [0≤n]. Array (a, n) → Num n
--
-- Like those declarations, these specifications are the library, not
-- annotations of the ports.
module Arr (Arr, make, get, set, size) where

import qualified Data.Vector.Mutable as M

newtype Arr a = Arr (M.IOVector a)

{-@ measure alen :: Arr a -> Int @-}
{-@ invariant {v:Arr a | 0 <= alen v} @-}

{-@ assume make :: n:Nat -> a -> IO ({v:Arr a | alen v = n}) @-}
make :: Int -> a -> IO (Arr a)
make n x = Arr <$> M.replicate n x

{-@ assume get :: x:Arr a -> {k:Nat | k < alen x} -> IO a @-}
get :: Arr a -> Int -> IO a
get (Arr v) = M.read v

{-@ assume set :: x:Arr a -> {k:Nat | k < alen x} -> a -> IO () @-}
set :: Arr a -> Int -> a -> IO ()
set (Arr v) = M.write v

{-@ assume size :: x:Arr a -> {n:Nat | n = alen x} @-}
size :: Arr a -> Int
size (Arr v) = M.length v
