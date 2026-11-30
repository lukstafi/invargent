-- | The matrix primitives of liquid_matmult, liquid_gauss and liquid_simplex,
-- with the preconditions of their `external` declarations. Like those, they
-- are the library, not annotations.
module Mat (Mat, matrixMake, matrixGet, matrixSet, dim1, dim2) where

import qualified Data.Vector.Mutable as M

data Mat a = Mat Int Int (M.IOVector a)

{-@ measure mrows :: Mat a -> Int @-}
{-@ measure mcols :: Mat a -> Int @-}
{-@ invariant {v:Mat a | 0 <= mrows v && 0 <= mcols v} @-}

{-@ assume matrixMake :: n:Nat -> k:Nat -> a -> IO ({v:Mat a | mrows v = n && mcols v = k}) @-}
matrixMake :: Int -> Int -> a -> IO (Mat a)
matrixMake n k x = Mat n k <$> M.replicate (n * k) x

{-@ assume matrixGet :: m:Mat a -> {i:Nat | i < mrows m} -> {j:Nat | j < mcols m} -> IO a @-}
matrixGet :: Mat a -> Int -> Int -> IO a
matrixGet (Mat _ k v) i j = M.read v (i * k + j)

{-@ assume matrixSet :: m:Mat a -> {i:Nat | i < mrows m} -> {j:Nat | j < mcols m} -> a -> IO () @-}
matrixSet :: Mat a -> Int -> Int -> a -> IO ()
matrixSet (Mat _ k v) i j = M.write v (i * k + j)

{-@ assume dim1 :: m:Mat a -> {n:Nat | n = mrows m} @-}
dim1 :: Mat a -> Int
dim1 (Mat n _ _) = n

{-@ assume dim2 :: m:Mat a -> {k:Nat | k = mcols m} @-}
dim2 :: Mat a -> Int
dim2 (Mat _ k _) = k
