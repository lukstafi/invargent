-- | Other primitives of the examples, with their `external` declarations'
-- (lack of) preconditions. Like those, they are the library, not annotations.
module Ext (div2, div4, fdiv, ffor, runtimeFailure, stringMake, twoPi) where

-- > external let div : Float → Float → Float
{-@ ignore fdiv @-}
{-@ assume fdiv :: Double -> Double -> Double @-}
fdiv :: Double -> Double -> Double
fdiv = (/)

-- > external let string_make : Int → String → String
stringMake :: Int -> Char -> String
stringMake n c = replicate (max 0 n) c

-- > runtime_failure: a failure at run time, not a claim of unreachability
-- > (LiquidHaskell's `error` requires the latter).
{-@ ignore runtimeFailure @-}
{-@ assume runtimeFailure :: String -> a @-}
runtimeFailure :: String -> a
runtimeFailure = error

-- > external let div2 : ∀n. Num (2 n) → Num n
-- > external let div4 : ∀n. Num (4 n) → Num n
-- The examples divide exactly, over the rationals. Over Int, assuming
-- 2 v = x would make every odd argument a contradiction, and the checks under
-- it vacuous, so these state what `div` does: floor division.
{-@ assume div2 :: x:Int -> {v:Int | 2 * v <= x && x < 2 * v + 2} @-}
div2 :: Int -> Int
div2 x = x `div` 2

{-@ assume div4 :: x:Int -> {v:Int | 4 * v <= x && x < 4 * v + 4} @-}
div4 :: Int -> Int
div4 x = x `div` 4

-- > external ffor : ∀k, n. Num k → Num n → (Bounded (k, n) → ()) → ()
-- > datacons Index : ∀i, k, n[n ≤ i ∧ i ≤ k]. Num i ⟶ Bounded (n, k)
{-@ ignore ffor @-}
{-@ assume ffor :: lo:Int -> hi:Int -> ({j:Int | lo <= j && j <= hi} -> IO ()) -> IO () @-}
ffor :: Int -> Int -> (Int -> IO ()) -> IO ()
ffor lo hi f = mapM_ f [lo .. hi]

-- > external let two_pi : Float
twoPi :: Double
twoPi = 8 * atan 1
