module Overview.FlattenPairs (check) where

{-@ qualif Twice(v:[a], xs:[b]) { len v = 2 * len xs } @-}
flattenPairs :: [(a,a)] -> [a]
flattenPairs [] = []
flattenPairs ((x,y):xs) = x : y : flattenPairs xs

-- Keep the goal out of the specifications LiquidHaskell mines for qualifiers.
check :: [(a,a)] -> [a]
check xs
  | length ys == 2 * length xs = ys
  | otherwise = error "wrong length"
  where
    ys = flattenPairs xs
