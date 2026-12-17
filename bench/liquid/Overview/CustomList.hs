module Overview.CustomList (List(..), check) where

data List a = LNil | LCons a (List a)

{-@ measure count @-}
count :: List a -> Int
count LNil = 0
count (LCons _ xs) = 1 + count xs

{-@ flattenPairs :: xs:List (a,a) -> {v:List a | count v = 2 * count xs} @-}
flattenPairs :: List (a,a) -> List a
flattenPairs LNil = LNil
flattenPairs (LCons (x,y) xs) = LCons x (LCons y (flattenPairs xs))

check :: List (a,a) -> List a
check xs
  | count ys == 2 * count xs = ys
  | otherwise = error "wrong length"
  where
    ys = flattenPairs xs
