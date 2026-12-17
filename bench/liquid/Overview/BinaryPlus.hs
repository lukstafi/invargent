module Overview.BinaryPlus (Binary(..), Carry(..), check) where

data Binary = Zero | PZero Binary | POne Binary
data Carry = CZero | COne

{-@ measure value @-}
value :: Binary -> Int
value Zero = 0
value (PZero b) = 2 * value b
value (POne b) = 2 * value b + 1

{-@ measure bit @-}
bit :: Carry -> Int
bit CZero = 0
bit COne = 1

{-@ plus :: c:Carry -> a:Binary -> b:Binary -> {v:Binary | value v = bit c + value a + value b} @-}
plus :: Carry -> Binary -> Binary -> Binary
plus CZero Zero b = b
plus CZero a Zero = a
plus CZero (PZero a) (PZero b) = PZero (plus CZero a b)
plus CZero (PZero a) (POne b)  = POne  (plus CZero a b)
plus CZero (POne a)  (PZero b) = POne  (plus CZero a b)
plus CZero (POne a)  (POne b)  = PZero (plus COne a b)
plus COne Zero Zero = POne Zero
plus COne Zero (PZero b) = POne b
plus COne Zero (POne b) = PZero (plus COne Zero b)
plus COne (PZero a) Zero = POne a
plus COne (POne a) Zero = PZero (plus COne a Zero)
plus COne (PZero a) (PZero b) = POne  (plus CZero a b)
plus COne (PZero a) (POne b)  = PZero (plus COne a b)
plus COne (POne a)  (PZero b) = PZero (plus COne a b)
plus COne (POne a)  (POne b)  = POne  (plus COne a b)

check :: Carry -> Binary -> Binary -> Binary
check c a b
  | value s == bit c + value a + value b = s
  | otherwise = error "wrong sum"
  where
    s = plus c a b
