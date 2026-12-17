module Overview.AvlTree (Avl(..), singleton, add, mem, remove) where

data Avl a = Empty | Node (Avl a) a (Avl a) Int

{-@ data Avl a = Empty
               | Node { l :: Avl a, key :: a
                      , r :: {v:Avl a | height v <= height l + 2 && height l <= height v + 2}
                      , h :: {v:Int | 0 < v && v = 1 + (if height l <= height r then height r else height l)} }
  @-}

{-@ measure height @-}
{-@ height :: Avl a -> Nat @-}
height :: Avl a -> Int
height Empty = 0
height (Node _ _ _ h) = h

{-@ create :: l:Avl a -> a -> r:{v:Avl a | height v <= height l + 2 && height l <= height v + 2} -> {t:Avl a | height t = 1 + (if height l <= height r then height r else height l)} @-}
create :: Avl a -> a -> Avl a -> Avl a
create l x r
  | height l <= height r = Node l x r (height r + 1)
  | otherwise = Node l x r (height l + 1)

singleton :: a -> Avl a
singleton x = Node Empty x Empty 1

{-@ rotr :: l:Avl a -> a -> {r:Avl a | height l = height r + 3} -> {t:Avl a | height l <= height t && height t <= height l + 1} @-}
rotr :: Avl a -> a -> Avl a -> Avl a
rotr Empty _ _ = error "empty left child"
rotr (Node ll y lr _) x r
  | height lr <= height ll = create ll y (create lr x r)
  | otherwise = case lr of
      Empty -> error "empty inside child"
      Node a z b _ -> create (create ll y a) z (create b x r)

{-@ rotl :: l:Avl a -> a -> r:{v:Avl a | height v = height l + 3} -> {t:Avl a | height r <= height t && height t <= height r + 1} @-}
rotl :: Avl a -> a -> Avl a -> Avl a
rotl _ _ Empty = error "empty right child"
rotl l x (Node rl y rr _)
  | height rl <= height rr = create (create l x rl) y rr
  | otherwise = case rl of
      Empty -> error "empty inside child"
      Node a z b _ -> create (create l x a) z (create b y rr)

{-@ add :: Ord a => a -> s:Avl a -> {t:Avl a | height s <= height t && height t <= height s + 1} @-}
add :: Ord a => a -> Avl a -> Avl a
add x Empty = Node Empty x Empty 1
add x (Node l y r h) = case compare x y of
  EQ -> Node l x r h
  LT -> let a = add x l
        in if height a <= height r + 2 then create a y r else rotr a y r
  GT -> let b = add x r
        in if height b <= height l + 2 then create l y b else rotl l y b

mem :: Ord a => a -> Avl a -> Bool
mem _ Empty = False
mem x (Node l y r _) = case compare x y of
  EQ -> True
  LT -> mem x l
  GT -> mem x r

{-@ minBinding :: {s:Avl a | 0 < height s} -> a @-}
minBinding :: Avl a -> a
minBinding Empty = error "empty minimum"
minBinding (Node Empty x _ _) = x
minBinding (Node l _ _ _) = minBinding l

{-@ removeMin :: s:{v:Avl a | 0 < height v} -> {t:Avl a | height t <= height s && height s <= height t + 1} @-}
removeMin :: Avl a -> Avl a
removeMin Empty = error "empty minimum"
removeMin (Node Empty _ r _) = r
removeMin (Node l x r _) =
  let a = removeMin l
  in if height r <= height a + 2 then create a x r else rotl a x r

{-@ merge :: l:Avl a -> r:{v:Avl a | height v <= height l + 2 && height l <= height v + 2} -> {t:Avl a | height l <= height t && height r <= height t && height t <= 1 + (if height l <= height r then height r else height l)} @-}
merge :: Avl a -> Avl a -> Avl a
merge Empty r = r
merge l Empty = l
merge l r =
  let x = minBinding r
      b = removeMin r
  in if height l <= height b + 2 then create l x b else rotr l x b

{-@ remove :: Ord a => a -> s:Avl a -> {t:Avl a | height t <= height s && height s <= height t + 1} @-}
remove :: Ord a => a -> Avl a -> Avl a
remove _ Empty = Empty
remove x (Node l y r _) = case compare x y of
  EQ -> merge l r
  LT -> let a = remove x l
        in if height r <= height a + 2 then create a y r else rotl a y r
  GT -> let b = remove x r
        in if height l <= height b + 2 then create l y b else rotr l y b
