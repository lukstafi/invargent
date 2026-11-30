module Tower (play) where

import Arr

-- The example's string printing has no precondition.
printS :: String -> IO ()
printS = putStr

-- The disks of move occupy source[s .. s+n-1]: s + n <= sz.
{-@ qualif SumLe(v:int, x:int, y:int) { v + x <= y } @-}

{-@ play :: {sz:Int | 1 <= sz} -> IO () @-}
play :: Int -> IO ()
play sz = do
  leftPost <- make sz (0 :: Int)
  middlePost <- make sz 0
  rightPost <- make sz 0
  let initialize post = initRec 0
        where
          initRec i
            | i + 1 <= sz - 1 = set post i (i + 1) >> initRec (i + 1)
            | otherwise = return ()
      showpiece n = rRec 1 >> r2Rec (n + 1)
        where
          rRec i
            | i + 2 <= n = printS " " >> rRec (i + 1)
            | otherwise = return ()
          r2Rec j
            | j + 1 <= sz = printS "#" >> r2Rec (j + 1)
            | otherwise = return ()
      showposts () = showRec 0 >> printS "\n"
        where
          showRec i
            | i + 1 <= sz - 1 = do
                get leftPost i >>= showpiece
                printS " "
                get middlePost i >>= showpiece
                printS " "
                get rightPost i >>= showpiece
                printS "\n"
                showRec (i + 1)
            | otherwise = return ()
      move n source s post p post' p'
        | n <= 1 = do
            get source s >>= set post (p - 1)
            set source s 0
            showposts ()
        | otherwise = do
            move (n - 1) source s post' p' post p
            get source (s + n - 1) >>= set post (p - 1)
            set source (s + n - 1) 0
            showposts ()
            move (n - 1) post' ((p' - n) + 1) post (p - 1) source (s + n)
  initialize leftPost
  showposts ()
  move sz leftPost 0 rightPost sz middlePost sz
