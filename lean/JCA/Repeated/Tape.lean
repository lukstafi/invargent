import JCA.Repeated.Interpreter

namespace JCA.Repeated.Interpreter
open Stacks CM2

def glyph : Op → Symbol
  | .incL => .il
  | .incR => .ir
  | .decL _ => .dl
  | .decR _ => .dr

def dest : Op → Nat
  | .decL p | .decR p => p
  | _ => 0

def word (i : Op) := glyph i :: ticks (dest i) ++ [.sep]
def tape (M : Code) := M.flatMap word

variable (l r : Tape) (x y k : Nat)

theorem pass (n : Nat) :
    Goes (node .pass l (ticks n ++ .sep :: r) x y k)
      (node .seek (.sep :: (ticks n).reverse ++ l) r x y k) := by
  induction n generalizing l with
  | zero =>
    apply single
    simp [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,move,ticks,restored]
  | succ n ih =>
    apply Goes.step
    have h := ih (.tick :: l)
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,move,ticks,restored] using h

theorem count (n : Nat) :
    Goes (node .count l (ticks n ++ .sep :: r) x y k)
      (node .rewind (.sep :: (ticks n).reverse ++ l) r x y (k+n)) := by
  induction n generalizing l k with
  | zero =>
    apply single
    simp [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,move,ticks,restored]
  | succ n ih =>
    apply Goes.step
    have h := ih (.tick :: l) (k+1)
    rw [show k+1+n=k+(n+1) by omega] at h
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,move,ticks,restored] using h

theorem rewind :
    Goes (node .rewind l r x y k) (node .seek [] (l.reverse ++ r) x y k) := by
  induction l generalizing r with
  | nil =>
    apply single
    simp [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored]
  | cons a l ih =>
    apply Goes.step
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored] using ih (a :: r)

def position (M : Code) (x : Point) :=
  node .fetch (tape (M.take x.state)).reverse (tape (M.drop x.state)) x.left x.right 0

def input (M : Code) (x : Point) := node .seek [] (tape M) x.left x.right x.state

theorem seek (M : Code) :
    Goes (node .seek l (tape M) x y k)
      (node .fetch ((tape (M.take k)).reverse ++ l) (tape (M.drop k)) x y 0) := by
  induction k generalizing M l with
  | zero =>
    apply single
    simp [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,ticks,tape]
  | succ k ih =>
    cases M with
    | nil =>
      apply Goes.step
      simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,ticks,tape] using ih l []
    | cons i rest =>
      apply Goes.step
      have p := pass (glyph i :: l) (tape rest) x y k (dest i)
      have h := p.trans (ih (.sep :: (ticks (dest i)).reverse ++ glyph i :: l) rest)
      simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,ticks,tape,word,
        List.take_succ_cons,List.drop_succ_cons,move] using h

theorem locate (M : Code) (v : Point) : Goes (input M v) (position M v) := by
  simpa [input,position] using seek [] v.left v.right v.state M

end JCA.Repeated.Interpreter
