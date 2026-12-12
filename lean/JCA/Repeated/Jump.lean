import JCA.Repeated.Tape

namespace JCA.Repeated.Interpreter
open Stacks CM2

variable {M : Code} {p : Nat} {i : Op}

theorem at_pc (h : M[p]? = some i) :
    M.drop p = i :: M.drop (p+1) ∧ M.take (p+1) = M.take p ++ [i] := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨List.drop_eq_getElem_cons lt,(List.take_append_getElem lt).symm⟩

theorem reversed (xs : Tape) : xs.getLast?.toList ++ xs.dropLast.reverse = xs.reverse := by
  simpa using restored xs.reverse

theorem fall (h : M[p]? = some i) (x y : Nat) :
    Goes (node .pass (glyph i :: (tape (M.take p)).reverse)
      (ticks (dest i) ++ .sep :: tape (M.drop (p+1))) x y 0)
      (position M ⟨p+1,x,y⟩) := by
  have a := pass (glyph i :: (tape (M.take p)).reverse) (tape (M.drop (p+1))) x y 0 (dest i)
  refine a.trans (single ?_)
  simp [position,(at_pc h).2,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
    ticks,tape,word]

theorem jump (h : M[p]? = some i) (x y : Nat) :
    Goes (node .count (glyph i :: (tape (M.take p)).reverse)
      (ticks (dest i) ++ .sep :: tape (M.drop (p+1))) x y 0)
      (position M ⟨dest i,x,y⟩) := by
  have a := count (glyph i :: (tape (M.take p)).reverse) (tape (M.drop (p+1))) x y 0 (dest i)
  apply a.trans
  apply (rewind _ _ _ _ _).trans
  have full : M.take p ++ i :: M.drop (p+1) = M := by
    rw [← (at_pc h).1,List.take_append_drop]
  have eq : tape M = tape (M.take p) ++ glyph i :: (ticks (dest i) ++ .sep :: tape (M.drop (p+1))) := by
    simpa [tape,word] using congrArg tape full.symm
  simpa only [input,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.cons_append,List.reverse_nil,List.nil_append,
    List.append_assoc,List.singleton_append,Nat.zero_add,eq] using locate M ⟨dest i,x,y⟩

theorem simulation {v w : Point} (h : Step M v w) :
    Goes (E.step (position M v)) (position M w) := by
  cases h with
  | @incL p x y atp =>
    simpa [position,(at_pc atp).1,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using fall atp (x+1) y
  | @incR p x y atp =>
    simpa [position,(at_pc atp).1,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using fall atp x (y+1)
  | @decL p x y q atp =>
    have run := jump atp x y
    unfold position at *
    dsimp only
    rw [(at_pc atp).1]
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using run
  | @decR p x y q atp =>
    have run := jump atp x y
    unfold position at *
    dsimp only
    rw [(at_pc atp).1]
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using run
  | @zeroL p y q atp =>
    simpa [position,(at_pc atp).1,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using fall atp 0 y
  | @zeroR p x q atp =>
    simpa [position,(at_pc atp).1,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,
      ticks,tape,word,glyph,dest,move] using fall atp x 0

end JCA.Repeated.Interpreter
