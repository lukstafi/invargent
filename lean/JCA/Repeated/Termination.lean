import JCA.Repeated.Jump
import JCA.Repeated.StackRead

namespace JCA.Repeated.Interpreter
open Stacks CM2

theorem erase (l : Tape) (x y : Nat) : E.Runs (node .clear l [] x y 0) := by
  induction l with
  | cons c l ih =>
    apply Engine.Runs.more
    simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored] using ih
  | nil =>
    induction x with
    | succ x ih =>
      apply Engine.Runs.more
      simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,ticks] using ih
    | zero =>
      induction y with
      | succ y ih =>
        apply Engine.Runs.more
        simpa [Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,ticks] using ih
      | zero => exact .more .done

theorem finished {M : Code} {v : Point} (h : M[v.state]? = none) : E.Runs (position M v) := by
  apply Engine.Runs.more
  have empty : M.drop v.state = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)
  simpa [position,empty,Engine.step,E,node,extend,dispatch,heads,tails,Five.map,restored,reversed,tape]
    using erase (tape (M.take v.state)).reverse v.left v.right

theorem accepts {M : Code} {v : Point} (ok : Terminates M v) : E.Runs (input M v) := by
  apply (locate M v).accept
  obtain ⟨w,path,last⟩ := ok
  induction path with
  | same => exact finished last
  | more h _ ih => exact .more ((simulation h).accept (ih last))

theorem halts {M : Code} {v : Point} {n : Nat}
    (h : iter n (position M v) = E.stop) : Terminates M v := by
  induction n generalizing v with
  | zero =>
    have no : PC.fetch = PC.stop := congrArg Frame.pc h
    contradiction
  | succ n ih =>
    rcases active M v with out | ⟨w,go⟩
    · exact ⟨v,.same _,out⟩
    · obtain ⟨u,path,last⟩ := ih ((simulation go).retain (n := n) h)
      exact ⟨u,.more go path,last⟩

theorem simulates (M : Code) (v : Point) : E.Runs (input M v) ↔ Terminates M v := by
  refine ⟨?_,accepts⟩
  intro run
  obtain ⟨n,ok⟩ := finite run
  exact halts ((locate M v).retain ok)

/-- A fixed finite diagram with a varying input tree. The tree contains
    the CM2 program itself, as well as its initial configuration. -/
theorem fixed_shift (M : Code) (v : Point) :
    E.diagram.Shift (visible (input M v)) ↔ Terminates M v :=
  (E.shift _).trans (simulates M v)

end JCA.Repeated.Interpreter
