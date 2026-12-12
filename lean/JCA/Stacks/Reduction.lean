import JCA.Stacks.Advance
import JCA.Stacks.Forward

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

theorem trace_run (initial : Config Q A) {x y} (path : Counter.Run (compile c M) x y)
    (before : Trace c M initial x) : Trace c M initial y := by
  induction path with
  | refl => exact before
  | cons step _ ih => exact ih (trace_step c M initial step before)

/-- Every reachable boundary has scratch register zero and contains
    two actual stacks reachable at the corresponding source state. -/
theorem boundary (x : Config Q A) {q a b t}
    (path : Counter.Run (compile c M) (encode c M x) ⟨.main q,a,b,t⟩) :
    t = 0 ∧ ∃ xs ys, Run M x ⟨q,xs,ys⟩ ∧ c.pack xs = a ∧ c.pack ys = b :=
  trace_run c M x path ((trace_encode c M x x).mpr (.refl _))

theorem backward {x y : Config Q A}
    (path : Counter.Run (compile c M) (encode c M x) (encode c M y)) : Run M x y :=
  (trace_encode c M x y).mp (trace_run c M x path ((trace_encode c M x x).mpr (.refl _)))

/-- Exact configuration reachability for arbitrary nondeterministic
    two-stack programs reduces to three-counter reachability. -/
theorem reduction (x y : Config Q A) :
    Counter.Run (compile c M) (encode c M x) (encode c M y) ↔ Run M x y :=
  ⟨backward c M,forward c M⟩

/-- An enumeration of the letters suffices to construct the radix.
    Both the source and the target configurations may be nonempty. -/
theorem ofCover [DecidableEq A] (letters : Binary.Cover A) (x y : Config Q A) :
    let k := Codec.ofCover letters
    Counter.Run (compile k M) (encode k M x) (encode k M y) ↔ Run M x y :=
  reduction _ _ _ _

end JCA.Stacks
