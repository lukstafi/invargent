import JCA.Stacks.Layout

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

def entry (i : Fin M.length) : Counter.Edge (Control c M) :=
  let e := M.get i
  Orient.wire e.side (.main e.src) (.inside i (e.op.start c)) e.op.guard .stay .zero

def leave (i : Fin M.length) : Counter.Edge (Control c M) :=
  let e := M.get i
  Orient.wire e.side (.inside i (e.op.stop c)) (.main e.tgt) .stay .stay .zero

def localEdge (i : Fin M.length) (r : Counter.Edge (Block.Phase c.base)) :
    Counter.Edge (Control c M) :=
  Orient.rename (M.get i).side (State.inside i) r

def block (i : Fin M.length) : List (Counter.Edge (Control c M)) :=
  entry c M i :: leave c M i :: ((M.get i).op.rules c).map (localEdge c M i)

/-- Every edge has its own entry, exit and private instruction list.
    A zero test on C separates successive blocks. -/
def compile : List (Counter.Edge (Control c M)) :=
  (List.finRange M.length).flatMap (block c M)

theorem generated (e : Counter.Edge (Control c M)) :
    e ∈ compile c M ↔ ∃ i, e = entry c M i ∨ e = leave c M i ∨
      ∃ r ∈ (M.get i).op.rules c, localEdge c M i r = e := by
  simp [compile,block,List.finRange]

end JCA.Stacks
