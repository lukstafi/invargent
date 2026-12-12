import InvarGenT.Multi.Controls
import InvarGenT.Multi.ForcedJoin

/- Small closed data exchange for the OCaml regression. The reader
   accepts only the seven generator letters, 0, 1, & and |. -/
namespace InvarGenT.Lattice.Multi.Coupled

def word : Tree schema → String
  | .top => "1"
  | .bot => "0"
  | .gen i => Controls.labels i
  | .name _ => "?"
  | .meet x y => "&" ++ word x ++ word y
  | .join x y => "|" ++ word x ++ word y

def emit (result : Option (Terms schema)) : IO Unit := do
  match result with
  | none => throw (IO.userError "Missing coupled solution")
  | some t =>
    IO.println (word (t 0))
    IO.println (word (t 1))

def replay : IO Unit := do
  emit (joint.projected .finiteJoins .low)
  emit (joint.projected .finiteJoins .high)
  emit (forced.solve .finiteJoins)

end InvarGenT.Lattice.Multi.Coupled
