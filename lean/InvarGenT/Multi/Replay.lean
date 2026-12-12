import InvarGenT.Multi.Controls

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

def emit (d : Direction) : IO Unit := do
  match joint.search d with
  | none => throw (IO.userError "Missing coupled solution")
  | some f =>
    let t := joint.compact d f
    IO.println (word (t 0))
    IO.println (word (t 1))

def replay : IO Unit := do
  emit .low
  emit .high

end InvarGenT.Lattice.Multi.Coupled
