import InvarGenT
import JCA
import Lean

/- Reject any dependence on proof holes or postulates outside Lean's
   standard logical axioms. Inspect every safe declaration in the project
   modules, including definitions, private helpers and unnamed examples retained by
   Lean. The imported notes are checked transitively through their uses. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut boundary := false
  let mut seen : CollectAxioms.State := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`InvarGenT, `JCA, `Prefix, `DatatypeInvariants].any (·.isPrefixOf mod) then
      for decl in data.constants do
        unless decl.isUnsafe do
          -- Traverse shared dependencies just once, using the same
          -- kernel environment and collector as #print axioms.
          seen := ((CollectAxioms.collect decl.name).run env).run seen |>.2
          for ax in seen.axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{decl.name} depends on {ax}"
          count := count + 1
          if decl.name == `JCA.Designated.Tracks.boundary then boundary := true
  unless boundary do throwError "Missing audited theorem JCA.Designated.Tracks.boundary"
  if count == 0 then throwError "No declarations found"
  logInfo m!"Checked axiom dependencies of {count} declarations"
