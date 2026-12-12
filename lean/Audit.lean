import InvarGenT
import JCA
import Lean

/- Reject any dependence on proof holes or postulates outside Lean's
   standard logical axioms. Inspect the declarations in the project
   modules, including private helpers and unnamed examples retained by
   Lean. The imported notes are checked transitively through their uses. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`InvarGenT, `JCA, `Prefix, `DatatypeInvariants].any (·.isPrefixOf mod) then
      for decl in data.constants do
        if decl.isTheorem || (decl.isAxiom && !decl.isUnsafe) then
          let axioms ← collectAxioms decl.name
          for ax in axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{decl.name} depends on {ax}"
          count := count + 1
  if count == 0 then throwError "No theorem declarations found"
  logInfo m!"Checked axiom dependencies of {count} declarations"
