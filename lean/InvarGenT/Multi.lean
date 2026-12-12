import InvarGenT.Multi.Solve
import InvarGenT.Multi.Single
import InvarGenT.Multi.Best
import InvarGenT.Multi.Stages
import InvarGenT.Multi.Tight
import InvarGenT.Multi.SAT
import InvarGenT.Multi.Switches
import InvarGenT.Multi.PrefixSolve
import InvarGenT.Multi.DirectExamples
import InvarGenT.Multi.StageExamples
import InvarGenT.Multi.CheckerExamples
import InvarGenT.Multi.Replay

/-!
# Simultaneous scoped witnesses for lattice indices

Start with `InvarGenT.Lattice.Multi.Task.solve_iff` for the decision
procedure and `Task.solve_certified` for replay. `Double.tight` gives
sharp bounds on the size of failure certificates. `Prefixes.optimal`
shows how the solver can exploit shared subterms on nested scopes.
See `Multi/README.md` for the proof guide and runnable examples.
-/
