import InvarGenT.Multi.Solve
import InvarGenT.Multi.Distinguish
import InvarGenT.Multi.Single
import InvarGenT.Multi.Linear
import InvarGenT.Multi.Tight
import InvarGenT.Multi.SAT
import InvarGenT.Multi.Stages
import InvarGenT.Multi.Switches
import InvarGenT.Multi.DirectExamples
import InvarGenT.Multi.StageExamples
import InvarGenT.Multi.CheckerExamples
import InvarGenT.Multi.Replay
import InvarGenT.Multi.Envelope
import InvarGenT.Multi.Best
import InvarGenT.Multi.ForcedJoin
import InvarGenT.Multi.JoinDepth
import InvarGenT.Multi.Prefixes
import InvarGenT.Multi.PrefixBounds
import InvarGenT.Multi.SingleUse
import InvarGenT.Multi.Trim
import InvarGenT.Multi.PrefixSolve

/-!
# Simultaneous scoped witnesses for lattice indices

Start with `InvarGenT.Lattice.Multi.Task.solve_iff` for the decision
procedure and `Task.solve_certified` for replay. `Double.tight` gives
sharp bounds on the size of failure certificates. See the proof guide
in `Multi/README.md` for the other results and runnable examples.
-/
