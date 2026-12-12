import JCA.Repeated.Position
import JCA.Repeated.Languages
import JCA.Repeated.Pinned
import JCA.Repeated.Samples
import JCA.Repeated.Checks
import JCA.Repeated.Parity

/-! One implication and one required example, Rounds 35 and 36.

* `JCA.Repeated.Universal.one` fixes the entire prefix, premise
  and sample for all two-counter programs and configurations.
* `JCA.Repeated.TapeMachine.language` gives an injective, linear-size
  conclusion for each language recognized by a Turing machine.
* `JCA.Repeated.TapeMachine.undecidable` rules out Turing deciders
  on binary program descriptions under the reduction.
* `JCA.Repeated.Universal.solvers` compares unbounded search with
  the bounded solver after the repeated blank has been split.
-/
