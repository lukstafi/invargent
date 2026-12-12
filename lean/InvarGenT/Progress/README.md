# Progress for the annotated core

[What a typing guarantees](../../../doc/icfp27/sec-types.tex) asks what happens when a match has no applicable arm. Try [bands.gadt](bands.gadt). A constructor hides an integer `n ≤ 0`. Two guards split the cases at −2.

| Guards | Result on −3 | All legal inputs covered? |
| --- | --- | --- |
| `−2 ≤ n`, `n + 1 ≤ −2` | false | yes |
| `−2 ≤ n`, `n + 2 ≤ −2` | match failure | no |

Both programs pass InvarGenT. OCaml issues the same partial-match warning for both. The Lean checker distinguishes them. [Envelope.exact](BandsRun.lean) proves that its answer agrees with execution for **every** pair of integer constants in these guards. For `t ≤ n` and `n + b ≤ t`, the precise condition is **b ≤ max(1, t)**. Above that bound, [Envelope.missing](BandsSafety.lean) gives the failing input `min(0, t − 1)` and a reachable gap in the original semantics. The hidden bound matters when the first row is dead.

## Run the controls

From the repository root, with the pinned Lean toolchain and Std installed, run

```sh
cd lean
lake build InvarGenT.Progress
lake env lean --stdin <<'LEAN'
import InvarGenT.Progress
open InvarGenT InvarGenT.Progress InvarGenT.Indexed

#eval [1,2].map fun b => Screen.accepts (Envelope.job (-2) b) Linear.solve 0
#eval [1,2].map fun b => Automatic.bands (-2) b (-3)
#eval Envelope.diagnostic (-2) 2
#eval Automatic.preview (Decision.test 0 Sign.key) Linear.piecewise 0 7
#eval Automatic.preview (Missing.test Append.signature) Linear.solve 0 3
#eval Automatic.preview (Missing.test [Append.nil]) Linear.solve 0 3
#eval [7,8].map fun d => Lists.evaluate d [3,-1] [8]
#eval Tower.observe 20
LEAN
```

The first lines give `[true, false]`, then a boolean false and an unmatched call. The diagnostic generates −3 and replays the failing match. The three previews give a covered return of zero, an uncovered match, then refusal to execute. Append cuts off at depth seven and returns `[3, -1, 8]` at depth eight. The last example observes one block after twenty trips around a cyclic value.

Run `python3 lean/InvarGenT/Progress/replay.py` from the repository root with the project's OCaml build dependencies, Z3, `ocamlc` and `ocamlopt`. The script builds InvarGenT in a temporary directory and runs ten controls. It checks compiler diagnostics and the resulting programs separately. These comparisons do not constitute a proof about the OCaml front end.

## What the machine proves

[Machine.run](Run.lean) evaluates the original [Expr](../Typing.lean) on an immutable [heap](../Heap.lean). Arguments, fields, comparisons and arms run from left to right. A failed guard skips that arm. The first passing arm commits to its body. Fuel bounds evaluation depth, so siblings reuse the same budget. Arithmetic uses mathematical integers. `assertEq` evaluates both expressions for a type assertion. It performs no runtime equality test. An attached test must return a boolean, which may be false.

[Machine.run_sound](Sound.lean) gives evidence for every outcome of a well-typed expression in either typing mode. [Machine.checked_load](Program.lean) does the same for a checked sequence of definitions and tests in ordinary mode.

* A result has an [Eval](../Evaluation.lean) derivation. A completed load has a [Loaded](../Loading.lean) derivation and models the final typing environment.
* A cutoff at depth d witnesses d consecutive [Visit](../Safety.lean) steps. One cutoff alone says nothing about divergence.
* A missing match witnesses an [exposed gap](Evidence.lean). A let pattern fails, or every matching arm has a false comparison. The proof never asks for the values of comparisons after a failed one.
* A shape fault, a reached rejection, a failed inequality assertion or an unavailable primitive call is impossible under the hypotheses below.

[Machine.classification](Behavior.lean) removes the fuel parameter. The loader eventually stabilizes on a typed environment or a match failure, or [one definition or test](RunningLoad.lean) gives an [infinite chain](Infinite.lean) of visits. Every expression on that chain exhausts every finite depth budget. Visits overapproximate execution order. The ordered interpreter supplies the evidence of nontermination. [Loop.difference](Loop.lean) shows why order matters. With two wildcard arms, the second returns zero in the relational semantics while the interpreter keeps calling the first.

The checker must be reliable and the inferred invariant accurate. [Machine.checked_progress](Checked.lean) obtains accuracy from sound invariant rounds. The initial environment and supplied primitives must realize their declared types. Calls must preserve their contracts **and return a result on every legal input**. [Machine.Storage](Machine.lean) requires distinct supported constructor identities, closed function bodies and correct allocation. [Scope](Scope.lean) checks the program against these identities and the recursive allocation syntax. The proofs do not model mutable state, timeouts inside primitives, stack exhaustion or native overflow. See the separate [native development](../Native/README.md) for machine integers.

## Allocation and its boundary

A path in [Address](Heap.lean) selects fields and captured variables. [Table.walk](Cycles.lean) consumes one edge for each path component, even on a back edge. A finite table of constructor and closure identities suffices for these possibly infinite unfoldings. [Inventory.numbering](Number.lean) uses classical choice for arbitrary semantic declarations. [complete_program](Complete.lean) constructs a heap for a closed program without primitives and rules out missing matches when given static coverage. It requires registration of the constructor inventory and structural recursive bindings.

[build_iff](Allocation.lean) characterizes exactly the recursive right-hand sides supported by [Build](../Recursion.lean) among those passing `RecValue`. Variables, literals, constructors with structural fields and closures are structural. The existing value restriction also admits local bindings. Two controls separate these cases.

* [tower.gadt](tower.gadt) defines `root = Step root`. [Tower](Tower.lean) allocates one address at every integer index. Peeling any finite number d of steps binds that same address at index n − d. The nested pattern is exhaustive for the one-constructor signature.
* [alias.gadt](alias.gadt) hides `x = x` behind `let y = x in y`. [Alias.accepted](Alias.lean) checks a closed client with the ideal interpreted checker. Every match is exhaustive, yet no relational evaluation or visit can leave the recursive binding. No address can represent both integer zero and integer one. [Alias.force](Alias.lean) shows what would happen if the Lean interpreter entered the body using an arbitrary address. Its two assertions cannot both succeed.

In the replay, InvarGenT rejects the bare self reference. It emits `val x : ∀n. Integer n` for the hidden alias with `-no_verif`. Both OCaml compilers reject that recursive right-hand side, and the default export check catches it. The numeric assertions are erased on export. The replay also checks a valid shadowing let and the productive cycle. The structural restriction is exact for the current Build relation and conservative relative to OCaml.

## Coverage and executable checking

[Matrix.exact_coverage](Matrix.lean) compares finite observations with real heap inputs. Every row sees the same hidden constructor choices. Pattern depth must suffice, and the pattern's bindings must determine the numeric guards. With real field inhabitants at the observation frontier, each uncovered observation gives a real input blocked in every captured environment. [Matrix.unguarded](Depth.lean) computes the needed depth for nested unguarded patterns. Using an accurate invariant instead of real inhabitance still suffices for soundness. [Coverage.exhaustive](Total.lean) lifts this check to every reachable expression.

[Screen.accepts](Job.lean) combines the [indexed typing checker](../Indexed/Link.lean), constructor [registration](Declared.lean) and [coverage](Traverse.lean). For each positive constructor row, [Cases.check](Screen.lean) can inspect every declaration of its family. An explicit rejection alone cannot constrain the argument type. A [guard that reads a bound integer](Reads.lean) can justify restricting the input to integers. [Symbolic](Symbolic.lean) reconstructs terms from erased guards, ignoring reference annotations. [Alternatives](Alternatives.lean) expresses coverage as an implication to a disjunction of conjunctions and checks it with the [verified Presburger solver](../Linear/Pipeline.lean).

[Cases.real_iff](Family.lean) gives a converse for the family test when constructor identities are recognized, formulas lie in the supported fragment, the field bounds are accurate and sufficient for inhabitance, and guards use pattern-local arithmetic. In general, unsupported guards, dead fields or an unknown solver answer can make the screen conservative. [Screen.progress](Job.lean) guarantees that passing jobs with a trusted solver return a value at every promised type or run forever. One table serves every well-typed input environment.

[Cases.verdict](Samples.lean) asks the solver for a [countermodel](Counter.lean) when the family test fails. A diagnostic reruns the guard translation for every row that could match. If all these rows translate and the constructor fields are integers, it builds a typed missed input. [Cases.witnessed](Samples.lean) proves that every closure with this matrix rejects that input at the [computed comparison depth](Replay.lean) and above. Other warnings can return `unknown`. For the opening example, [Envelope.gap_iff](FindGap.lean) proves that the diagnostic always produces a failing call when a hole exists.

[Automatic.inspect](Execute.lean) executes closed jobs and reports the coverage check as a boolean. It needs no custom table. [Automatic.numbered](Automatic.lean) proves that field counts and [erased function syntax](CompareCode.lean) suffice for signatures where field counts distinguish constructors. The executable [distinct](Keys.lean) check enforces this restriction. A failed registration or typing check, a nonempty globals list or an ambiguous table returns `none`. [Automatic.report](Execute.lean) certifies every other result at every depth. An unmatched outcome implies the coverage bit is false.

## Further controls

* [Missing.separates](Missing.lean) applies a Nil-only function to a singleton list. Removing Cons from the signature fools coverage alone. Registration catches the omission.
* [Lists.total](Append.lean) executes the checked, curried append job on arbitrary typed list addresses, allowing shared tails. Its result reuses the right argument as the tail. The [inferred invariant and descending tail index](Spine.lean) exclude cyclic lists. [Lists.exact_result](Append.lean) gives the sharp depth threshold `2 * xs.length + 4` and the exact contents `xs ++ ys`.
* [Decision.selected](Client.lean) identifies the sign package chosen at every input, including zero. Changing the tie breaks the typing check. The [erased client](Chosen.lean) still returns zero at depth seven for every key.
* [Only](Only.lean) models [the single guarded arm](../../../examples/only_guarded_arm.gadt). The default compiler flags its dead branch. With `-allow_dead_code` the exported call raises `Match_failure`. The two live guards in the table above need no special option.
