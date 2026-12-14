# Several typings of one returned integer

A function takes runtime arguments and also quantifies over erased keys.
The call passes no key at run time.
If the same call expression checks at every admitted key, the single integer returned by one terminating evaluation satisfies the package postcondition of every admitted key, each with its own private witnesses.
Two independent calls need not return the same integer.

## The shared-result lemma for the current sorts

The referee-pass statement in #360 assumed one numeric sort toggled by `-num_is float`.
Pull request #147 replaced that model with separate integer and rational sorts.
Using `AllRecursiveTypings.Common` ([review 39](../../../jca/agent-collab/thesis-review-39.lean)) as the common statement across reviews 33–41, the core operational proof, and the admission rules, the strongest statement justified by the formal core is [Family.terminating](Returns.lean) (and its observed-block form [Family.every](Returns.lean)):

> Fix a heap `h`, external call relation `calls`, store `δ`, typing environment `Γ`, mode `mode ∈ {.single, .shared}`, invariant `inv`, external interface `ext`, and a package family `f : Family K W` whose public key type `K` embeds injectively into `List Int`, whose payload field has type `Integer r` (`r : Int`), and whose private witness type `W` is arbitrary.
> Assume:
> 1. `accurate : AccurateAt mode inv ext h` (sound datatype invariants on `h`),
> 2. `prims : ContractAt mode inv ext h calls` (every declared external respects its polymorphic interface across all admitted instances),
> 3. `env : Models (HasAt mode inv ext h) δ Γ` (the runtime store models `Γ`),
> 4. `deriv : ∀ k, allowed k → Judgment inv mode false Γ e (f.ty k)` (for every key `k` in `allowed`, the same call expression `e` has a derivation at `f.ty k` in the same `Γ`),
> 5. `sat : ∃ k, allowed k` and `only : f.Exclusive h` (at least one key is admitted, and `f.ctor` is the unique heap constructor producing `f.ty _`), and
> 6. `run : Eval h calls δ e v` (one terminating evaluation of `e` to heap address `v`).
>
> Then there exist `fields` and a unique integer `r : Int` such that `h v = .block f.ctor fields`, `h (fields 0) = .integer r` (so `f.Returns h calls δ e r`), and
>
> $$\operatorname{Common}(\text{allowed}, f.\text{post}, r) \;:\!\equiv\; \forall k.\ \text{allowed}(k) \Rightarrow \exists w : W.\ f.\text{post}(k, r, w).$$

When the block and payload are already observed as `f.Returns h calls δ e r`, [Family.every](Returns.lean) yields `Common allowed f.post r` without `sat` or `only`.
Both theorems are polymorphic in `mode`, so they apply directly at `mode = .single` (the mode the production checker certifies) as well as `mode = .shared`.

### Which coordinates are fixed and how sorts work

The compiler distinguishes three numeric types ([src/Defs.ml](../../../src/Defs.ml#L148-L168), [src/Terms.ml](../../../src/Terms.ml#L44-L45), [src/OCaml.ml](../../../src/OCaml.ml#L153-L154), [README.md](../../../README.md#L115-L119)):

* `Integer n` has sort `Int_sort` ($\mathbb{Z}$) and exports to native OCaml `int`. Literals, arithmetic, and pattern guards operate on `Integer`. Its index `n` is pinned by the native integer at run time (up to signed overflow).
* `Int` is unindexed OCaml `int`.
* `Num x` has sort `Num_sort` ($\mathbb{Q}$) and exports to IEEE binary64 `float` via `external` declarations. An integer polynomial fits a `Num_sort` position (`subsort Int_sort Num_sort = true`), while a rational variable never fits an `Int_sort` position (`subsort Num_sort Int_sort = false`). Runtime `float` values carry rounding and do not uniquely witness arbitrary rationals without external exactness contracts.

In the lemma, native execution pins only the runtime `Integer` arguments and the observed `Integer r` payload.
Erased public coordinates $k \in K$ may mix integer and rational indices freely, and private witnesses $w \in W$ may have any sort.
[Mixed.lean](Mixed.lean) constructs `mixedFamily` for `MixedKey A p q := (Fin p → Int) × (Fin q → A.Q.V)` over any [Rational.Axis](../Rational/Subsort.lean), encoding each rational coordinate via `noncomputable def rep` (`Axis.represented`) with injectivity from `Axis.embed_injective`.
This requires no rational runtime node in [Heap.lean](../Heap.lean).
[scaled_odd_width](Mixed.lean) instantiates `mixedFamily` for [scaled_result_key.gadt](../../../examples/scaled_result_key.gadt) at $i = 1$, $n = 5$: using `A.Q.divide 2 (A.Q.cast 5)` together with `odd_width` and `half_key` from [review 39](../../../jca/agent-collab/thesis-review-39.lean#L89-L93), the rational key $5/2$ is admitted and forces $r = 0$, whereas every integral key $k \in \mathbb{Z}$ with $0 \le 2k \le 5$ still permits $r = 1$.

Fixing a compound argument index differs from fixing each variable inside it.
If an argument has type `Integer (j + m)` and evaluates to $t$, the argument fixes the sum $j + m = t$, while each typing at a new key $k$ may choose a fresh pair $(j, m)$ summing to $t$.
The historical sources [compound_result_key.gadt](../../../jca/agent-collab/compound_result_key.gadt) and [two_result_interval.gadt](../../../jca/agent-collab/two_result_interval.gadt) predate #147 and still write `Num` with `string_of_int`; in the post-#147 language they are read with `Integer` payloads.
By contrast, coordinates appearing in the returned package's public tuple are part of $z$ and must move together ([tied_result_keys.gadt](../../../examples/tied_result_keys.gadt)), while admission-only variables absent from the arrow can be reinstantiated freely at each key ([private_result_key.gadt](../../../examples/private_result_key.gadt)).

### Which keys are admitted

Fix the nonnumeric arrow shape, surrounding free variables, and package interpretation of a recursive call.
Write $x$ for the numeric coordinates of the actual argument types and $z$ for the public numeric coordinates of the returned package.
In [review 38](../../../jca/agent-collab/thesis-review-38.md#fibre), let $D(a), p(a)$ be the inferred scheme's precondition and arrow-coordinate map, and let $E(b), q(b)$ be the written scheme's precondition and coordinate map, with each variable in $a, b$ quantified over its declared sort (`Int` or `Rat`).
The two-scheme admission fibre at $(x, z)$ is

$$A(x, z) = (\exists a.\ D(a) \land p(a) = (x, z)) \;\land\; (\exists b.\ E(b) \land q(b) = (x, z)).$$

In [Returns.lean](Returns.lean), `allowed` is an abstract predicate on keys; to connect the core lemma to a recursive scheme, instantiate `allowed` to the semantic sort-respecting fibre $A(x, -)$ (or to the single-scheme fibre when no separate inferred restriction exists) and verify that each admitted $z$ yields a derivation `Judgment inv mode false Γ e (f.ty z)` by instantiating the scheme with an admission witness of the declared sort.
In the search, `check_key_admission` ([src/Infer.ml](../../../src/Infer.ml#L5034-L5185)) approximates this projection via `align`, `domain`, `same_inputs`, `written_cells`, and `actual_cells` for packages with a single `Integer` payload (`n = integertype`, [src/Infer.ml](../../../src/Infer.ml#L5063)), projecting hidden variables through `NumLogic.project_exists` ([src/Infer.ml](../../../src/Infer.ml#L5078-L5080)).
Because `project_exists` reconstructs hidden witnesses over the rationals ([src/NumLogic.ml](../../../src/NumLogic.ml#L2488-L2493)), that search projection can lose integrality: on review 38's `2 j = k` variant ([thesis-review-38.py](../../../jca/agent-collab/thesis-review-38.py#L120)) read with integer `j, k`, rational projection permits `j = 1/2` at `k = 1` where no integer witness exists.
Instantiating `allowed` in the formal lemma therefore requires an exact sort-respecting projection or a separately checked witness, as enforced by `src/Checker.ml`'s sorted SMT obligations.
A rigid written scheme fixes $E$ without inference narrowing it; a flexible written scheme with `_` lets inference narrow $D$ so $A(x, z)$ intersects both constraints.
Each key $k$ may use a fresh admission witness $a, b$ (with repeated occurrences inside one instantiation agreeing) and a fresh private result witness $w$, whereas argument coordinates $x$ fixed by the evaluated call cannot change across keys ([fixed_result_input.gadt](../../../examples/fixed_result_input.gadt)).

## Why the recursive premise holds in the core

The proof separates two steps: why one evaluation satisfies every admitted key's package, and why a consumer can use all of those packages in a continuation.

1. **Preservation at every admitted key.**
   A recursive definition checks its body under every instance of its scheme ([Judgment.letRec](../Typing.lean#L106-L110)).
   [recursive_allocation](../Recursion.lean) builds a consistent heap typing covering every instance of the recursive closure together.
   For a single terminating evaluation `run : Eval h calls δ e v`, [Eval.preserves](../Evaluation.lean#L92) produces `HasAt mode inv ext h v (f.ty k)` for every `k` with `allowed k`.
   [Family.observes](Returns.lean) unpacks the single heap block `h v = .block f.ctor fields`, matches `f.ty k` via `f.ty_eq`, and reads the single integer stored at `fields 0` via `HasAt.read`, yielding `∃ w, f.post k r w` with a possibly key-dependent `w`.
   [Family.observes_all](Returns.lean) collects this across all `k` in `allowed`; [Family.every](Returns.lean) composes `Eval.preserves` with `Family.observes_all`.
   When `allowed` is inhabited and `f.Exclusive h` holds, [Family.contents](Returns.lean) recovers the unique block shape and integer `r` from `run` alone, giving [Family.terminating](Returns.lean).

2. **Using multiple openings in a continuation.**
   [Judgment](../Typing.lean#L66-L105) has two modes. `Typed` abbreviates `.single` (the paper rules).
   The `.shared` mode adds `Judgment.shared`, which checks one right-hand side at every type of a nonempty family when every pattern binding is numeric, and gives the continuation the intersection of all binding premises.
   [Matches.common](../Match.lean#L134-L143) applies ordinary matching once per type: matching fixes the bound addresses, and each address stores at most one integer (`Aligned.same_numeric`), so all observations agree on every bound integer index.
   The [heap](../Heap.lean) carries the mode into closure typings, so preservation ([Evaluation.lean](../Evaluation.lean)) and reachability safety ([Safety.lean](../Safety.lean)) cover shared openings inside recursive bodies.
   [Views](Opening.lean) and [Derives](Safety.lean) give a narrower interface for sequences of lets over `.single`-mode right-hand sides.
   [Family.opening](Family.lean) specializes `Judgment.shared` to `Family K W`, and [License.lean](License.lean) connects staged admission traces ([review 35](../../../jca/agent-collab/thesis-review-35.lean)) to `Common`, `Returns`, and `Family.opening`.

## Hypotheses, boundaries, and negative controls

Every hypothesis of [Family.terminating](Returns.lean) protects a distinct failure mode, checked in [Controls.lean](Controls.lean) and existing core controls:

* **Single evaluation versus independent calls.** The lemma quantifies over one `Eval` derivation at a time. It entails neither determinism nor termination. [independent_calls_differ](Controls.lean) constructs an integer-payload analogue of pre-#147 [two_result_interval.gadt](../../../jca/agent-collab/two_result_interval.gadt) with a nondeterministic `Calls` relation: the same expression has two terminating evaluations returning `-2` and `-3`, both in the common intersection `[-3, -2]`, showing that independent calls need not agree.
* **Termination.** `Eval h calls δ e v` is an explicit hypothesis. A diverging call satisfies the implication vacuously. For non-terminating runs, [Safety.lean](../Safety.lean) separately proves that no visited subexpression fails an assertion, reaches `reject`, or calls a primitive outside its domain; ordered progress and match exhaustiveness are handled separately in [Progress/README.md](../Progress/README.md).
* **Arithmetic overflow.** Core `Eval` uses mathematical integers. On signed $(w + 1)$-bit words ([Native/Execution.lean](../Native/Execution.lean)), [native_clean_every](Controls.lean) and [native_clean_terminating](Controls.lean) compose `Native.Run.clean` with `Family.every` and `Family.terminating` for **both** `.single` and `.shared` modes on overflow-free runs `Run ⟨w, false⟩` (requiring representable literals, coefficients, and heap values). For statically range-checked shadow programs (`s = ⟨w, true⟩`), [native_checked_every](Controls.lean) and [native_checked_terminating](Controls.lean) compose `Native.Run.preserves` with [Native.Config.value_erase](../Native/Erase.lean#L98) to transport typing back to the original heap `h`, then apply `Family.observes_all` and `Family.contents` on `h` in `.single` mode (`Typed` only; `Native.Run.preserves` is not extended to `.shared`). Without overflow-freedom, [Native.Guard.guard63](../Native/Trace.lean#L137) and [Native.Guard.boundary](../Native/Trace.lean#L123) exhibit an accepted program whose signed wrap reaches `reject`.
* **External contracts and `Num`.** `ContractAt` requires every declared external to honor its polymorphic contract across all admitted instances, and [Loading.lean](../Loading.lean) requires `Supplies` for top-level primitives. A misdeclared `external` or an unguarded floating-point rounding discrepancy on `Num` breaks soundness. Because the core heap is immutable, mutable OCaml structures such as arrays rely on the value restriction (`Expr.Value` / `Expr.RecValue` and closed non-value top-level bindings) to prevent one mutable cell from being typed at incompatible instances.
* **Constructor exclusivity and inhabited admission.** [non_exclusive_block](Controls.lean) exhibits an actual `Eval` returning a distinct constructor sharing `Ty.data 3 [] [0]` without satisfying `f.post`, breaking `Family.terminating` without `Exclusive h`. [empty_allowed_vacuous](Controls.lean) shows that when `allowed` is empty, `deriv` holds vacuously for `.lit 0`, which is not a package block at all; `sat : ∃ k, allowed k` is required to recover `f.Returns` from `Eval`.
* **Witness scope and admissibility.** Freezing a private result witness across keys fails ([ErasedOpenings.different_witnesses](../../../jca/agent-collab/thesis-review-33.lean#L42)); freezing an admission-only witness across keys loses legal keys ([GuardedOpenings.frozen_copy](../../../jca/agent-collab/thesis-review-37.lean#L74)); varying an actual argument across keys is unsound ([examples/fixed_result_input.gadt](../../../examples/fixed_result_input.gadt)); dropping the inferred domain admits unavailable keys ([examples/narrowed_guard_key.gadt](../../../examples/narrowed_guard_key.gadt)); and licensing pending keys in a cycle is unsound ([Circular.lean](Circular.lean), [Failure.lean](Failure.lean)).

## What the compiler establishes and what remains unproved

The current OCaml compiler enforces `.single` mode in both inference and checking:

* `src/Checker.ml` (`gen` at [line 484](../../../src/Checker.ml#L484), `gen_clause` at [line 660](../../../src/Checker.ml#L660), `definition` at [line 699](../../../src/Checker.ml#L699), `check_program` at [line 2487](../../../src/Checker.ml#L2487)) checks one chosen package type at each `let` opening, with pre-call witness `WParams` or pre-call conditional witness `WIfLt` ([lines 616–654](../../../src/Checker.ml#L616-L654)). It has no `.shared` rule; a witness chosen after seeing the returned integer is rejected.
* `src/Infer.ml` (`check_key_admission`, [lines 5186–5197](../../../src/Infer.ml#L5186-L5197)) calls `NumQuery.common_result_check` ([src/NumQuery.ml](../../../src/NumQuery.ml#L316)) to test the pre-call semantic band obligation

$$\forall x.\ F(x) \;\Longrightarrow\; \exists z.\ A(x,z) \;\land\; \forall r,w.\ P(x,z,r,w) \;\Longrightarrow\; \neg G(x,r),$$

choosing one key $z$ from the inputs $x$ before the payload $r$ is observed. This implies the shared guard condition

$$\forall x, r.\ F(x) \land G(x,r) \;\Longrightarrow\; \exists z.\ A(x,z) \;\land\; \forall w.\ \neg P(x,z,r,w),$$

which allows a different refuting key $z$ per hypothetical payload $r$. The converse fails whenever different guarded payloads require different keys (as in `staged_result_keys` and `separated_result_keys`). The search-level numeric queries are approximations rather than exact sorted decision procedures: `NumQuery.common_result_possible` ([src/NumQuery.ml](../../../src/NumQuery.ml#L321), used by cycle and hidden-extremum checks) runs a rational feasibility query that can find a fractional refutation even on integer-sort keys ([src/NumLogicTest.ml](../../../src/NumLogicTest.ml#L1295-L1302), where `0 ≤ 2k ≤ 1` and `2k + l ≤ 1` refute `l = 1` via a fractional key even though integer `k = 0` permits `l = 1`), and inside `common_result_check`, `project_sorted_posts` ([src/NumQuery.ml](../../../src/NumQuery.ml#L241)) notes that a surviving cell still overapproximates the witnesses at individual keys. Soundness of accepted programs therefore rests on `src/Checker.ml`'s independent sorted SMT obligations (which verify each chosen witness at its declared sort), not on these search queries alone.

Consequently, the current test suite splits the review 33–41 fixtures along the `.single` versus `.shared` boundary:

* **Accepted in `.single` mode with definite checker verdicts (one pre-call key, possibly conditional on in-scope inputs or rational; zero `Undecided, passing (#39)` fallbacks in both the targeted and full test runs):** [punctured_two_keys.gadt](../../../examples/punctured_two_keys.gadt), [switched_result_band.gadt](../../../examples/switched_result_band.gadt), [private_result_key.gadt](../../../examples/private_result_key.gadt), [tied_result_keys.gadt](../../../examples/tied_result_keys.gadt), [scaled_result_key.gadt](../../../examples/scaled_result_key.gadt), [opposite_result_bands.gadt](../../../examples/opposite_result_bands.gadt), [interior_result_key.gadt](../../../examples/interior_result_key.gadt), [guarded_client_key.gadt](../../../examples/guarded_client_key.gadt), and [fractional_guard_result.gadt](../../../examples/fractional_guard_result.gadt).
* **Rejected with `Unavailable_key` (#98):** [staged_result_keys.gadt](../../../examples/staged_result_keys.gadt), [separated_result_keys.gadt](../../../examples/separated_result_keys.gadt), [unavailable_interval_key.gadt](../../../examples/unavailable_interval_key.gadt), [fixed_result_input.gadt](../../../examples/fixed_result_input.gadt), and [circular_result_keys.gadt](../../../examples/circular_result_keys.gadt); [narrowed_guard_key.gadt](../../../examples/narrowed_guard_key.gadt) is rejected with `Num_abduction`. The historical real-code versions (which erased ill-typed non-`assert false` arms before #74) are all rejected with `Type_mismatch` ([src/InvarGenTTest.ml](../../../src/InvarGenTTest.ml#L1165-L1213)).

For a program accepted by `src/Checker.ml`, transferring [Family.terminating](Returns.lean) / [Family.every](Returns.lean) at `mode = .single` to an execution of the exported OCaml program requires the following additional hypotheses, none of which is formally proved across the OCaml implementation:

1. **Front-end and generator correspondence.** [Indexed.Job.preserves](../Indexed/Link.lean) and [Runtime.checked_safety](../Loading.lean#L122) cover the Lean core checker for annotated integer fragments; translating OCaml's parser, `src/Checker.ml`'s constraint generator, simplifier, SMT-LIB printer, and `src/OCaml.ml` code emitter to the core is unverified.
2. **Two-sided solver soundness and `Real`/$\mathbb{Q}$ transfer.** [Indexed.Job.preserves](../Indexed/Link.lean) assumes [Symbolic.Trusted](../Symbolic/Route.lean#L121-L123), which requires sound `unsat` answers for counterexample (validity) queries **and** sound `sat` answers for model (inhabitation) queries. The production checker relies on both directions: `Checker.inhabited` emits `SatEx` for scheme inhabitation, and `Checker.query` ([src/Checker.ml](../../../src/Checker.ml#L1698-L1724)) accepts a closed linear existential on a raw `Smt.Sat` verdict (while filtering `Smt.Sat` on nonlinear obligations mentioning a rational variable to `Smt.Unknown` so irrational `Real` models cannot witness rational indices). As the contradictory scheme test in [src/CheckerTest.ml](../../../src/CheckerTest.ml#L955-L965) shows, a spurious `sat` verdict would discharge scheme inhabitation even if every `unsat` answer were sound. [Rational.Formula.rational_iff](../Rational/Transfer.lean) and [Rational.Typed.filter_correct](../Rational/TypedFilter.lean) justify `Real` standing in for $\mathbb{Q}$ on the Lean syntax, not on the OCaml analyzer or serializer.
3. **Runtime semantics.** Native execution must avoid signed 63-bit integer overflow (above), every `external` declaration must satisfy `ContractAt` and `Supplies` (including any exactness assumption on `Num` / `float` and value-restriction discipline for mutable state), and erased guards require prefix correspondence up to the guard test even when the enclosing call never returns.
4. **Sorts and features outside `Shared`.** Order and lattice obligations (`Symbolic/`, `Lattice/`, `Multi/`), non-exhaustive match behavior (`Progress/`), and any future `.shared`-mode extension of `src/Checker.ml` are not verified as one combined compiler proof.

Search success without `src/Checker.ml` (`-no_check`) establishes no derivation family at all.

## Traced examples

### Staged keys (`examples/staged_result_keys.gadt`)

At size $n \ge 6$, the keys are $[1, n] \setminus \{3\}$, and the package permits $r = -5$ or $r \in [1, n]$ with $r \ne k$ and $r + 3 \ne k$.
The recursive arm calls the function once at the preceding depth and guards $1 \le r \le n$ with `assert false`.

* **Core Lean:** [no_ordinary_definition](Original.lean) rules out any `.single`-mode (`Typed`) derivation whenever `inv (.int n)` and `inv depth` hold, because any single key leaves either $n$ or $n - 1$ inside the guard.
  [Staged.lean](Staged.lean) derives the scheme in `.shared` mode via two licensed rounds ([schedule](Staged.lean), [pending](Staged.lean)): start at key $1$; probe $\operatorname{clip}_n(r + 3)$ is admitted immediately and eliminates $r = 3$ via key $6$ while leaving $n - 1$; only then is $\operatorname{clip}_n(r)$ admitted, leaving $r = -5$ ([excludes](Staged.lean)).
  [Run.lean](Run.lean), [RunTyping.lean](RunTyping.lean), and [Evaluate.lean](Evaluate.lean) prove safety and construct a returning run (`staged_execution`) at every depth.
  [staged_unique](Unique.lean) applies [Family.terminating](Returns.lean) followed by [Family.licensed_common](License.lean) and [excludes](Staged.lean) to prove every return on any exclusive heap contains `-5`, and [evaluation_iff](Unique.lean) characterizes returns on the concrete heap as `r = -5`.
* **Current compiler:** Rejected with `Unavailable_key` ([src/InvarGenTTest.ml](../../../src/InvarGenTTest.ml#L10604-L10607)), because the production compiler checks `.single` mode only.

### Circular keys (`examples/circular_result_keys.gadt`)

Removing key $6$ as well, restricting payloads to $\{-5, 3\}$, and returning $3$ at depth zero makes the guard reachable.

* **Core Lean:** At $r = 3$, the two probes request the missing keys $6$ and $3$. [pending_both](Circular.lean) and [no_trace](Circular.lean) prove no legal `Trace` can advance past round zero. [cycle](Circular.lean) proves that giving each probe the other's unlicensed postcondition would falsely license both and exclude the actual return `3`. [reaches_reject](Failure.lean) follows one execution to `.reject` at every positive depth (the relational evaluator permits any matching arm whose guards hold, so this exhibits a failing trace rather than claiming every trace fails), and [untypable](Failure.lean) rules out any derivation in either `.single` or `.shared` mode in the empty environment with the trivial invariant.
* **Current compiler:** Rejected with `Unavailable_key` ([src/InvarGenTTest.ml](../../../src/InvarGenTTest.ml#L10922-L10925)). Both staged and circular programs are refused by the current compiler; the Lean derivations and execution traces separate safe multi-key staging from genuinely unsound circularity.

### The old false `max` package (review 39 / #360 / #7)

At historical revision `836ea83`, inference accepted `∃l, m[m = max(k - 1, 1 - k) ∧ l ≤ m]. Num l` on `0 ≤ k ≤ 2` for a function returning `1` ([review 39](../../../jca/agent-collab/thesis-review-39.md#L17)).
The payload `1` passes at the endpoints $k = 0$ and $k = 2$ (where $m = 1$), and fails at $k = 1$ (where $m = \max(0, 0) = 0$, contradicting $1 \le m$); returning `0` satisfies every key in $[0, 2]$.

* **Core Lean:** [false_max_no_witness_int](Controls.lean) and [false_max_no_witness_q](Controls.lean) prove no witness $m$ exists at $k = 1$ over either `Int` or `A.Q.V`, [false_max_passes_endpoints_and_zero](Controls.lean) confirms the endpoints and the corrected return `0`, and [false_max_untypable](Controls.lean) refutes any derivation in either mode for packing `1` at key `1`.
* **Current compiler:** Both search and the independent checker reject it. In [src/CheckerTest.ml](../../../src/CheckerTest.ml#L363-L386) and [lines 780–788](../../../src/CheckerTest.ml#L780-L788), inference rejects `written_postcondition` with `Hidden_extremum` (`"A min/max requirement constrains an index beyond its precondition or branch premise"`) and rejects `postcondition_guard` with `Type_mismatch`, while the checker independently refutes the written postcondition at the arm via Z3. [src/InvarGenTTest.ml](../../../src/InvarGenTTest.ml#L10014-L10050) pins the same `#7` rejections together with the passing `result = 0` control. A direct compiler check on the rational-key version (`∀x[0 ≤ x ∧ x ≤ 2]. Nat → ∃l, y[y = max(x - 1, 1 - x) ∧ l ≤ y]. Integer l`) likewise refuses returning `1` with `Hidden_extremum` (both checked and with `-no_check`) and accepts returning `0`.

## Review 33–41 dependency map

Each row links a historical review to the exact formal result it may use, its remaining premises or limitations, and the current compiler status of its flagship fixtures.

| Review | Result it may use | Remaining premise or limitation | Current compiler status & sibling handoff |
| --- | --- | --- | --- |
| [33](../../../jca/agent-collab/thesis-review-33.md) ([Lean](../../../jca/agent-collab/thesis-review-33.lean)) | [Family.paired](Returns.lean) discharging `ErasedOpenings.paired`; [Family.every](Returns.lean) supplying the `typed` premise of `refute_result` | For `paired`, both keys must be admitted for the same evaluation; `refute_result` additionally requires a separate refuting admitted key for every bad returned result (`∀ r, returns r → bad r → ∃ k, allowed k ∧ ¬ Possible post k r`), which two admitted keys alone do not establish. `different_witnesses` rules out sharing one private witness; [independent_calls_differ](Controls.lean) separates one call from two calls. | `unavailable_interval_key` rejected (`Unavailable_key`). |
| [34](../../../jca/agent-collab/thesis-review-34.md) ([Lean](../../../jca/agent-collab/thesis-review-34.lean)) | [open_again_return](Controls.lean) discharging `ResultDependentKeys.open_again` from [Family.every](Returns.lean) | Selector `choose r` must be proved admitted from the first opening alone. Closure identities (`close_results`, `close_keys`, `local_feasibility`) concern fixed relations. | `punctured_two_keys` accepted (`.single`, definite, one fractional pre-call key); `result_dependent_key` rejected (`Unavailable_key`). |
| [35](../../../jca/agent-collab/thesis-review-35.md) ([Lean](../../../jca/agent-collab/thesis-review-35.lean)) | [Family.licensed_return](License.lean), [licensed_common](License.lean), [licensed_opening](License.lean), [Staged.lean](Staged.lean) / [Circular.lean](Circular.lean) / [Unique.lean](Unique.lean), and [chain_trace_lower_bound](Chain.lean) / [chain_sharp](Chain.lean) | Admitted base key and `OpeningClosure.Trace` using only prior batches. `finite_admission` and `greatest` assume a fixed pool and domain. | `staged_result_keys` and `circular_result_keys` both rejected (`Unavailable_key`). Arbitrary-trace necessity proved in [Chain.lean](Chain.lean) ([LowerBounds.md](LowerBounds.md)). |
| [36](../../../jca/agent-collab/thesis-review-36.md) ([Lean](../../../jca/agent-collab/thesis-review-36.lean)) | [conditional_return](Controls.lean) discharging `ComponentKeys.conditional_sound` from [Family.every](Returns.lean); `guard_coverage` and `exact_intersection` | `conditional_return` requires base facts `first` and inclusion `∀ r k, adm r k → allowed k`. `guard_coverage` ([lines 27–29](../../../jca/agent-collab/thesis-review-36.lean#L27-L29)) is an unconditional equivalence whose left side is the per-observation refutation coverage obligation that must be supplied. `exact_intersection` ([lines 87–91](../../../jca/agent-collab/thesis-review-36.lean#L87-L91)) separately requires a center inside each forbidden hole (`inside`) and convexity of each hole (`convex`). | `switched_result_band` accepted (`.single`, definite); `separated_result_keys` rejected (`Unavailable_key`). |
| [37](../../../jca/agent-collab/thesis-review-37.md) ([Lean](../../../jca/agent-collab/thesis-review-37.lean)) | [Family.every](Returns.lean) supplying `Common`, then `GuardedOpenings.branches` (hypothesis-free equivalence) | Admission must imply a real typing; `integer_outside` relies on `Integer` payload `r`; `frozen_copy` shows admission witnesses cannot be frozen. | `opposite_result_bands` accepted (`.single`, definite); `narrowed_guard_key` rejected (`Num_abduction`). |
| [38](../../../jca/agent-collab/thesis-review-38.md) ([Lean](../../../jca/agent-collab/thesis-review-38.lean)) | [Family.every](Returns.lean) instantiated at the two-scheme fibre `RecursiveAdmission.common_tuple` (hypothesis-free equivalence) | Sort-respecting projection and coordinate equalities must match the scheme; derivations at admitted tuples must still be established. | `private_result_key` accepted (`.single`, definite); pre-#147 `compound_result_key.gadt` read with `Integer`. |
| [39](../../../jca/agent-collab/thesis-review-39.md) ([Lean](../../../jca/agent-collab/thesis-review-39.lean)) | [Family.every](Returns.lean) establishing `Common`; [Family.probes](Returns.lean) applying the forward direction of `AllRecursiveTypings.all_probes`; [mixedFamily](Mixed.lean), [scaled_odd_width](Mixed.lean), and [lower_bound_menu](AffineMenu.lean) / [shared_graph_covers](AffineMenu.lean) | `all_probes` and `refutable` ([lines 8–15](../../../jca/agent-collab/thesis-review-39.lean#L8-L15)) are unconditional equivalences: `Family.every` supplies `Common` for an actual return, while applying `refutable` to obtain a refuting admitted key requires supplying `¬ Common` for a hypothetical result. Completeness concerns fixed package information at fixed argument coordinates; `change_coordinates` requires coverage and package agreement. | `tied_result_keys` and `scaled_result_key` accepted (`.single`, definite); `fixed_result_input` rejected (`Unavailable_key`). General $2^d$ flat-menu bound proved in [AffineMenu.lean](AffineMenu.lean) ([LowerBounds.md](LowerBounds.md)). |
| [40](../../../jca/agent-collab/thesis-review-40.md) ([Lean](../../../jca/agent-collab/thesis-review-40.lean)) | [Family.every](Returns.lean) + [mixedFamily](Mixed.lean) for `§finite`/`§packing` at each call; `GroundedClients.guarded_cut` and `ranked_cut` for `§cut`/`§order` | Guard cuts do not use the shared-result lemma: `guarded_cut` requires unconditional `P ⊨ H_i`, while `ranked_cut` allows deriving `H_i` from `P`, `D_i`, and strictly lower-ranked implications (covering conditional providers such as `guarded_client_key`), preserving witnesses and rank order. Rational sampling bounds (`§finite`) quantify over rational payloads beyond `Integer r`. | `interior_result_key` and `guarded_client_key` accepted (`.single`, definite). **#694** owns the guard cut under disjunction. |
| [41](../../../jca/agent-collab/thesis-review-41.md) ([Lean](../../../jca/agent-collab/thesis-review-41.lean)) | [Family.every](Returns.lean) + [mixedFamily](Mixed.lean) justify `§native` (integral `Integer r`, rational keys/witnesses); `CompactGuards.finite_observations` bounds finite native guards; [Uniform/README.md](../Uniform/README.md) ([Select.lean](../Uniform/Select.lean), [Cover.lean](../Uniform/Cover.lean)) supplies piecewise rational-affine open-box selection, weak-projection closedness, transfer corollaries, and `finite_box_cover_to_uniform` | `CompactGuards.finite_fixed` (instantiated with rational open-box pairs `(U, W)` and closed packages `V_{U,W}ᶜ`) supplies the finite real box cover under Heine–Borel compactness, rational-box basis shrinking, and lower hemicontinuity (proved in prose for convex polyhedra and checked symbolically in Z3); `finite_policies` uses `Classical.choose` without an affine form. | `fractional_guard_result` accepted (`.single`, definite). Executable direct arithmetic check in [thesis-review-41-uniform.py](../../../jca/agent-collab/thesis-review-41-uniform.py); **#696** owns the denominator-clearing compiler mutation test. |

## Second-reader check

When checking any application of the shared-result lemma against this note, verify four items:

1. **Quantifier order from `Eval.preserves`.** Confirm the evaluation fixes one address `v` and one integer `r` before quantifying over admitted keys `k`, and that private result witnesses `w` and admission witnesses `a, b` are quantified inside `k`.
2. **Two-scheme admission projection.** Confirm `allowed` intersects both written and inferred fibres at the exact fixed argument coordinates $x$ and declared sorts, never varying an argument coordinate or using an unlicensed guard exclusion to justify its own admission.
3. **Mode and overflow boundary.** Confirm whether the argument uses `.single` mode (which the current checker certifies and `native_checked_every` covers) or `.shared` mode (core-only; `native_clean_every` covers overflow-free runs, not `Native.Run.preserves`).
4. **Compiler hypotheses.** Confirm every claim about the OCaml executable names the unverified front-end, solver, external-contract, and overflow hypotheses explicitly rather than absorbing them into the Lean core theorem.

## An exact safety test for a fixed client

The [client](Packet.lean) calls a service on zero. It unpacks the
integer z, checks both inequalities for z = 0, and returns z. Write
A(k) for admission and P(k,z) for the return contract.

| Property | Equivalent condition |
| --- | --- |
| Original typing at Integer 0 | ∃k. A(k) ∧ ∀z. P(k,z) → z = 0 |
| Safety for every conforming implementation | ∀z. ∃k. A(k) ∧ (P(k,z) → z = 0) |

[Intersection.lean](Intersection.lean) proves the second condition
sufficient. All admitted typings can be fixed before the call.
A key selected using z merely points to the contract that excludes a
hypothetical bad answer. [Countermodel.lean](Countermodel.lean)
constructs a primitive returning any nonzero answer compatible with
all contracts. With no admitted key the call itself fails.
[Exact.lean](Exact.lean) proves necessity and equivalence to the
restricted shared rule.

If the payload sets are integer intervals and have a common possible
answer, [two](Intervals.lean) reduces safety to two instances, one
excluding −1 and the other excluding 1. [Limits.lean](Limits.lean)
shows both the sharpness and the role of the hypotheses. The segments
between 0 and a nonzero k require two instances. The sets {0} ∪ [k, ∞)
for k ≥ 1 require infinitely many. The intervals [k, ∞) alone also
require infinitely many and have no common possible answer.

[Check.lean](Check.lean) checks an explicit key expression.
[Decision.lean](Decision.lean) decides both conditions for the
[integer fragment](../Linear/README.md), including min and max.
Run the [examples](Examples.lean) from the repository root.

```sh
cd lean
lake build InvarGenT.Shared.Examples
lake env lean --stdin <<'LEAN'
import InvarGenT.Shared.Examples
open InvarGenT.Runtime.Shared.ContractSpec InvarGenT.Linear.Presburger
#eval [verify 0 segment.single, verify 0 segment.shared,
       verify 0 ray.single, verify 0 ray.shared]
LEAN
```

The result is `[false, true, false, true]`. These are decisions for the
specified client and service contracts. The development leaves open
which programs rejected by the OCaml checker admit shared derivations.

The [lower-bound companion note](LowerBounds.md) proves the review 35
arbitrary-trace saturation bound ([Chain.lean](Chain.lean)) and the
review 39 $2^d$ flat affine-menu bound ([AffineMenu.lean](AffineMenu.lean)).
