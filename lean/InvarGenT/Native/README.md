# Checked arithmetic on signed words

The [ICFP safety claim](../../../doc/icfp27/sec-types.tex#L193) needs an
overflow proviso. [guard.gadt](guard.gadt) shows why. It has five lines
and no external declarations. A constructor `Pick` accepts a nonpositive
integer. The function `pack` doubles its argument and passes the sum to
`Pick`. The caller opens the constructor and executes `assert false` if
the field is positive.

On a 63-bit OCaml, doubling −4611686018427387903 gives **2**.
The default checker accepts this program. Both the bytecode and native
exports reach the assertion. The original [benchmark](../../../examples/guard_overflow.gadt)
uses the same guard to return true.

[Guard.boundary](Trace.lean) proves which inputs can reach the assertion
in the interpreted core. Among signed inputs admitted by `pack`, the
interval is **−2⁶² < n < −2⁶¹**. The lower endpoint wraps to zero. The
upper endpoint doubles exactly to the smallest signed integer.

[guarded.gadt](guarded.gadt) gives the sum a name and asserts both signed
bounds on it. The flexible scheme lets inference supply the missing
precondition. The production compiler infers **−2⁶¹ ≤ n ≤ 0**.
[Guard.bound_iff](Guard.lean) proves this is the largest domain on
which doubling stays in range and the constructor guard holds.
[Guard.explicit_contract](Explicit.lean) proves that the two source
assertions and the general check below accept the same inhabited
contracts for this function.

## Replay

From the repository root run

```sh
(cd lean && lake build InvarGenT.Native)
python3 -B lean/InvarGenT/Native/replay.py
```

The Lean build uses Std. [Checks](Checks.lean) includes the adjacent
integers, minimum word and comparison controls. The separate
[replay](replay.py) needs a 63-bit OCaml installation with `ocamlc`
and `ocamlopt`, Dune, Num and Z3. It builds the compiler in a temporary
directory and checks six inputs for each program. For successful
compilations it checks for solver evidence and runs both exports.
For the guarded version it also checks the inferred signature.

| Input | Original | Guarded |
| --- | --- | --- |
| −2⁶² + 1, −2⁶¹ − 1 | Reaches the assertion | Rejected |
| −2⁶¹, −1, 0 | Returns | Returns |
| 1 | Rejected | Rejected |

## Two ways to establish safety

[Word](Word.lean) uses a sign bit and w further bits. Thus w = 62 gives
a 63-bit integer. Addition and multiplication by a coefficient agree
with Lean bit-vector arithmetic. [Run](Execution.lean) evaluates the
original program. A configuration controls how the proof handles these
two operations.

* With `static = false`, [exact_prefix](Loading.lean) covers visits
  before the first overflow. [failure_requires_overflow](First.lean)
  extracts an overflow reachable along an exact prefix whenever a
  checked program can fail in the full wrapping semantics. The
  offending sum may occur in an earlier definition.
  [math_criterion](Math.lean) proves that the mathematical and
  wrapping semantics agree on whether an overflow is reachable on a
  represented heap. The mathematical test needs
  addresses for the operands alone. Requiring a result address would
  miss a sum too large for the heap.
* With `static = true`, execution allows arbitrary wrapping.
  [checked_safety](Loading.lean) checks a copy of the program with
  [range obligations](Bounds.lean) on every sum and scaled integer.
  Acceptance excludes overflow, reachable rejection, failed numeric
  assertions and calls outside primitive domains. Every finite
  successful evaluation ([`Run.preserves`](Preservation.lean)) and
  [visit](Path.lean) admits exact replay in `.single` mode.

`Run.preserves` uses `Typed`, which fixes the mode to `.single`.
For an overflow-free run, [`Native.Run.clean`](Execution.lean) gives a
mathematical evaluation in both `.single` and `.shared` modes.

The check binds the result once, so both inequalities and the consumer
use one index. A dormant function carries the proof obligations.
[Shape](Shape.lean) proves the transformation preserves the value
restriction and recursive value test in both directions. [Erase](Erase.lean)
recovers ordinary typing and primitive domains on the original heap.
This is a proposed transformation. The production checker only sees the
explicit bounds supplied by the programmer.

The hypotheses are those of [core safety](../Loading.lean). For the
transformed check, initial bindings, primitive results and imported
closures must also satisfy the checker view of the heap. Literals and
coefficients are taken as supplied. To interpret a machine heap, its
integer values and the source constants must be representable.
[Visits](Path.lean) include any matching arm whose guards pass.
Coverage of patterns, progress, termination, effects, floating point,
the OCaml translation and correspondence with the physical machine
remain outside this result.

## Division and binary search

[Division](Division.lean) verifies the correction of truncating division
in the [FFT](../../../examples/liquid_fft_simpler.gadt#L19) and
[binary search](../../../examples/liquid_bsearch2_harder4.gadt#L22)
examples. For any positive representable divisor d, the quotient,
remainder and corrected result fit. The integer band
`d·k ≤ n ≤ d·k + d − 1` determines a unique k. The proof supplies
primitive contracts for both the universal result and the existential
package. Exact division admits precisely the multiples of d.

[Midpoint.search_iff](Midpoint.lean) follows the two recursive branches
after an in-bounds comparison. In an abstract index space with 63-bit
integers, `floor((hi + lo) / 2)` keeps every access in range exactly for
lengths up to 2⁶¹. For larger representable lengths a sequence of right
branches reaches a negative midpoint. This is a bound for the index
model. It does not assume OCaml can allocate arrays of that size.

The expression `lo + floor((hi − lo) / 2)` is safe for every representable
nonnegative length. [MidpointTyping](MidpointTyping.lean) and
[MidpointBox](MidpointBox.lean) check its arithmetic at each search
window with either division contract. [MidpointRuns](MidpointRuns.lean)
constructs executions for both and for the original sum. The recursive
analysis abstracts comparator results and does not prove search
correctness.

## The weakest length relation for dotprod

[Arrays](Arrays.lean) interprets immutable arrays as typed slots.
For a curried getter, the domain check supplies an actual slot, even
before the primitive returns. Given an address for the partial
application, the read returns that element.

[Dotprod](Dotprod.lean) retains the accesses and control flow of the
[overview loop](../../../doc/icfp27/sec-overview.tex#L8).
It reads the first length n, starts at zero, reads both arrays and
increments the index. It spells the continuation test as `i ≤ n − 1`.
It omits the unindexed accumulator, multiplication and addition.

[Machine.exact_precondition](DotprodMust.lean) proves three criteria
equivalent to **n ≤ m**, where m is the second length and n fits.

1. Some recursive scheme and result type satisfy the interpreted
   checker with signed bounds. Necessity follows for arbitrary scheme
   predicates. Each live call forces the next index into the predicate.
2. No visit can fail or overflow on the [concrete heap](DotprodMachine.lean).
3. The loop has a finite successful execution, independently of the
   erased scheme. A short second array precludes every finite return.

The concrete heap uses Boolean slots. The [positive result](DotprodSafety.lean)
allows arbitrary typed elements. [DotprodPath](DotprodPath.lean)
reaches the first missing right-hand slot after the left read has
succeeded. [DotprodReturn](DotprodReturn.lean) constructs the successful
run for each admissible pair of lengths.
