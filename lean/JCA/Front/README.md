# Running the monadic compiler

[Front.reduction](Compiler.lean) takes a family of monadic implications
and a quantifier prefix. With a constant and two distinct unary symbols,
it produces one numbered word system over the same letters. That system
has a solution exactly when the family has a prefix answer.
[The construction](../Direct/README.md) explains the leaf choices,
reachability tests and word equations.

Let L count two units per prefix coordinate, one per listed symbol,
row and equation, and one per written term node. The symbol and row
lists must cover their domains. The meter assumes constant-time access
to the rows, prefix and signature. It also charges constant work for
index operations and tests on individual names.

* [prepareRun](Prepare.lean) generates the Boolean clauses, guarded
  copies and unconditional word equations. Its [work bound](Degree.lean)
  is 584 (L+1)⁵ ticks. The output feeds both the two-letter compiler
  and the [length-based compiler](../BitRun/README.md).
* [execute](Compiler.lean) continues through [guard removal and
  numbering](../GuardRun/README.md). Its total work bound is
  1,291,008,584 (L+1)¹⁰ ticks. The result uses at most 11,604 (L+1)⁵
  cells, counting unknown slots, equations and word tokens.

## How the passes compose

A [stream](Stream.lean) writes its output onto a supplied tail. To
emit two lists, run the right stream first and give its result to the
left stream. Each loop keeps a single worker throughout the scan.
Only a proof changes as the list gets shorter. The [reachability
builder](Table.lean) measures the edge list once and counts down,
so each layer knows its stage without measuring the remaining edges.

The type of a stream names the reference list and the work bound.
Passing either expression to a partially applied function can make
Lean compute it eagerly. The stream combinators use `macro_inline`
to expand before the compiler builds closures. The recursive scan
takes a worker that returns just the emitted list and its tick count.
The proof relates these to the reference computation separately.

## Replay

From the Lean project directory, run

```sh
lake build JCA.Front JCA.DAG
lake env lean --stdin <<'LEAN'
import JCA.Front
open JCA.Front.Controls
#eval counts a
#eval rowCounts false
#eval rowCounts true
#eval diagonal
#print axioms JCA.Front.reduction
LEAN
python3 -B JCA/Front/check_ir.py
```

[The first control](Controls.lean) compiles a ground equality to 24
slots and 13 equations, using 87 cells and 1,343 ticks. The next two
runs stop after preparation. Both rows ask for x = x. Only the second
assumes it. The existential case emits 384 clauses and four guards in
2,031 ticks. Each side contains a word unknown shared across rows
followed by a local unknown. With a universal x, only the local
unknown remains. The run emits 385 clauses and four guards in 2,037
ticks. The diagonal records stage zero and the final stage for each
row, first 2 and then 3.

The optional [generated-code check](check_ir.py) needs Python 3.9 or
later. It follows direct calls and named closures in Lean 4.19 C
output for `Front.execute` and `DAG.execute`. It flags selected
reference traversals and unexpected list-length calls. It allows the
metered name-pool measurement, graph setup and vector parsing. The
check depends on compiler naming and cannot see every indirect call or
inlined computation. Lean proves the bounds on the defined counters.
Machine instructions, allocation, stack use, bit costs and solving the
output lie outside those bounds.
