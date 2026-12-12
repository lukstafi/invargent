# An executable checker for integer-indexed programs

[Append.lean](Append.lean) gives a list of integers one public index,
its length. A Cons carries two hidden numbers, the head and the length
of the tail. Its guard requires a nonnegative tail length. The scheme
for append itself places no sign constraints on either input length.

In the recursive branch, matching the first argument gives k ≥ 0
for the tail. The next Cons needs k + m ≥ 0. That fact uses the second
argument, whose length is m. [Infer.lean](Infer.lean) proves the
list bound from all declared constructors. [Client.lean](Client.lean)
checks the complete program with two input globals. Try it from the
repository root.

```sh
cd lean
lake build InvarGenT.Indexed.Necessity InvarGenT.Indexed.Sign
lake env lean --stdin <<'LEAN'
import InvarGenT.Indexed.Necessity
import InvarGenT.Indexed.Sign
open InvarGenT InvarGenT.Indexed
#eval [(Append.job 2 1).check Linear.solve 0, (Append.short 2 1).check Linear.solve 0]
#eval [result Linear.solve 0 Append.signature,
       result Linear.solve 0 (Append.broken :: Append.signature)]
#eval [Sign.check Sign.key, Sign.check {Sign.key with rhs := Sign.lit 1},
       Sign.check {Sign.key with yes := Sign.z}]
LEAN
```

Expect `[true, false]`, `[[0], []]`, and `[true, false, false]`.
The extra constructor returns length −1. It prevents the bound for tag
0 from entering the inferred set.

## From code to a safety proof

1. [Types](Types.lean) and [Environment](Environment.lean) interpret
   types at integer valuations. A global denotes every instance of its
   closed scheme. A local has one type. A use of a global supplies a
   simultaneous substitution of index expressions.
2. [Constructor](Constructor.lean) and [Arm](Arm.lean) relate names in
   a constructor pattern to the bindings of a ground match.
   [Facts](Facts.lean) generates the extra bounds on function arguments.
   [Guard](Guard.lean) checks the operands of every comparison before
   [Clause](Clause.lean) uses the inequalities in the body.
3. [Code.generated](Generate.lean) turns the generated integer formula
   into a ground derivation at any satisfying valuation. The erasure
   removes instantiations and intermediate types. Opening a package
   checks the producer at the chosen type before checking the
   continuation for every possible payload. Only a direct negative arm
   may dispense with a fit proof.
4. [Program](Program.lean) checks all instances of a recursive definition
   and a concrete seed for scheme inhabitation. [Link](Link.lean)
   nests those definitions around a client. `Job.derives` gives a
   derivation over all valuations. `Job.preserves` and `Job.safe`
   assume heap coverage, primitive contracts and correctly typed
   global inputs. The [integer solvers](../Linear/README.md) discharge
   the solver trust hypothesis in Lean.
5. [Store](Store.lean) constructs a heap for append and proves the input
   assumptions. [Execute](Execute.lean) follows the recursive closure
   through both applications and gives a finite run returning the
   concatenated list. [Guarantee](Guarantee.lean) proves acceptance for
   all integer indices. For arbitrary concrete input lists it excludes
   reached failures and recovers the sum of the lengths from any return.
   [Necessity](Necessity.lean) rules out the short answer when the
   second input is nonempty. Without the invariant, lengths 1 and −1
   would require a Cons of length zero. No trusted solver can validate
   that derivation.

## A conditional key at a call

[Key](Key.lean) compiles a strict comparison to two implications.
It proves that the two checks together pin one value, with ties going
to the second arm. The chosen expression may read the indices of local
types and the expected type. [Sign](Sign.lean) packs −1 on negative
input and 1 otherwise. Its client chooses the key before the call and
checks bounds on the unpacked number. A shift by one in the comparison
changes the choice only at zero. A second bad key reads an index first
introduced by the opening.

The source here is an annotated Lean syntax. Datatypes have one integer
index, patterns bind fields directly, and annotations give intermediate
types and scheme instances. Guards use integer expressions. The
generator uses mathematical integers and the original typing mode.
The [shared opening](../Shared/README.md) is a separate extension.
No theorem here equates the parser, search, OCaml generator or
SMT printer to the Lean definitions.
