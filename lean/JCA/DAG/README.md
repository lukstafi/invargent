# Checking a shared strategy

[The FSCD certificate proof](../../../jca/paper/sections/one.tex) bounds
the number of distinct subterms needed for one implication. The verifier
here receives **pointers**. It checks the prefix, consistency and relevance
without unfolding the input or the strategy. It can also read both graphs
from bitstrings.

From the Lean project directory, run

```sh
lake build JCA.DAG
lake env lean --stdin <<'LEAN'
import JCA.DAG
open JCA.DAG JCA.DAG.Controls
#eval (source.length, bits.length)
#eval machine rank 2 source bits
#eval execute arity source bits
#eval execute arity source []
#eval execute arity badSource bits
#eval check #v[false] (Sharing.problem 10) (Sharing.answer 10)
LEAN
```

The [first example](Controls.lean) asks an existential output to copy
a preceding universal input. The 19-bit question has a 6-bit witness.
Both roots point to the same variable gate. The metered verifier returns
`(true, 1887)`. A missing witness gives `(false, 90)`. Adding an unreachable
cycle to the question gives `(false, 3339)`.

[The last example](Sharing.lean) asks for a tree built by doubling each
subtree. At depth parameter d, the question has d + 2 nodes and the
strategy has d + 1. `Sharing.accepts` proves success for every d.
`Sharing.forced` shows that the evaluated output of **every** accepted
strategy has 2^(d+1) − 1 tree nodes. The graph checker can run at d = 30,
where the output would contain 2,147,483,647 nodes.

## What Lean proves

All names below are in `JCA.DAG`. The semantic theorems assume
`JCA.Alphabet`, a ground tree and two distinct symbols. For bit input
the signature is a fixed arity function on `Fin q` with maximum arity r.

* [`Graph.verify_iff`](Verifier.lean) characterizes the Boolean result by
  existence of a ground model of the gates and premises and satisfaction
  of every goal in every such model.
* [`check_raw`](Check.lean) also checks the prefix. Every accepting pair
  of tables denotes terms, even without an acyclicity assumption.
  [`certificate`](Certificate.lean) equates `HasPrefixAnswer` with acceptance
  of a numbered strategy of at most `certificateBound n m r` nodes, for
  n variables and m input nodes.
* [`raw_machine`](Language.lean) starts with a decidable prefix and two
  lists of equations. `sourceOf` assigns one address per distinct subterm.
  [`language_iff`](Language.lean) covers arbitrary question bits. Malformed
  questions have no accepting witness.
* [`polynomial_verifier`](MachineRun.lean) proves that `execute` agrees
  with `machine` and bounds the metered work for **all** witness strings.
  [`explicit_bounds`](Degree.lean) gives single-power bounds. With
  L = q + r + question bit length, the witness needs at most
  `bitPolynomial 1 * (L+1)^15` bits and the meter charges at most
  `totalPolynomial 1 * (L+1)^56` ticks. These loose bounds allow q and r
  to vary. [`machine_size`](Machine.lean) bounds every accepted witness.
  [`source_size`](Language.lean) and [`input_degree`](Degree.lean) bound
  the question encoding in terms of the graph dimensions and edge counts.

## The graph test

A [table](Tables.lean) is a vector of variable gates and constructor gates.
Each constructor stores one child address per argument. The order is
arbitrary. A problem adds premise and goal edges. A plan supplies one
root per variable, including the universals.

[Scope checking](Unfold.lean) marks permitted gates from the leaves up.
A universal must name itself. Each existential may use the universal
variables preceding it. [Splicing](Splice.lean) replaces input variable
gates with the corresponding strategy roots. The two tables keep their
own addresses.

On N combined addresses, [saturation](Saturation.lean) takes at most N²
rounds on ordered pairs. [The rules](Equality.lean) include premise
edges, equality of variable names, reflexivity, symmetry, transitivity,
constructor congruence and decomposition. [The consistency
test](Dependencies.lean) rejects conflicting constructor labels and
cycles through any representative of an equality class.

For completeness, [the proof](Classes.lean) assigns each class a
constructor tree or a residual parameter named by the class itself.
Two such forms agree exactly when the pair is in the table. Ground
separation then identifies all consequences of a consistent premise.
The choice of a constructor and the tree expansions occur only in proofs.

## Encoding and cost model

[Numbers](Bits.lean) use unary coding, with a zero bit after the ones.
The [question](Input.lean) lists n, m, n Boolean quantifiers, m gates,
then two length-prefixed lists of address pairs. A zero gate tag precedes
a variable index. A one tag precedes a symbol index and its arguments.
The [witness](Wire.lean) lists the node count k, k gates and n roots.
Indices start at zero. The parsers reject out-of-range fields, truncation
and trailing data. [`fits`](Machine.lean) stops at the first bit beyond
the witness limit.

The meter counts [parser steps](ReadRun.lean), [vector
entries](ReadVector.lean), [setup](MachineRun.lean), primitive graph
tests, [scan visits](Meter.lean) and [stabilization comparisons](Scan.lean).
An index or label comparison, a gate-head test and a fixed number of
pointer reads within a test take constant cost in this model. Each list
membership probe scans at most the length of its table. Each repeated
parser field consumes a nonempty code on success. The two parser rates
are 128 and 70 ticks per input bit plus one bit of initial credit each.

The bounds apply to the defined counter. They do not count native
instructions, stack use, allocation, or individual arithmetic bit
operations. The meter uses eager scans. `machine` can skip work by
short-circuiting. The proofs do not establish a compiler cost theorem
or invoke a library definition of NP. The verifier checks a supplied
witness. Finding one and encoding raw syntax are outside its budget.

## More than one implication

[`Family.verify`](Common.lean) checks one shared strategy on a family
of rows. It pools premises for activation and tests each conclusion
against its own premise. [The controls](Controls.lean) show why both
checks matter. `Family.monadic_certificate` bounds the strategy by
n times the joint depth. `Family.general_certificate` allows an
exponential number of nodes. For jointly satisfiable input-only
premises, `Family.compatible_certificate` applies to ordinary prefix
answers. The [family cost bound](CommonRun.lean) counts graph scans on a
typed problem. Only the single-implication theorem includes the complete
question parser.
