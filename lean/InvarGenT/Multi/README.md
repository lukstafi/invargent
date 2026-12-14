# Simultaneous lattice witnesses

Import modules as `InvarGenT.Multi.*` (for example, `import InvarGenT.Multi.Size`) to use declarations in `InvarGenT.Lattice.Multi`.

Can one tuple of terms meet every required comparison in every model of
a premise? Each hidden index can have a different list of visible names.
[Task.solve](Solve.lean) decides the question. It returns terms on success.
A negative answer rules out terms of **every** size.

In [Controls.hindsight](CheckerExamples.lean), the existential statement
is true. One output would have to copy a name outside its scope. Even
the equations for that choice pass the logical check, so the checker
also checks the scope.

Even when solutions exist, they need not have a least member.
The two equations

    h ⊔ k = ⊤       h ⊓ k = ⊥

admit both (⊥, ⊤) and (⊤, ⊥). Choosing the smallest possible value of
each output separately fails. [Controls.partition](Controls.lean) has a
solution and no least solution. [Task.best](Best.lean) decides whether
a global least or greatest solution exists, even for problems with
branching. `Task.uniqueTest` decides uniqueness up to equality in all
models, including on inputs outside the premise.

## The specification and checker

A [Task](Semantics.lean) has `pre`, `goals`, `hidden` and `scope`.
Premise and goals are lists of inequalities. Encode equality with both
inequalities. Trees use bottom, top, generators, names, meet and join.
All witnesses can use the declared generators. `available x` removes all
hidden names from the scope of x. The premise uses the original valuation.
The goals see all the replacements at once.

The [lattice guide](../Lattice/README.md) explains the two readings of
generator exclusions. `.finiteJoins` requires a generator below a finite
join of generators to lie below one summand. `.pairs` tests just pairs,
singletons and bottom. Both quantify over arbitrary nontrivial bounded
distributive lattices, including infinite ones. `Reading.reduction` and
`Task.local_iff` reduce witness validation to Boolean rows **once the
premise has a model**. If the premise is impossible, all scoped tuples
work. [Controls.readings](Controls.lean) exhibits a premise whose feasibility
depends on the reading.

| Entry point | Guarantee |
|---|---|
| [solve_sound, solve_iff](Solve.lean) | Every returned tuple solves the task. Success is equivalent to existence of a solution, for every search budget. |
| [solve_certified](Solve.lean) | When hidden names are fresh for the premise, every result passes the symbolic scope and equation checker and discharges the original existential. |
| [certify_iff](Certificate.lean) | Acceptance by that checker is equivalent to freshness and a solution under the finite-join reading. |
| [staged_iff](Stages.lean) | Staged and simultaneous synthesis agree in any binding order covering the hidden names. A reference to an older output requires its visible scope to fit in the new scope. |
| [single.agrees](Single.lean) | With one output absent from its own scope, solvability agrees with the existing `Search.quick` under the finite-join reading. |

[Certificate](Certificate.lean) follows the [ICFP draft](../../../doc/icfp27/sec-checker.tex#L46).
It universally binds all hidden names and assumes all their defining
equations. [CheckerExamples](CheckerExamples.lean) separates a bad value,
a bad scope and a binder shadowing the premise. [StageExamples](StageExamples.lean)
shows why the scope inclusion check matters. Copying an earlier output can
leak a forbidden input while meeting every comparison.

## The Boolean representation

1. [Rows](Rows.lean) keeps the Boolean generator up-sets and assignments
   satisfying the premise. Names used only in scopes can be fixed to a
   default. [Task.no_irrelevant](Representation.lean) proves existence
   is preserved.
2. [Observation](Observation.lean) identifies rows for each active output
   by their generator bits and true visible names. An output and one such
   observation form a **cell**. Let M count the distinct cells.
3. A table assigns a Boolean to every cell. For one output, inclusion of
   true bits forces implication between entries. These are exactly the
   implications needed to represent a table by terms. [coherent_iff](Representation.lean)
   proves this in both directions. [Distinguish](Distinguish.lean) shows
   every pair of distinct cells can be separated by terms before imposing
   the goals. Partial labels extend precisely when no true cell lies below
   a false cell.
4. [Compile](Compile.lean) adds the goal comparisons for each row. The
   result is a system of implications between positive Boolean expressions.
   `Task.table_iff` characterizes solvability by a dead premise or a model
   of this finite system.

The executable solver can skip the global product. For each output, it
samples the names in the premise and the visible names. For each
comparison, it samples the names in the premise, its own public leaves
and the visible scopes of the outputs it reads.
[Projection](Projection.lean) proves that the resulting cells and rules
are exactly the same up to order and repetition. If each sample involves
at most w names, R is the number of generator up-sets, H the number of
active outputs and G the number of comparisons, [input_bound](SparseCost.lean)
counts at most (H + G) R 2^w candidate rows for this compilation. There
are at most M² + G R 2^w rules.

[Switches](Switches.lean) connects n+1 outputs in a path. The i-th edge
is enabled by its own public switch. The global product has 2^n rows.
Projection uses at most 4n+6 candidate rows. Both directions pass the
Horn test. The default solver follows this path for n positive.

## Constructing a solution

[Task.solve](Solve.lean) tries the following cases in order.

* **Pure bounds.** A right side is either free of hidden names or a
  single output that can read all the inputs of its lower bound. If a lower bound
  reads another output, its scope must fit in the target scope.
  [Direct](Direct.lean) starts every term at bottom and joins in all
  incoming lower bounds synchronously. On a given Boolean row, every
  changing round switches on another output. After H' rounds, where H'
  is the length of the hidden list, [the process has stabilized](Stabilize.lean).
  The dual construction starts at top and uses upper bounds. The
  [result](DirectCorrect.lean) is extremal on premise inputs and one
  final validation suffices. The bound is [attained](DirectExamples.lean).
  Monotonicity carries old contributions forward. The update needs
  only the current lower bounds. [Trim](Trim.lean) removes neutral
  and absorbing constants before validation.
* **Independent outputs.** If every comparison can be assigned to one
  output without mentioning another, use the single-output construction
  per name. [Independent](Independent.lean) permits mixed bounds.
* **Coupled outputs.** [Search](Search.lean) starts with all bits false.
  A violated implication stays violated under larger assignments unless
  some bit in its right side changes. For a false conjunction, repair one
  failing conjunct. For a false disjunction, branch over the alternatives.
  [Circuit.necessary](Circuit.lean) proves the repairs cover every model
  above the current state. Each repair sets a previously false bit.
  The dual direction flips the bits and reverses comparisons.

For the low direction, give a hidden leaf width one, all other leaves
zero, a meet the maximum width and a join the sum. A right side of
width at most one has at most one possible repair. The high direction
uses the left side and exchanges the operations. When either
[Horn test](Fragments.lean) passes, [projected_states](SparseCost.lean)
bounds the search by M+1 states. The projected solver produces the
globally least or greatest solution for the corresponding direction.

With a positive budget and neither Horn test successful, the solver can
freeze selected cells and try both values for each. [Graph](Graph.lean)
joins two cells when their occurrences fall on opposite sides of a
response disjunction. A repeated leaf can give a loop. Vertex covers
are exactly the sets whose substitution leaves width at most one before
constant folding. [Plan](Plan.lean) finds a minimum cover over both
orientations if one fits the budget. Otherwise ordinary branching is
still complete. [Cost](Cost.lean) counts search states and
[Cover](Cover.lean) counts branches in the cover search. These bounds
leave expression evaluation, list operations and feasibility checks
separate. [SAT.exact_encoding](SAT.lean) embeds arbitrary propositional
CNF even with one row and empty scopes.

### Sharing and nested scopes

Let S be the total size of all comparison bodies in the chosen
direction. [direct_size](Linear.lean) and [trimmed_size](Trim.lean)
bound the number of distinct subterms across all outputs by
`1 + H' × (G + S)`. That count describes a representation with
sharing. The executable uses Lean trees and makes no guarantee about
physical sharing. If each update has at most one hidden occurrence
and at most k+1 tree nodes, [SingleUse](SingleUse.lean) bounds each
expanded output by `1 + H' × k` nodes too.

For an exact comparison, [Prefixes](Prefixes.lean) gives output hᵢ
access to x₀ through xᵢ₋₁. Impose just the comparisons

    hᵢ ⊔ xᵢ ≤ hᵢ₊₁     (0 ≤ i < n)
    hₙ ≤ x₀ ⊔ … ⊔ xₙ₋₁.

The scope of hᵢ lets us switch off every later input without changing
its value. Each hᵢ must therefore equal the join of the first i inputs,
with h₀ at bottom. For positive n, [Prefixes.optimal](PrefixSolve.lean)
proves `Task.solve` simultaneously minimizes both sizes. Separate trees
need exactly **n²+1** nodes and sharing needs exactly **2n**.
[PrefixBounds](PrefixBounds.lean) counts the necessary input leaves,
the distinct output roots and the leaves that cannot coincide with a
root. It also proves i ≤ 2^d for every solution, where d counts the
most joins on a path in the i-th term.

### Returning small terms

For a true row, meet the true generators and visible names. Joining
these clauses yields the least monotone extension of the table. The
dual construction uses false rows. [Normal](Normal.lean) prunes dominated
rows, then redundant literals in each clause. [compact_optimal](Compact.lean)
proves minimum clause count **and** minimum total literal count among
equivalent positive forms in that direction over the reduced vocabulary.
It compares full term functions. A different completion outside the
premise, a factored expression or a different solution can be smaller.

For a least solution in the branching case, [Envelope](Envelope.lean)
tries forcing each cell false. The cells that must remain true form the
intersection of all satisfying tables. [best_iff](Best.lean) proves that
a global least solution exists exactly when this table satisfies the
comparisons, with the vacuous case handled separately. Duality gives
the greatest-solution test.

## Sharp bounds on failure

A [blocker](Blocker.lean) is a list of premise rows on which no scoped
tuple passes all goals. The premise must be feasible for a blocker to
refute existence in the lattice models. The results below bound the
size of a smallest blocker. They are existence proofs. The executable
solver returns `none` on failure.

| Case | Rows sufficient | Proof |
|---|---:|---|
| Independent outputs | 2 | [pair_blocker](Independent.lean) |
| Horn in either direction | M+1 | [small_blocker](Blocker.lean) |
| Freeze at most k of M cells to reach Horn, k ≤ M | 2^k (M−k+1) | [budget_blocker](Budget.lean) |
| Unrestricted | 2^M | [blocker_iff](PinnedBlocker.lean) |

A Horn refutation contains a chain of forced repairs and a final failure.
Keep one source row per used comparison. For frozen cells concatenate
one such core per assignment.

[Double.tight](Tight.lean) attains the third bound for every k and
M = k+n. Start with a [path](Chain.lean) of n hidden bits from true to
false. Public selectors enable at most one implication per row. All
n+1 steps together contradict one another. Missing any step allows a
[constant solution](Sharp.lean) that changes at that gap.

Each [doubling](Double.lean) adds one hidden bit h and one public bit x.
Replace every comparison L ≤ U by

    L ⊓ (h ⊔ x) ≤ U ⊔ (h ⊓ x).

A row enforces the old comparison just when h and x differ. The hidden
bit has empty scope and there are no generators. It is therefore constant.
Both classes of rows must separately refute the old task. Each doubling
preserves the number of comparisons. Starting with n = 0 gives **one
comparison of 8k+6 tree nodes requiring 2^k rows**. For n positive,
[Double.minimum](Tight.lean) proves that the cover search really needs k
pins even after trying both directions.

## Replay

Run the following from the repository root.

```sh
cd lean
lake build InvarGenT.Multi
lake env lean --stdin <<'LEAN'
import InvarGenT.Multi
open InvarGenT.Lattice.Multi Controls
#eval (splitTask true).report .finiteJoins 0 .high
#eval ((splitTask false).solve .finiteJoins).isSome
#eval ((partition.solve .pairs 1).isSome, (partition.best .pairs .low).isSome)
#eval ((Double.family 1 2).plan 2).map (fun q => q.2.length)
#eval ((Switches.network 40).inputRows, (Switches.network 40).projectedCells.length,
       (Switches.network 40).sparse.rules.length)
#eval ((Switches.network 40).solve .finiteJoins).isSome
#eval ((Prefixes.task 6).solve .finiteJoins).map fun t =>
  (Prefixes.total t 6, (unique ((Prefixes.task 6).hidden.flatMap (fun x => Task.nodes (t x)))).length)
#eval coupledResult .low
#eval coupledResult .high
LEAN
```

The split task returns 2 ↦ v0 and 3 ↦ v1. Hiding input 0 makes it fail.
The partition returns `(true, false)`. The cover has size two. The
40-switch example produces 123 candidate rows, 41 cells and 82 rules,
then fails as required. Its global product would have 2^40 rows.
The prefix task returns `some (37, 12)` for the two sizes.

### The coupled OCaml regression

[Coupled.interval](Coupled.lean) classifies every solution of
[req2](../../../src/LatticeLogicTest.ml#L530). The two bindings satisfy

    A ⊔ B ⊔ C ≤ h₁ ≤ U ⊓ V      h₂ = D.

[Prime](Prime.lean) derives the interval by testing the least point
containing a generator and the greatest point excluding one. Both
endpoints work and they differ. The regression's comment anticipates
the three-way join, but the seven comparisons also admit the two-way
meet. `Coupled.computes_greatest` proves that `Task.solve` selects the
upper endpoint up to semantic equality.

[ForcedJoin](ForcedJoin.lean) adds a comparison that refers to both
outputs and contains no closed three-way join.

    h₁ ⊓ h₂ ≤ A ⊔ ((B ⊓ h₂) ⊔ C)

Now h₁ must equal A ⊔ B ⊔ C in every model. The largest Boolean point
missing A, B and C already has D. Monotonicity excludes h₁ at every
point missing those three. [JoinDepth](JoinDepth.lean) shows why one
layer of joins cannot suffice even with arbitrary meets. At that
negative point, any false leaf can cover at most one of three positive
test points. Each join can at most double the coverage.

The shell pipeline passes all three Lean-generated tuples as data to
the production implication kernel and the independent checker. Run
from the repository root with OCaml, Dune, ocamlfind, num and Z3.

```sh
dune build src/invargent_shared.cma
(cd lean && printf '%s\n' 'import InvarGenT.Multi' \
  '#eval InvarGenT.Lattice.Multi.Coupled.replay' | lake env lean --stdin) |
  ocaml -I +unix -I "$(ocamlfind query num)" \
    -I _build/default/src/.invargent_shared.objs/byte \
    unix.cma nums.cma _build/default/src/invargent_shared.cma \
    lean/InvarGenT/Multi/replay.ml
```

[replay.ml](replay.ml) requires acceptance of both endpoints for
`req2`, rejection after dropping C or V, and acceptance of the tuple
found by OCaml. It requires the join to pass and the old meet to fail
on the stronger test. It also reports the outcome of bounded search.

At this revision the OCaml search returned (U ⊓ V, D) for `req2`.
It returned `None` on the stronger test at the default pool limit of
256. Appending `1024` after `replay.ml` repeats the stronger search
with the larger pool. It found (A ⊔ B ⊔ C, D) and both checks passed.
These are observations on this example. The formal lower bound on
join depth does not predict the pool position of a witness.

This is a Lean reference procedure for conjunctions of lattice
comparisons. It does not verify [find_witness](../../../src/LatticeLogic.ml#L736),
which takes a shared scope and uses bounded term pools and search steps.
The Lean solver also checks constant goals when there are no hidden
names. The OCaml helper returns an empty substitution immediately in
that case. The cross-check exercises the two coupled examples. The
formal checker theorem concerns the Lean symbolic model of equation
pinning.
