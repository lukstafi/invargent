# Word equations and monadic joint abduction

Run `lake build JCA.Words` in `lean/`. The declarations below live in
`JCA.Words`. The [monadic theorem](../../../jca/paper/sections/monadic.tex) (`thm:monadic`)
and [appendix proof](../../../jca/paper/sections/appendix.tex) (`app:monadic`) give
the lower reductions. The last section here supplies a separate tool for
the reverse direction.

## From words to implication families

[System](System.lean) writes each side as a list of letters and unknowns.
A substitution maps each unknown to a possibly empty word. The type of
unknowns can be infinite. Only occurrences in the input generate names.

* [reduction](Reduction.lean) proves that `compile es` has an answer iff
  the system `es` has a solution. The letters are the unary symbols of a
  ranked signature with a constant `a` and a unary symbol `g`. Every
  arity is at most one. [empty_reduction](Reduction.lean) handles the
  empty alphabet separately.
* [ThreeSAT.jca_reduction](ThreeSAT.lean) uses one unary symbol. A variable
  and its complement concatenate to `g`. Their words must be `g` and the
  empty word in some order, even if more letters are available. Each
  clause concatenates its three literals to `g` followed by a slack word.
  Repeated literals and empty formulas are allowed.
* [Single.reduction and Single.three_sat](Single.lean) give the same
  equivalences with exactly one equation per premise and conclusion.
  Each equation has at most three term nodes in total (`Single.size`).

Answers have the [projected equation semantics](../Answers.lean). Every
premise needs a witness in the answer relation. Every such witness must
satisfy its conclusion. The witnesses may differ between rows.

[Normalize.normalize](Normalize.lean) gives each suffix of each side a
name. For example, `U g V` produces the four values `u g v`, `g v`, `v`
and the empty word. One gate per occurrence computes a suffix from the
next one. A final copy gate compares the two completed sides.

[Rows](Rows.lean) reserves two markers `h,k`. Two witness rows require
the pairs `(a,g(a))` and `(g(a),a)`. The [singleton variant](Anchor.lean)
uses the four witnesses `h=a`, `k=a`, `h=g(k)` and `k=g(h)`. Each marker
changes its root symbol, so it must be a bare parameter. The parameters
are distinct because a finite tree cannot equal its own proper subtree.

For each word unknown, the copy `y` at marker `h` has a private coordinate
`z`. The rows `h=g(z) ⇒ ⊤` and `y=z ⇒ h=a` force `y=w(h)` and
`z=w(a)` for some word `w`. [Marker](Marker.lean) forces the occurrence
of the marker in `y`. [Auxiliary](Auxiliary.lean) rules out a variable
leaf in `z` by changing the terminal constant of each parameter value to
`g(a)` in a witness for `y=z`. The equal words would stay equal while
`h=a` would fail.

[Model](Model.lean) checks that equating the markers synchronizes the two
copies. A product `UV=W` then needs just `h=Vₖ ⇒ Uₕ=Wₖ`. Cancelling the
tree assigned to `k` on the right reads back the product.

## Which answers exist?

[solutions and answer_eq](Correspondence.lean) put projected answer
relations in one-to-one correspondence with word solutions modulo the
values of unused names. [Batch.disjoint and Batch.maximal](Relations.lean)
show that distinct answers share no instance and each is maximal under
inclusion. [principal_iff](Correspondence.lean) says a principal answer
exists exactly when the system has one solution on its support.
[Single.solutions_iff](Relations.lean) transfers the same relations to
the singleton variant.

Even the two rows `h=g(z) ⇒ h=h` and `y=z ⇒ h=a` alone have infinitely
many maximal answers. They force a bare marker without separate marker
rows. [Infinite.classify](Infinite.lean) lists all answer relations as
`(h,y,z) = (t,w(t),w(a))`, one relation per word `w`, with `t` arbitrary.
[Infinite.incomplete](Infinite.lean) proves that every finite list of
answers misses a maximal one.

## Output sizes

Let `L` count letters, `U` count occurrences of word unknowns and `M`
count equations. The compiler retains duplicate checks and coordinate
entries. This avoids an equality test on names. [Counts](Counts.lean)
and [Written](Written.lean) prove the exact sizes below for the original
two marker rows. One unit of written size counts one coordinate entry,
implication, equation or term node.

| Quantity | Word input | 3-CNF with N clauses |
|---|---:|---:|
| Coordinate entries | 2 + 8L + 12U + 16M | 2 + 216N |
| Implications | 2 + 11L + 16U + 23M | 2 + 296N |
| Written size | 18 + 75L + 112U + 152M | 18 + 2028N |

[Single.count](Single.lean) adds two implications. These are syntax
counts. The proofs leave machine running time, the complexity of solving
word equations and the NP-hardness of 3-SAT external.

## Compiling Boolean choices into word equations

[guard_iff](Guard.lean) takes an arbitrary CNF over Boolean variables,
equations each guarded by a literal and unconditional word equations.
Over an alphabet with two distinct letters the output is one ordinary
word system. It has a solution iff the CNF and the enabled equations can
be satisfied together.

[Switch](Switch.lean) encodes a literal by a word `p` and its complement by
`q`. The equations `pq=ab` and `qp=ab` allow only the two splits at the
ends. The equation `pa=ar` makes `r` the empty word when `p` is empty
and `ba` when `p=ab`. A clause requires the concatenation of its literal
words to start with `ab`.

To guard `X=Y`, write `X=UZ` and `Y=VZ`. Require each of `U,V` to
commute with both `p` and `r`. When the literal is true, a nonempty
remainder would have to start with both `a` and `b`. When it is false,
take `Z` empty. [GuardRead](GuardRead.lean) extracts the choices and
[GuardWrite](GuardWrite.lean) supplies all witnesses.

For `L` literal occurrences, `M` clauses, `G` guarded equations,
`E` plain equations and `T` original word tokens across both kinds,
[guard_count](GuardCount.lean) gives `3L + M + 9G + E` equations and
`13L + 3M + 32G + T` tokens. With decidable equality on names,
[Number](Number.lean) replaces each name by its first occurrence index.
The number of available indices is bounded by the token count.
`number_iff` and `number_count` preserve solvability and both counts.

[Controls](Controls.lean) checks satisfiable and contradictory clauses,
rejects `X = g X`, and shows why the two rows in `Infinite` need separate
witnesses. It checks both settings of a guard and exhibits a false
positive when the two switch letters coincide.
