# Maximal public answers

`JCA.Maximal` computes every maximal answer above a supplied answer. It
also enumerates the global maxima by height. This addresses the last
question in the [FSCD conclusion](../../../jca/paper/sections/conclusion.tex)
for the [core problem](../../../jca/paper/sections/prelim.tex) and the
projection order of [round 42](../../../jca/agent-collab/round-42-maximal.md).

## Run the example

From `lean/` run

```sh
lake build JCA.Maximal
lake env lean --stdin <<'LEAN'
import JCA.Maximal
open JCA.Maximal JCA.Maximal.Example
#eval ((prunings seed).length, (Search.candidates seed).length, (pool U rows D C seed).length)
#eval (checked U rows D C a (JCA.Decision.Finite.emit U seed)).map List.length
#eval result.map fun P => (covers a P first, covers a P second, covers a P third)
#eval (Uniform.extend U rows D C a seed).length
#eval (Relax.improve U rows D C a (Ladder.P 12)).isNone
#eval match explain alphabet (Uniform.emit second) (Uniform.emit first) with
  | .inl _ => []
  | .inr g => List.ofFn fun i => (g i).nodes
#eval (several U rows D C a first [second]).length
LEAN
```

The [seed](Example.lean) is `x=z=s, y=f(s,s)`. The two implications ask
for `z=c` whenever `y=f(c,x)`, once for each constant `c=a,b`. Of 320
labeled prunings, the search generates 17 candidates and accepts seven.
[Three.lean](Three.lean) proves that precisely three maximal projections
contain this seed.

| Name | Equations with free private parameter p |
| --- | --- |
| `first` | y = f(z,p) |
| `second` | y = f(x,z) |
| `third` | x = z and y = f(p,p) |

The program returns `some 3` and identifies them in order first, third,
second. The stronger activation test leaves two. The local search finds
no improvement at depth 12. The separating row for first versus second
has tree sizes `[1,3,1]`. No answer can cover both seeds.
[Regression.lean](Regression.lean) and [Controls.lean](Controls.lean)
check positive and negative cases in the kernel.

## What the functions certify

`Above R T` means that every public row of T belongs to R.
[Order.lean](Order.lean) compares projections even when their presentations
have unrelated, possibly infinite types of private names. The stronger
side of [witness_iff](Witness.lean) supplies terms for the larger answer's
private names over the seed's public and private coordinates.
[explain_spec](Explain.lean) computes such terms or a counterexample row.

* [checked](Check.lean) checks the actual input equations, including the
  initial universal moves for all private names. [Private.lean](Private.lean)
  shows why the MGU must give those inputs distinct bare coordinates,
  disjoint from the public universal inputs.
* [maximize](Equations.lean) takes any satisfiable seed projection. It
  returns `none` exactly for an inconsistent seed and `some []` when no
  admissible extension exists. Each emitted equation system is prefix
  valid. [Basis.exact_list](Patterns.lean) identifies membership up to
  projection with global maximality and containment of the seed.
  Every admissible extension lies below a member. The members are pairwise
  incomparable. A successful seed guarantees a nonempty list.
* [Plain.maximize](Plain.lean) handles ordinary JCA including zero rows.
  [Tail.lean](Tail.lean) treats private witnesses quantified existentially
  after the prefix. [Ranked.lean](Ranked.lean) handles the one-element
  algebra too, returning the empty conjunction for its unique answer.
* [several](Several.lean) computes common maximal extensions of a nonempty
  list of patterns or complete ground examples. [Join.lean](Join.lean)
  proves that anti-unification preserves exactly their common upper bounds.

For the main theorems supply an `Alphabet` with a ground tree and two
distinct constructor symbols, any prefix on `Fin n`, and a list covering
all implication indices. Repetition is harmless. Evaluation needs decidable
equality on symbols and seed names, and a decidable prefix. Only the global
stream requires a complete list of constructors. All trees are finite.
Designated parameters, restrictions on witness reads and syntactic escape
tests lie outside this statement.

## Why the searches stop

[Bound.lean](Bound.lean) bounds the height, nodes and parameter occurrences
of every generalization by the seed's height, nodes and leaves. The
[direct generator](Fast.lean) keeps a table of previously abstracted
subtrees. A cut either introduces the next fresh name or reuses a name
bound to the same subtree. [Front.lean](Front.lean) retains one representative
of each undominated projection. Tree expansion and exhaustive search can
be expensive. The proofs give no polynomial running time for this code.

To get just one maximum, [Relax.choose](Choose.lean) takes at most one
successful move per starting node. [Relax.step](Relax.lean) proves a
local test sufficient. Any strict extension permits abstracting a subset
of copies of one subtree with one new shared parameter. The intermediate
pattern inherits validity and consistency from below, relevance from above.
[LocalSize.lean](LocalSize.lean) counts the candidates exactly, including
the empty selection for each distinct subtree. With at most k copies of
any subtree in N nodes, one local search tests at most N · 2^k candidates.

[Stream.lean](Stream.lean) emits the global maxima of exact height k
once each. Every competitor has at most that height, so each finite stage
settles maximality. Empty stages give no exhaustion test.

## Two activation conventions

Ordinary consistency allows a different existential witness per row.
[Infinite.lean](Infinite.lean) proves the two-branch instance has a maximal
answer at each height m+3 and no finite dominating set. The
[rigidity proof](Rigidity.lean) needs just the first implication.

The alternative in [round 43](../../../jca/agent-collab/round-43-infinite-maxima.md)
requires each premise to activate at every private input. [Uniform.criterion](Canonical.lean)
shows exactly which residuals must then tolerate arbitrary values. A
residual with no bare public coordinate must have a private representative.
[Uniform.maximize](UniformMax.lean) implements the stronger search.
[Two.lean](Two.lean) proves that first and second are its only global
maxima for the two-branch instance. Even under this stronger requirement,
[SingleMax.lean](SingleMax.lean) computes an infinite antichain of maxima
for one implication on every signature with a constant and a branching
constructor. [NoCommon.lean](NoCommon.lean) constructs a falsifying row
in the anti-unifier of any two seeds in this family.

## How many ground rows force a seed?

[Columns.lean](Columns.lean) characterizes a nonempty sample whose
pattern upper bounds equal the seed's upper bounds. Every visible
parameter column must vary in root symbol. Distinct parameters must
give distinct columns. [PairSamples.lean](PairSamples.lean) recovers the
seed by anti-unifying just two ground rows whenever some constructor has
positive arity. One row cannot suffice for a nonground seed.

For m constants and no other constructors, [Optimal.lean](Optimal.lean)
proves that k positive rows suffice exactly when r + m ≤ m^k, where r is
the number of distinct visible parameters. [BitSamples.lean](BitSamples.lean)
uses the least k with r + 2 ≤ 2^k on any nontrivial alphabet. This binary
code gives the separating rows used by `explain`.
