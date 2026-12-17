# Synthesizing answers by equations

From the Lean project directory, try the four [sample problems](Raw.lean).

```sh
lake build JCA.Decision
lake env lean --stdin <<'LEAN'
import JCA.Decision
open JCA.Decision.Syntax.Demo
#eval early.solve
#eval late.solve
#eval proper.solve
#eval testsOutput.solve
LEAN
```

The first two ask an output to return v when h = f(v,a). In the first,
the output precedes v. It can copy h or build around h, but cannot extract
its left child. The result is `no`. In the second, v comes first. The solver
returns the equation assigning v to the output.

A [problem](Interface.lean) has four fields. List the arity of each symbol,
then the quantifier of each coordinate (`true` for universal), then the
premise and conclusion as lists of pairs of expressions. Variables and
symbols are numbered separately from zero. The signature must have a
constant. [Parsing](Syntax.lean) rejects undeclared names and wrong
arities. A [one-symbol signature](Signature.lean) with a constant gives
the empty answer on all well-formed problems.

* `Problem.invalid_iff` characterizes malformed inputs.
* `Problem.answer_iff` equates success with existence of a prefix-valid
  answer by equations. `Problem.solve_correct` also checks the returned
  equations themselves. The search can always use just the original names.
  Answer existence allows arbitrary auxiliary parameters.
* [Kernel checks](Examples.lean) exercise both acceptance and rejection.
  They include the [Round 20](../../../jca/agent-collab/round-20-one-branch.md)
  cases with a shared output and a shared initial datum.

## The general bound

[Comparison](Compare.lean) either finds identical terms, detects a clash,
or returns a binding with its path. [Unification](Solve.lean) checks for
cycles and applies that binding to the remaining system. A successful
trace gives an idempotent MGU. Each step on a solvable input removes a
variable, so the initial variable list supplies enough fuel. The verifier
rejects an inconsistent premise. Otherwise it checks the conclusion for
syntactic identity at the MGU.

[One](One.lean) first checks that premise and conclusion together have a
model. [Graph](Graph.lean) computes the least set of distinct subterms
covering both. With m such subterms and n coordinates, the
[shortening theorem](../Certificate/Written.lean) bounds output height by
(2n + m)(n + 1). [Enumeration](Enumerate.lean) gives each output only the
preceding universal names. [Search](Search.lean) tries increasing heights,
counting a leaf as one. `one_height` proves the first success minimizes the
maximum output height among successful term strategies. [Emission](Emit.lean)
omits equations copying inputs.

This is an executable decision procedure on finite nontrivial signatures.
It can enumerate enormous sets of trees. The output-height optimum concerns
the bounded procedure `one`. The dispatcher `run` also uses a separate
procedure that can return a taller strategy.

## Premises over initial data and inputs

[Inputs](Inputs.lean) selects the second procedure when every variable
in D is universal or precedes all universals. In particular, D can mention
initial existential data. `Active.solve_iff` needs a ground tree, two
distinct symbols and decidable equality on the symbols. It needs no list
of all symbols.

[Active](Active.lean) and [Frame](Frame.lean) characterize the active
assignments using an ordinary MGU μ of D. Every residual appearing in an
initial datum is fixed once that datum is fixed. The other surviving
input letters are **rigid**. All their ground assignments occur. The
problem becomes finding an image Y solving D and C together that fixes
these letters. At output i, Yᵢ must be constructible from whole earlier
inputs Yⱼ and ordinary constructors.

The second ordinary MGU ν solves D and C together. [Canonical](Canonical.lean)
restores the rigid letters after this unification. If ν maps rigid x to
the parameter q, q must be set to the letter x. A conflicting request or
a constructor at x fails the final check. Set all other parameters to one
ground tree. [Generate](Generate.lean) tries a whole input at each output
node before descending under a constructor.

[FastCases](FastCases.lean) and [Two](Two.lean) prove that this single
choice suffices for the two tractable cases of
[the three-block proposition](../../../jca/paper/sections/one.tex) (`prop:three-block`).

* For ∃*∀*∃*, every later output can use every rigid input. Initial data
  must be ground.
* For a monadic signature, each template has at most one leaf. A template
  retaining a rigid letter has the same value in every answer. The proof
  extends to interleaved branching instances when each intermediate output
  and each of its available input templates separately has uniform leaves.
  Within each such template either every residual is requested by a rigid
  letter or none is.

### Why a third unification can matter

In `proper`, the prefix is ∀h ∃y ∀r ∃z. The premise is h = f(r,f(r,a))
and the conclusion is y = f(r,z). Setting z to a fails. Copying h at y
forces z to be f(r,a), a proper subtree of h. Once r is available the
last output can construct this tree. Moving z before r makes the problem
unsolvable.

When the canonical choice fails outside the fast cases, [Prune](Prune.lean)
retains only residual values occurring under some input and grounds the
rest. [Origin](Origin.lean) shows that every remaining value containing
a rigid letter starts at a syntactic subterm of an input template.
[Plans](Plans.lean) and [Choices](Choices.lean) try copying a generator,
building under a constructor, or expanding a residual to one of these
subterms. One expansion layer suffices. Copy and expansion steps record
equations. A bare rigid letter cannot be built when every available
generator starts with a constructor, which prunes entire families of
choices.

[Resolve](Resolve.lean) unifies each surviving list of extra equations
together with D and C. Each term that was ground in the recorded solution
stays ground when the solver grounds the unrequested parameters. The solver reconstructs a strategy and checks all rigid letters.
No running-time bound is claimed for the tree unifier or these searches.

[Hardness](Hardness.lean) proves `true_premise_iff` for the conclusion-side
reduction of the three-block input-only lower bound: under one unused universal
input and an empty premise, answer existence is equivalent to satisfiability of
the conclusion constraint. Its `Controls` namespace checks satisfiable,
constructor-clashing, occurs-check, residual-grounding, and used-universal
instances against both `HasPrefixAnswer` and `Problem.solve`, and verifies
`certificateBound 3 4 2 = 122015` on the satisfiable instance's `Decision.written`
graph.

[Transfer](Transfer.lean) gives the signature change in
[the appendix](../../../jca/paper/sections/appendix.tex) (app:lower).
Each constructor becomes a pair of its tag and its argument list.
The decoder accepts arbitrary target trees in the argument positions.
It returns a dummy variable wherever it finds no matching frame.
The source signature can therefore lack constants. The theorem
`Hardness.transfer_iff` equates source unifiability with answer existence over
any target with a constant and a branching symbol.

## Several implications

[Common](Common.lean) applies the [joint depth bound](../Certificate/Pool.lean)
when one tuple must witness every premise. Relevance is still tested
separately. This also decides ordinary answer existence for jointly
satisfiable premises mentioning only universal inputs.

With independent witnesses, [Finite](Finite.lean) numbers the finitely
many used parameters of any tuple pattern without changing its relation.
[Semi](Semi.lean) searches at stage k over k parameters and height at most
k. A successful stage emits valid equations. `semi_iff` proves that some
stage succeeds exactly on positive instances. A negative stage gives no
general stopping rule. The [controls](Families.lean) show both the
difference between common and independent witnesses and the obstruction
from crossing premises.
