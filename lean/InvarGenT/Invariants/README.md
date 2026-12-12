# Which witnesses can change a function's domain?

Suppose the checker knows that every `Packet n` satisfies `0 ≤ n`.
Under the local scheme `∀n. Packet n → Bool`, the checker may use the
bound on an argument. Under `Packet k → Bool` with a free local witness
`k`, a solver could choose −1 and excuse any body. The
[checker](../../../src/Checker.ml#L547) disables the rule in the second
case, including when an enclosing definition chose `k`.

The distinction matters for the [paper's claim](../../../doc/icfp27/sec-checker.tex#L103)
that a solver cannot choose indices to falsify a premise. The current
test fixes the argument facts **at each universal input**. A guard can
still change **which inputs the scheme admits**.

## A guard can select the inputs

Give `fun _ → assert false` the local scheme
`∀n [n = k]. Packet n → Bool`. The witness `k` occurs only in the guard.
At `k = 2` the packet from [the retry example](../Retry.lean) is a real
argument. At `k = −1` there is a scheme instance, and no argument value
exists in any heap covered by that signature.
[Examples.can_hide](Guard.lean) proves both statements. The checker
accepts the local declaration when the continuation ignores the function.
This is a choice of an empty domain. It gives no execution reaching the
assertion.

Moving the guard to an enclosing identity also works. Consider
`f : ∀n [n = k]. Integer n → Integer n` with the body
`fun y → let rec h : Packet n → Bool = fun _ → assert false in y`.
The local scheme of `h` mentions only the enclosing universal `n`.
[Examples.nested_control](Nested.lean) shows why inspecting just the
guard of `h` misses the dependency.

## Proofs

* [Syntax](Syntax.lean) and [Scope](Scope.lean) model type and integer
  variables, guards, shadowing and the two environments in
  [letrec_bind](../../../src/Terms.ml#L1084). `Scope.allow_iff`
  characterizes the checker's type test. Every name in the written type
  must be a generalized or enclosing universal name.
* [Scope.actual_premise](Premises.lean) follows any domain on the written
  arrow spine. For fixed universals, a real match supplies one set of
  binding types satisfying the argument and pattern facts under every
  choice of local and enclosing witnesses. It uses coverage and sound
  rounds from the [heap model](../Heap.lean).
* [Arrows](Arrows.lean) follows the literal arrows of the annotation.
  An ordinary let passes the annotation to its body. An application or a
  type variable stops the walk. [Block.checked](Block.lean) turns accepted
  obligations for a sequence of local recursive declarations into a
  realization with a typing derivation. [Block.safe](Block.lean) proves
  safety of visits under the same runtime hypotheses as the core.
  Changing erased scheme annotations preserves the trace. Safety uses the
  facts about real values and holds for **any** permission test.
* [Controls](Controls.lean) proves all three [regressions from issue
  80](../../../src/CheckerTest.ml#L786). Forgetting inherited witnesses
  admits the nested negative control. Disabling all invariant checks loses
  the positive control in which `∀n. Packet n → Bool` calls `need`.

## A sufficient test for the stronger claim

Keep the current type test. At each scheme guard on the path to the
definition, check whether any conjunct mentions both a witness and a
parameter generalized by that scheme. If so, disable the invariant
premises there. A definition's guard applies inside its right-hand side.
Its continuation inherits the new witnesses but skips that guard.

Why check conjuncts separately? A conjunct with no witness survives a
change of witnesses. A conjunct with no generalized parameter already
holds at the chosen witnesses because the checker requires some scheme
instance. [Scope.exchange](GuardSplit.lean) therefore combines the old
generalized arguments with the new witnesses.
[Examples.witness_only](Filtered.lean) shows the benefit. The conjunct
`0 ≤ k` cannot restrict `n` in `∀n [0 ≤ k]. Packet n → Bool`. The test
keeps the useful bound on the argument when its body calls `need`.

[Route.transfer](Route.lean) composes this argument through arbitrary
stacks of scheme quantifiers. `Route.no_hidden_arm` excludes a live
unguarded negative arm when permission succeeds. For a total pattern,
such as a wildcard or variable, `Route.no_vacuous_reject` also handles
the fallback without permission. [Examples.protected_nested](Nested.lean)
instantiates it with the real packet.

This test is a sufficient condition in the model. The OCaml rule has
not changed. A redundant equality can make the test conservative.
`Block` handles recursive bindings along the continuation with no further
recursive declarations in its leaves. `Route` abstracts the enclosing
scheme obligations, including descent into right-hand sides. It does
not model intervening control-flow guards or prove that the entire OCaml
generator implements this abstraction.

## Replay

From the repository root, run the Lean proofs with

```sh
(cd lean && lake build InvarGenT.Invariants)
```

The separate [OCaml control](guard-control.ml) checks ten verdicts with
the actual checker and Z3. As in the original regression, it constructs
the inferred local annotation directly. Surface parsing of that annotation
and its discovery by inference are outside the test.

```sh
dune build src/invargent_shared.cma
ocaml -I +unix -I "$(ocamlfind query num)" \
  -I _build/default/src/.invargent_shared.objs/byte \
  unix.cma nums.cma _build/default/src/invargent_shared.cma \
  lean/InvarGenT/Invariants/guard-control.ml
```
