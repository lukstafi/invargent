# From two JCA implications to one GADT match

Run `lake build JCA.Programs` from `lean`. The namespace is
`JCA.Programs`. The proofs cover the [FSCD source section](../../../jca/paper/sections/source.tex),
the [fixed-pair construction](../../../jca/paper/sections/two.tex) (`cor:fixed`)
and the [three small programs](../../../jca/paper/sections/appendix.tex)
in the appendix.

The match has two clauses and no recursion.

```ocaml
function K1 w -> U1 w | K2 w -> U2 w
```

[Fixed.executable](Executable.lean) starts with a finite system of rigid
equations with ground hypotheses. It proves

```lean
Core.Inhabits (Fixed.compile M) Core.binary Γ inv ↔ ∃ d, M.Solves d
```

The left side asks for one type pattern. Every ground instance must type
the match in the [InvarGenT rules](../../InvarGenT/Generation.lean).
Each clause must have a binding at some instance. The two instances may
differ. Liveness here concerns type indices. The proof never asks for a
runtime value of the abstract field type.

## The four implications

[Compile.lean](Compile.lean) takes two rows `D i ⇒ C i` over a ranked
signature and a finite list of variables with no repetitions. Each
`D i ∧ C i` must have a ground solution in the original signature. An
answer already supplies this condition. The constructor declarations come
from two [unification runs](Residual.lean) per row. The first solves
`D i` and keeps precisely its residual variables β. The second solves
`C i` after that substitution and keeps the residual variables γ of β.
The two substitutions determine the result of `K i` and the argument
of `U i`. The answer may use all declared type constructors including
T, E₁, E₂, R and the function arrow.

[Prefix.lean](Prefix.lean) orders the variables as in the thesis normal
form. Both argument and result precede the two universal blocks.

```text
∃ δ₁ δ₂ α′₁ α′₂   ∀ α₁ β₁   ∃ γ₁   ∀ α₂ β₂   ∃ γ₂
```

[Match.lean](Match.lean) generates the fit and body implications of
Tables 3.6–3.8 in that order of quantification. The fit equation says
`T(α′ᵢ) = δ₁`. Opening Kᵢ supplies the equations on αᵢ and βᵢ. Passing
the field to Uᵢ equates the two Eᵢ types and requires `R = δ₂`.
`Program.Solution` requires validity under the prefix, relevance and
preservation of every satisfiable premise, as in Definition 3.5.
`Program.sat` proves all four premises satisfiable before imposing a
solution. `Program.live` then extracts an opening and a successful body
for each case.

[Compiles.raw_equations](Translation.lean) proves the translation on
written conjunctions, allowing auxiliary variables and projection.

```lean
HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer (P.embed D) (P.embed C)
```

* [Compiles.accepted](Forward.lean) constructs an answer with the given
  argument indices and result R. The [prefix strategy](Install.lean)
  copies each γ from its earlier β.
* [Compiles.exact_argument](Translation.lean) recovers the whole argument
  relation of any solution. [Program.arbitrary_opening](Extract.lean)
  lets us choose the universal values afresh while preserving both
  δ₁ and δ₂. This uses the [presentation criterion](../Presentation.lean).
* [Core.correspondence](Correspondence.lean) preserves the complete
  relation of argument and result pairs in both directions. Shared
  parameters retain their correlations even at instances where neither
  constructor opens.

[Core.expr](Core.lean) builds the two-arm `InvarGenT.Expr.abs` with two
constructor patterns and two constructor applications. [Core.encode](Codec.lean)
embeds the declared type signature injectively in `InvarGenT.Ty`.
[Core.decompose](Scheme.lean) forces the outer arrow and
[Core.domain](Typing.lean) forces T at the argument. `Core.exact_type`
requires R whenever a case applies. With tests `x = y` and `x = z`
and empty conclusions, [T(p,R,R) → p](VariableResult.lean) has every
ground type among its results. Both clauses open at p = R.

[Core.accepted_iff](Controls.lean) compares all ground instances with
the generated formula under `Formula.Valid`. The quantified type
parameters range over trees of the declared signature. The ground
judgement uses `Typed inv false` in any ambient environment.
The model covers this match form and its declarations. It leaves parsing,
OCaml inference heuristics and the runtime of the checker outside the proof.

## A fixed match with one ground input

The general compiler `prepare` chooses witnesses and unification runs
classically. The [executable compiler](Explicit.lean) uses the particular
shape of the [binary reduction](../Instance/README.md). Each K copies
the data and proof coordinates and fills the slots. Each U copies the
data and the proof tails, then adds one cell for each active goal.
[Enumerate.lean](Enumerate.lean) computes the arities from finite covers.
This version uses decidable equality on goal names, constants and
variables. [Smoke.lean](Smoke.lean) runs the compiler on a control with
83 indices, 9 field parameters and 6 consumer parameters.

[Fixed.Pin.interfaces](Executable.lean) fixes a source system M and a
variable x. For every ground tree w the following four tests are
equivalent to `∃ d, M.Solves d ∧ d x = w`.

| Test | Where w enters |
| --- | --- |
| [Fixed.Pin.fixed](Pair.lean) | One position in one conclusion of a binary pair |
| [Fixed.Pin.premise](Premise.lean) | One position in one premise of another binary pair |
| [Fixed.Pin.matchOf](Pin.lean) with `Typable` | One ground subtree of one consumer declaration |
| [Fixed.Pin.match_iff](Pin.lean) with `Core.Inhabits` | The same declaration in the typed match |

[Pin.word](Word.lean) is injective. [Pin.linear](Linear.lean) bounds its
written tree size by a constant times the number of input nodes. The
[one-hole context](Context.lean) in [Pin.at_blank](Blank.lean) locates
the entire code in U₁. `K_fixed` and `U_fixed` keep every other index
term unchanged. [Select.lean](Select.lean) checks a concrete family
that accepts exactly one input.

Moving a conclusion blank to a premise works for **any** finite binary
pair of this shape. Suppose the first conclusion is `L = R[w]`. Introduce
q and let X pack all the old variables. Add `q = f(R[w],X)` to the first
premise and replace its conclusion by `q = f(L,X)`. Add `q = a` to the
second premise. The two roots force q to be a parameter. Its first-row
value strictly contains every old variable, so the occurs check keeps
the parameter out of them all. [Pair.product](Premise.lean) proves that
every new answer is a product of the old instances with the unrestricted
q coordinate. [Shift.lean](Shift.lean) packs each side as one equation.

[Program.avoid_result](ReplayResult.lean) also sharpens the result-type
statement for the hard family. Recomputing the slots gives a matching
instance in which every parameter avoids R. So no parameter alone can
serve as the result. [Core.only_result](AllResults.lean) forces the
literal result pattern R, even at arguments where no case applies.
`Compiles.only_result` gives the same conclusion for projected equations.

[Halting.uniform](../Halting/Rigid.lean) represents tape languages by
[finite rigid systems](../Chains/README.md). [Halting.inhabits](../Halting/Programs.lean)
then gives the equivalence with live typing. The proof leaves the running
time of the reductions open.

## Examples and controls

The replay declarations use the common alphabet A, B, F, M.
The proofs compare the inferred types printed in the appendix with
the mathematical typing relation.

* [Payload.two_schemes](PayloadCore.lean) types both field-returning
  schemes. [Payload.no_principal_equations](Payload.lean) rules out any
  sound common generalization by projected equations. Three required
  instances force a fourth that violates the first arm.
* [Extension.distinction](Extension.lean) proves the signature warning
  for every monadic signature with two distinct constants. One equation
  cannot pin both parameters there. In the match the arrow suffices.
  [Program.extension](Chains.lean) proves equivalence for the original
  binary signature with one constant and one binary constructor.
* [Core.Controls](Controls.lean) accepts and rejects closely related
  rigid systems. Without liveness, every generated binary match with
  at least one goal has a vacuous typing at every result type.
* [Example43.inferred_ok](Example43.lean) verifies the reported
  `T(a,F(b,a),b) → R`. [Alternatives.lean](Alternatives.lean) shows
  that `T(a,F(b,c),b) → R` is strictly more general. The reported type
  and `T(a,F(b,b),a) → R` have no common sound generalization by
  equations. The replay uses separate E₁ and E₂ as in the translation.
  The appendix prints a shared E in this example.
* [Slot.principal_scheme](Principal.lean) proves that the reported
  `T(a,F(A,b),b,F(A,b)) → R` contains every instance of every live
  scheme. `principal_solution` covers the raw constraints.
  Changing only the second consumer from `y = u` to `y = z` would
  force a finite tree `z = F(A,z)`. [Slot.rejected](Rigidity.lean)
  proves that no live scheme exists. Both slot programs keep all four
  indices from the appendix.
