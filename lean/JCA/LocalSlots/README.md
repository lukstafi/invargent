# Finite profiles for local constructor indices

This answers the question about combined restrictions in the
[Restricted guide](../Restricted/README.md). The question comes from
[the source section](../../../jca/paper/sections/source.tex).

Fix three numbers. There are at most **k old symbols**, each of
**arity at most p**. Each index term in K or U has **height at most d**.
Leaves have height one. For each of the four constructor declarations,
a variable may repeat inside one index but cannot occur in two different
indices of that declaration. Call this last condition `NoCross`.

**For each fixed triple there is a finite table deciding live typability
and producing a scheme when one exists.** [fixed](Fixed.lean) states
the result for the executable [query](Query.lean). The arities of the new types
T and Eᵢ can still grow without bound. So can the number of quantified
variables. After checking unused field indices, a finite-state machine
can read the public indices one at a time.

The general result allows declarations outside the image of the
paper's two MGUs. Within that image, each parameter occurs as a bare
index. A second occurrence would violate `NoCross`. The earlier
[linear solver](../Restricted/Image.lean) therefore applies at any
height. We also show [below](#returning-to-the-original-jca-signature)
that the translation preserves existence over the original alphabet.

The result is **nonuniform**. An executable sequence of finite tables
eventually stops changing, at a stage common to every program in the
class. At any earlier stage the positive answers are already sound.
The proof supplies no general test for having reached the last change.
A computable choice of a sufficient stage, even with just one bound
varying, would decide ground-hypothesis SREU.

For **linear** tuples, where even repetition within an index is
forbidden, there is an explicit sufficient stage. With one binary
operation and two constants, the least multiplicity cutoff is doubly
exponential in d. The number of states needed by a deterministic reader
of profiles is triply exponential. The lower bounds already hold for
the residual declaration form used by the paper's translation.

## What the machine reads

The [program](../Programs/Declaration.lean) is
`function K₀ w → U₀ w | K₁ w → U₁ w`. Its declarations have the form

```
Kᵢ ∶ ∀ β. Eᵢ(β) → T(Kᵢ(β))
Uᵢ ∶ ∀ γ. Eᵢ(Uᵢ(γ)) → R
```

A scheme T(Q) → R has to work at every substitution over the expanded
signature, including the arrow and the new type constructors. Each arm
must open at some substitution. The two substitutions may differ.
[Equivalence.raw](../Restricted/Exact.lean) relates the full InvarGenT
core judgment to the four prefixed implications. [Accept](../Restricted/Semantics.lean)
suffices for existence even when more general result patterns are possible.

* For a field variable β absent from Kᵢ, Uᵢ(β) must be a bare variable.
  At a live opening one can reset that field to R. It then fails any
  old constructor test. [Clear](Hidden.lean) checks these fields.
* For each public slot x, take the four patterns
  `K₀(x), K₀(U₀)(x), K₁(x), K₁(U₁)(x)`. Number the variables of each
  pattern independently, preserving repetitions within that pattern.
  This gives its [profile](Profile.lean). The composites have height at
  most 2d. [finite](Finite.lean) places every profile in a finite list.
* In arm i all the initial tests Kᵢ must hold for one common substitution
  of Q. Whenever they all hold, the same instance of Q must pass **all**
  the final tests Kᵢ(Uᵢ). [split](Split.lean) lets us check the patterns
  one slot at a time. The declaration variables of different slots are
  disjoint. The **scheme parameters** can link any number of slots.

The machine reads the profile sequence from right to left. Its finite
state bound applies after the `NoCross`, height and hidden-field checks
and profile extraction. These preprocessing steps, and the space for
writing the result, are outside the state count.

## Why the table is finite

A [packet](Packet.lean) records a profile and a scheme term at each
position. All scheme terms use one numbering of their parameters.
To reuse a packet, the requested profiles must have the same support
and at least the recorded multiplicities. Keep each recorded term
once and copy the first one for any additional occurrences. The
copies repeat tests already present, with the same parameters.
Discarding an entire profile could remove a premise test.

The old index alphabet stays fixed while T and the Eᵢ change arity.
[save and load](Wire.lean) store terms over the old alphabet plus one
constant and one binary operation. They use a binary spine for the
arguments of each new constructor. The constant reloads as R and the
binary operation as the arrow. This coding can identify symbols.
[carry](Transport.lean) uses non-erasure and the
[unification trace](../Branching/Frames.lean) to preserve validity even
at substitutions with no source encoding.

Thus the positive multiplicity vectors are upward closed at fixed
support, among programs passing `Clear`. [Dickson.basis](Dickson.lean)
gives a finite basis, with one [witness packet](Basis.lean) per chosen
program. Several useful consequences follow.

| Theorem | Consequence |
| --- | --- |
| [finite_threshold](Threshold.lean) | Counts above a common finite cutoff can be clipped. |
| [Machine.finite_reader](Reader.lean) | A deterministic finite reader suffices. [Machine.step](Machine.lean) increments saturated counters. |
| [finite_vocabulary](Vocabulary.lean) | All positive queries have schemes assembled from the same finite list of terms. |
| [Ranked.uniform](Ranked.lean) | A single bound on scheme height works across **all** old alphabets satisfying k and p. [search](Height.lean) enumerates the actual program signature up to any given bound. |

## Running and learning

Build with `lake build JCA.LocalSlots` from `lean/`. Import
`JCA.LocalSlots` and open `JCA.LocalSlots`. The executable checks use
decidable equality on the relevant finite types.

Start with [Cache.empty k p d](Remember.lean). Supply a candidate tuple
Q with `c.remember P symbols Q`. It verifies the portable certificate
before retaining it. [Cache.remembers](Remember.lean) proves that a
successful tuple suffices for a future hit on the same program. The
same table can answer other queries. The two-target example in
[Smoke](Smoke.lean) learns from a program with two donors, then
synthesizes a scheme for five donors.

```lean
import JCA.LocalSlots
open JCA.LocalSlots JCA.LocalSlots.Smoke

def demo := (Cache.empty 4 2 2).remember (PinsP 2) (Colours.alphabet 2)
  (examplePins.scheme 2 (Nat.le_refl _))

#guard match query demo (PinsP 5) (Colours.alphabet 2) with
  | .found q => JCA.Restricted.check (PinsP 5) q
  | _ => false
```

`query c P symbols` checks all three bounds and `NoCross`. It returns
`.outside` for unsupported declarations, `.miss` for an in-scope miss
and `.found Q` for an inferred tuple. The [certificate](Query.lean)
theorem verifies every hit in both core typing and raw solution form,
even for a partial table. Only a complete table permits reading a miss
as a negative answer. For each fixed triple [Cache.train](Query.lean)
eventually gives such a table.

The lower-level interfaces separate recognition, assembly and training.

| Entry point | Use |
| --- | --- |
| [Packet.check](Validation.lean) | Verify a portable positive certificate once. Unify Q with all initial tests and match the final tests against the refined tuple. |
| [Machine.run table P](Machine.lean) | Check hidden fields, scan the profiles and test for a fitting packet. |
| [solve P table](Solve.lean) | Produce the scheme indices from a trusted table. [Learn.sound](Queries.lean) needs valid packets and `NoCross` for positive answers. |
| [replay P table](Solve.lean) | Try fitting packets from an arbitrary cache. Recheck the actual scheme before accepting, even without `NoCross`. |
| [Learn.stage syms ps n](Train.lean) | Train on the chosen finite list ps of profiles. [Learn.converges](Converge.lean) works for any such list. |
| [Ranked.train k p d n](Compiler.lean) | Train at stage n over one common alphabet. [Ranked.number](Codes.lean) assigns a symbol number at the correct arity. |

The [learner](Candidates.lean) bounds packet length, term height and
parameter names by an increasing budget. It checks a packet only when
earlier examples do not cover it. [Packet.forward](Forward.lean) and
[Packet.use](Bridge.lean) justify the certificate in future signatures.
Dickson's lemma applies even to checked packets containing profiles
that never arise from a declaration. Once the learner covers a finite
basis of all checked packets in its profile list, no future proposal
can change the table.

[Ranked.enough, Key.correct and Key.exact](Compiler.lean) give one table
for the fixed triple, shared across ranks and symbol names. Use
`key.run P table` to decide and `key.solve P table` to synthesize.
The decoder interprets any otherwise unused symbol by a
[non-erasing spine](Decode.lean). [Key.early](Compiler.lean) returns the
core typing and a solution by scoped equations in the original
signature, including the two consumer instantiations. Before convergence
a miss only says that the table has no witness yet.

[Smoke](Smoke.lean) checks small positive and negative programs,
a failed parameter merge, reuse at larger arities, a nonlinear
declaration outside the earlier solver, and a failing hidden field.
`Smoke.all_queries` verifies one packet for every number of donors in
its family. `Smoke.converged` certifies stage two for a single profile.

## Returning to the original JCA signature

The general [translation](../Programs/Translation.lean) compares source
typings with JCA answers in an alphabet extended by the datatypes and
the arrow. [An example](../Programs/Extension.lean) shows that this
distinction can change answer existence.

[Old.prepared](Prepared.lean) removes the qualification for
`NoCross` declarations at **every height**. When both rows of D and C
are individually feasible and their two-MGU translation is separated,
the raw prefixed constraints have an answer exactly when D and C have
an answer over the **original** alphabet. A finite roster of symbols
suffices. The library's [prepare](../Programs/Compile.lean) chooses the
MGUs noncomputably. The executable solvers start with the resulting
declarations. More generally, [Old.inhabited_translation](Inhabited.lean)
handles any separated declarations compiling D and C when the old
alphabet admits a ground tree.

For an inhabited alphabet with at least two distinct symbols,
[Old.scheme](Conservativity.lean) verifies the correspondence for
each original scheme, even before imposing separation. Separation
then suffices to eliminate the new symbols from the inferred indices.

* If an old symbol has arity at least two,
  [Old.branching](OldSignature.lean) folds all new constructors into
  old binary spines. Non-erasure suffices even with cross-slot sharing.
* Otherwise [Old.monadic](NoExtension.lean) shows that `NoCross`
  implies linearity. Every successful tuple can be trimmed to a cut
  of the overlay of the two final tests. A cut can only retain old
  constructors and introduce parameters. This can replace a scheme by
  another one with a different instance relation.

[Old.raw](NoExtension.lean) gives an analogous statement for arbitrary
separated declarations. It uses their original K and U patterns
directly and needs no source equations D and C. Here the alphabet
hypothesis matters. In [Singleton](Singleton.lean), demanding a at
an unused field index is vacuous over the one-element old universe
and fails over the enlarged one. This example cannot be the literal
output of the two MGUs.

## The linear subclass

When just the K tuples are linear, one can bound the number of scheme
parameters independently of U. [Cap](Cap.lean) retains d layers of old
symbols in the two witnesses and replaces the remaining subtrees by R.
[Merge](Merge.lean) identifies parameters with the same pair of bounded
observations. Both arms still open, and identifying parameters only
shrinks the set of instances.

When the U tuples are linear too, [shorten](../Restricted/Synthesis.lean)
and [cut_bound](Overlay.lean) give height at most 2d for every stored
term. [Compression](Compression.lean) deletes duplicate pairs of a
profile and a term. Hence [Linear.cache](UniformLinear.lean) has an
explicit training budget. A second compiler, [Compile.table](Subsets.lean),
checks just the subsets of the finite grid of profiles and terms.
[Compile.exact_linear](Dictionary.lean) allows restricting that grid to
the profiles of interest. These enumerations can be enormous.

For the lower bounds, take a nullary pin a and N distinct ground targets
different from a. The [declarations](Pins.lean) have m donor slots.

| Slot | Initial test in arm 0 | Final test in arm 0 | Initial and final test in arm 1 |
| --- | --- | --- | --- |
| Each donor | a | a | wildcard |
| Target j | wildcard | a | target j |

Every target in Q must be a parameter, since its two values disagree
at the root. Different targets need different parameters. Each must be
the entire term of a donor, or it could change to R without disturbing
the first opening. [Pins.matching and Pins.raw](Matching.lean) prove
acceptance exactly for m ≥ N. [Samples](Samples.lean) counts distinct
targets when some repeat. [Words](Words.lean) supplies the residuals.

With b constants and one p-ary operation, the
[leaf colourings](Digits.lean) of a full tree of height d+2 give
N = b^(p^(d+1)) targets. A cutoff smaller than N confuses N donors
with fewer. For states, consider every subset of the targets.
[States](States.lean) distinguishes two subsets by prepending the
complement of one of them and N−1 donors. Including all targets forces
failure. Missing even one permits success. [Support](Support.lean)
also forces different packets for all 2^N supports.

[Linear.binary](LinearThreshold.lean) gives lower and upper cutoff
bounds for two constants and a binary operation. [Compile.binary](Cost.lean)
gives both bounds for the table and the reader. The upper formulas in
[Size](Ceilings.lean) count terms using
`trees p l v d = (l+v+1)^((p+1)^d)`. For fixed p and alphabet size l,
the profile and term counts are at most doubly exponential in d.
Taking subsets, or assigning a bounded count to each profile, adds
one exponential. These are state and table counts. They do not bound
the cost of each unification or the time to build the table.

## The uniformity boundary

[Rates.deep_iff and Rates.wide_iff](Rates.lean) turn a supplied
sufficient stage function into a Boolean test for
[finite rigid systems](../Chains/README.md). The first fixes four old
symbols of rank at most two and varies d. The second fixes five symbols
and height three and varies p. [Uniform](Uniform.lean) gives the
corresponding transfers for numerical bounds on the height of inferred
schemes. Applying the external undecidability theorem cited in
[the paper](../../../jca/paper/sections/two.tex) rules out such
computable functions. The Lean results prove the reductions.
They do not formalize that external theorem or the computability of an
arbitrary Lean function. In particular they give no impossibility result
for computing a multiplicity cutoff alone.
