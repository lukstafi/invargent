# Finite observations inside rational trees

[Collapse.lean](Collapse.lean) gives a control for the original
[binary reduction](../../../jca/paper/sections/appendix.tex) (`app:binary`).
Interpret the same four equations over rational trees. **Every source
instance now has an answer.** Take the conjunction of the two conclusions.
Both rows can set each proof coordinate Y to Z and make Z the infinite
repetition of the requested first cell. Each slot equation has a constructor
at the root of its right side, so the resulting system has a rational
solution. `Collapse.negative` applies the argument to the two incompatible
goals x = a and x = b.

The repair uses ordinary coordinates for the data and both proof lists.
Each slot is a pin, an equation fixing one variable to a term with a
constructor at its root. A monitor checks each ordinary coordinate in both
observations. [Pins.lean](Pins.lean) defines the equations before wiring in
those monitors. It proves three facts needed by the construction.

* Each pin changes its head between rows.
* The two values together identify the pin, even if the marker payloads
  are infinite.
* Each value has an occurrence of the original atom at finite depth.

[Finite.lean](Finite.lean) embeds finite trees into rational trees over
a larger signature. `Finite` means membership in the image. In particular
it excludes fresh symbols below the root. In [Restrict.lean](Restrict.lean),
`restrict` takes a possibly cyclic joint derivation for two finite old
observations. Induction on the first observation makes the derivation
finite. Both observations at every slot leaf are old, so no monitor port
with a fresh symbol in either observation can occur.

[Generate.lean](Generate.lean) recovers finite binary terms from the
remaining derivation. [Observed.lean](Observed.lean) reads the original
row equations. That gives two witnesses. Relevance still quantifies over
**all** activations of each row.

[Trace.lean](Trace.lean) proves that each row has at most one activation
of this particular tuple. Its only parameters are the slots. A slot
cannot occur in a protected coordinate because the value of the slot
contains the coordinate as a proper subtree in the other row. Finiteness
is essential here. Once the checking slots have their fixed atom, the
other slots are determined in stage order. The two witnesses therefore
suffice for relevance.

[Transfer.lean](Transfer.lean) proves `transfer` and `finite_answer`.
The old observations required by `Witness` exist exactly when the source
has a finite solution, or equivalently when the original finite JCA
instance has an answer. [RationalWire](../RationalWire/Binary.lean)
connects the monitors to this statement. The transfer itself assumes
the two observations are finite and use the original alphabet.

Run `lake build JCA.RationalTransfer` from the `lean` directory.
