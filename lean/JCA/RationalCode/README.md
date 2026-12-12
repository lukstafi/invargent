# A fixed alphabet for rational monitor equations

`JCA.RationalCode.compile_iff` preserves answer existence for
`RationalWire.compile`. Its hypotheses are the wire compiler's
admissibility conditions and decidable equality of the input coordinates.

The alphabet has thirteen symbols. The five structural symbols stay
unchanged. Each indexed monitor constant becomes a unary wrapper carrying
its role and polarity. Its child is the index of the old letter, written
with two new symbols for zero and successor. No slot starts with either
of those symbols.

`transfer` proves the equivalence for any two rows over the monitor
alphabet whose slot pairs separate and whose encoded heads differ.
The proof works on pairs of rational observations. A numeral on either
side forces the same numeral on the other. Hence a common wrapper either
restores the same indexed constant or gives the same fallback atom.
Arbitrary ill-formed trees, including infinite codes, are allowed in
encoded models. The semantic decoder uses choice. The finite syntax
translation computes without it.

`written_bound` and `premise_bound` bound the number of written term
occurrences by the original count times `6 + 384 * n`, where `n` is the
length of the input coordinate roster. `pack_nodes` counts the additional
nodes used to collect a list of equations into one. These statements
measure output size only.

`Controls` checks shared wrappers, distinct decoded values, incorrect
wrapper roles and impossible numeral changes. Run
`lake build JCA.RationalCode` from the Lean directory.

The [three-symbol variant](Compact/README.md) uses binary indices.
`Compact.reduction_sreu` connects its four equations directly to
simultaneous rigid E-unification.
