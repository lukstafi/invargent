Place for TODOs/FIXMEs, especially if not expressed in other places. See README.md for broader-scope TODOs and source code for finer-scope TODOs and FIXMEs.

* FIXME: repeating `newtype` and `newcons` definitions should be errors.
* TODO: calibrate timeout parameters (number of iterations before forced exit from simple abduction, joint abduction etc.)
* TODO: more parsimonious use of parentheses in printing expressions and types.
* TODO: 'Update' and 'verify' modes of inference: use an existing `.gadti` file to provide a type annotation on the toplevel `.gadt` expressions. In update mode, if typechecking fails, retry without type annotation. In verify mode, check that the resulting type matches the interface type from `.gadti` -- is not less general. In update mode, regenerate the `.gadti` file.
* TODO: term abduction seems to no longer need alien premises. Rethink and remove.
* FIXME: missing `newtype` declarations should be errors. Do sort checking against declaration.
* FIXME: check consistency of the order of `w` variables throughout `NumS`.
* FIXME: optimize solved form of numerical inequalities by only storing GLB and LUB constants.
* FIXME: ater fallback, there is arity mismatch for parameters when computing verif_brs.
* TODO: fix problems with allowing min/max atoms with a constant as one of min/max arguments.
* FIXME: parsing of subtraction in types and expressions, e.g. "n - 1".
* #147 stage 2 should derive guard complements and witness integrality from the sorts. Keep the rational intermediate variables used by relaxation.
  The concrete-call check from #135 pins the `Integer` guard payload before projecting private witnesses. Its `Unavailable_key` regressions exercise non-point bands.
* #147 stage 3 should check floor bounds against the sorted corpus. The exact division fixtures expose calls that need a fractional quotient. Rounding belongs in the search, and the checker already enforces integer existence.
