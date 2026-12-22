A coefficient too large for an int is [NumDefs.Coefficient_overflow]. The
num library's own conversions report it as a [Failure] that carries only a
string. Every line that names one of them is listed here, so a handler that
matches the string, or a new direct conversion, changes the list even in a
file that already has a line. [NumDefs] and the parser test the range first,
and [NumAbdBranches] hashes a large number as a string.

The check reads the text of the hand-written OCaml sources in [src] and
[src/search]. It looks for these conversions by name, so it does not see one
reached through an alias, nor another int conversion such as
[Num.float_of_num].

  $ grep -nE '(^|[^a-z_])int_of_(big_int|num|ratio)([^a-z_]|$)' \
  >   *.mll *.mly *.mli *.ml search/*.mli search/*.ml \
  >   | grep -v '^Parser.ml:' | sed 's/:[0-9]*: */: /' | sort
  NumDefs.ml: Some (Big_int.int_of_big_int n, Big_int.int_of_big_int d)
  NumDefs.ml: let j = int_of_big_int k in
  Parser.mly: then Big_int.int_of_big_int n, Big_int.int_of_big_int d
  search/NumAbdBranches.ml: match Num.int_of_num n with
