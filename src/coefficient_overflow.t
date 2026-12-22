A coefficient too large for an int is [NumDefs.Coefficient_overflow]. The
num library's own conversions report it as a [Failure] that carries only a
string, so each file that calls one is listed here: [NumDefs] and the parser
test the range first, and [NumAbdBranches] hashes a large number as a string.
A handler that matched the string would add its file to the list too.

The check reads the text of the hand-written OCaml sources in [src] and
[src/search]. It looks for these conversions by name, so it does not see one
reached through an alias, nor another int conversion such as
[Num.float_of_num].

  $ grep -lE '(^|[^a-z_])int_of_(big_int|num|ratio)([^a-z_]|$)' \
  >   *.mll *.mly *.mli *.ml search/*.mli search/*.ml | grep -vx Parser.ml | sort
  NumDefs.ml
  Parser.mly
  search/NumAbdBranches.ml
