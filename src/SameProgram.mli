(** Whether inference has kept the program that the user wrote.

    The checker proves that the clauses of the annotated program are typed. It
    does not know which clauses the source had. This module compares the two
    programs, so that a clause which inference lost, repeated or exchanged is
    not accepted.

    Compared, in the order of the source: definitions with their [test]
    clauses, and in them every expression, clause, pattern and guard. An
    expression that inference adds passes only if its shape shows that it
    changes nothing: the implementation lists the shapes. Locations are compared
    too, so a copy differs from its original. No name and no location excuses a
    difference.

    Not compared: types, schemes and witnesses, which [Contract] and
    {!Checker} judge, declarations, and documentation comments. The parser's
    own expansions, as of [if] and of or-patterns, are part of the source here.
    The OCaml export comes later, and leaves out clauses of its own.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

(** Compares the parsed program with the one that inference made of it. The
    result is the number of visits to expressions, those of the additions
    included. It is at most the number of expressions in the two programs.
    Patterns are compared on top of that, and where inference takes a value
    apart, the names of its parts are sorted.
    @raise Defs.Changed_program at the first difference, with its place in the
    source. *)
val check : Terms.struct_item list -> Terms.annot_item list -> int
