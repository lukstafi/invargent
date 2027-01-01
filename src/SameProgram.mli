(** Whether inference has kept the program that the user wrote.

    The checker proves that the clauses of the annotated program are typed. It
    does not know which clauses the source had, and it takes the declarations
    from the annotated program too. This module compares the two programs, so
    that a clause which inference lost, repeated or exchanged is not accepted,
    nor a constructor without one of its constraints.

    Compared, in the order of the source:
    - declarations of every kind: [order], [lattice], [datatype] with its sorts
      and its invariant, [external type], constructors, and [external] values
      with their types. All but constructors have to be equal. Inference solves
      the equations of a constructor's constraint, so there each form has to
      imply the other. Where products of variables or large numbers leave that
      open, the annotated form has to be what solving the source gives again. A
      constraint on numbers that contradicts itself implies any other. So a
      constructor with one can differ in its numeric indices, and in its
      constraints on numbers while they still contradict each other. The same
      holds for an order and for a lattice. The number of fields and the rest of
      their types have to agree all the same. The packages that inference
      declares are its own;
    - definitions with their [test] clauses, and in them every expression,
      clause, pattern and guard.

    An expression that inference adds passes only if its shape shows that it
    changes nothing: the implementation lists the shapes. Locations are compared
    too, so a copy differs from its original. No name and no location excuses a
    difference.

    Not compared: types, schemes and witnesses of definitions, which [Contract]
    and {!Checker} judge, and documentation comments. The parser's own
    expansions, as of [if] and of or-patterns, and the constraints that it gives
    a constructor from the invariant of its datatype, are part of the source
    here.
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

(** The same for the declarations that {!Infer.Item_declarations} carries: those
    of types, orders and constructors. Inference makes this list apart from the
    annotated program, and the checker derives the invariants of datatypes from
    it, which it assumes when a definition fails without them.
    @raise Defs.Changed_program as {!check} does. *)
val check_declarations : Terms.struct_item list -> Terms.annot_item list -> unit
