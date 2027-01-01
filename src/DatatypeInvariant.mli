(** The invariant of a datatype, an abbreviation shared by its constructors
    (#983).

    [datatype List : ∀a, n [0 ≤ n]. List (a, n)] states a constraint on the
    indices of every value of the type. The parser adds it to the constraint of
    each constructor, so inference, the checker and the exports see ordinary
    constructors.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

(** The names of the indices in the result of a declaration, in order. Raises
    [Report_toplevel] unless it is the datatype applied to distinct variables. *)
val parameters : Terms.cns_name -> Terms.typ -> Defs.loc -> Defs.var_name list

(** [declared name scheme loc] reads the right-hand side of a declaration of
    the datatype [name]: the names of its indices, in order, and the constraint
    on them, if there is one. Raises [Report_toplevel] unless the result is the
    datatype applied to distinct variables, the scheme lists no other, and the
    constraint is on these alone, without existential types. *)
val declared :
  Terms.cns_name -> Terms.typ_scheme -> Defs.loc ->
  Defs.var_name list * Terms.datatype_invariant option

(** What the invariant of the datatype [name] adds to the constraint [phi] of
    a constructor with these fields and this result: its instance at each field
    that is a value of the datatype, also by an equation, then at the result, without the atoms that
    the rest already implies. The atoms are located where the datatype is
    declared ({!Defs.loc.invariant_of}). A field or a result whose indices have
    the wrong number or sorts adds nothing, since it is an error of its own. *)
val constructor_atoms :
  Terms.cns_name -> Terms.datatype_invariant ->
  fields:Terms.typ list -> result:Terms.typ -> Terms.formula -> Terms.formula
